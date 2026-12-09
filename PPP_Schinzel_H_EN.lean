import Mathlib

/-!
# Adam Berger — PPP under Schinzel–Sierpiński Hypothesis H
Source: manuscript of 22 November 2026. Formalization: 9 December 2026.

The only conjectural premise is the explicitly passed proposition `SchinzelH`.
The polynomial family is over ℤ; irreducibility is tested over ℚ. Together
with the no-fixed-prime-divisor condition this is a standard form of H.
The use of `toNat` in the prime conclusion excludes negative and zero values.
This file is a candidate for local kernel verification, not a compilation log.
-/

-- v3: removed the three causes of warnings in the v2 log; local test required.
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace BergerPPP_H

-- 1. General hypothesis, not a hypothesis restricted to PPP.
def SchinzelH : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (f : Fin k → Polynomial ℤ),
    (∀ i, 0 < (f i).natDegree ∧ 0 < (f i).leadingCoeff ∧
      Irreducible (Polynomial.map (algebraMap ℤ ℚ) (f i))) →
    (∀ p : ℕ, Nat.Prime p → ∃ t : ℤ,
      ∀ i, ¬ p ∣ ((f i).eval t).natAbs) →
    ∀ A : ℕ, ∃ m : ℕ, A < m ∧
      ∀ i, Nat.Prime (((f i).eval (m : ℤ)).toNat)

-- 2. Polynomial family and unconditional algebraic certificates.
def poly {S : Type*} [CommRing S] (a b : S) (d : ℕ) : Polynomial S :=
  Polynomial.C a * Polynomial.X ^ d + Polynomial.C b

theorem poly_degree {S : Type*} [CommRing S] [Nontrivial S]
    (a b : S) (d : ℕ) (ha : a ≠ 0) : (poly a b d).natDegree = d := by
  unfold poly
  rw [Polynomial.natDegree_add_C,
    Polynomial.natDegree_mul_X_pow d (by simpa using ha)]; simp

theorem poly_leading {S : Type*} [CommRing S] [Nontrivial S]
    (a b : S) (d : ℕ) (ha : a ≠ 0) (hd : 0 < d) :
    (poly a b d).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, poly_degree a b d ha]
  simp [poly, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C, Nat.ne_of_gt hd]

def pL : Polynomial ℤ := poly 6 (-1) 1
def pC : Polynomial ℤ := poly 12 (-1) 2
def pR : Polynomial ℤ := poly 6 1 1

def forms : Fin 3 → Polynomial ℤ := ![pL, pC, pR]

theorem pL_degree : pL.natDegree = 1 := by
  exact poly_degree 6 (-1) 1 (by norm_num)

theorem pC_degree : pC.natDegree = 2 := by
  exact poly_degree 12 (-1) 2 (by norm_num)

theorem pR_degree : pR.natDegree = 1 := by
  exact poly_degree 6 1 1 (by norm_num)

theorem pL_leading : pL.leadingCoeff = 6 := by
  exact poly_leading 6 (-1) 1 (by norm_num) (by decide)

theorem pC_leading : pC.leadingCoeff = 12 := by
  exact poly_leading 12 (-1) 2 (by norm_num) (by decide)

theorem pR_leading : pR.leadingCoeff = 6 := by
  exact poly_leading 6 1 1 (by norm_num) (by decide)

theorem pL_map : Polynomial.map (algebraMap ℤ ℚ) pL = poly (6 : ℚ) (-1) 1 := by
  simp [pL, poly, Polynomial.C_ofNat]

theorem pC_map : Polynomial.map (algebraMap ℤ ℚ) pC = poly (12 : ℚ) (-1) 2 := by
  simp [pC, poly, Polynomial.C_ofNat]

theorem pR_map : Polynomial.map (algebraMap ℤ ℚ) pR = poly (6 : ℚ) 1 1 := by
  simp [pR, poly, Polynomial.C_ofNat]

theorem pL_irreducible : Irreducible (Polynomial.map (algebraMap ℤ ℚ) pL) := by
  rw [pL_map]
  apply Polynomial.irreducible_of_natDegree_eq_one
  exact poly_degree 6 (-1) 1 (by norm_num)

theorem pR_irreducible : Irreducible (Polynomial.map (algebraMap ℤ ℚ) pR) := by
  rw [pR_map]
  apply Polynomial.irreducible_of_natDegree_eq_one
  exact poly_degree 6 1 1 (by norm_num)

-- A rational root of 12 X² - 1 would give (6 X)² = 3.
theorem three_not_square_rat : ¬ IsSquare (3 : ℚ) := by
  rintro ⟨r, hr⟩
  have hmul : r * r = (3 : ℚ) := hr.symm
  have hs : Rat.sqrt (3 : ℚ) = 1 := by
    rw [Rat.sqrt_ofNat]
    have hn : Nat.sqrt 3 = 1 := by
      symm
      exact Nat.eq_sqrt.mpr (by norm_num)
    rw [hn]; norm_num
  have habs := Rat.sqrt_eq r
  rw [hmul, hs] at habs
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at habs
    rw [← habs] at hmul
    norm_num at hmul
  · rw [abs_of_nonpos h0] at habs
    have he : r = -1 := by linarith
    rw [he] at hmul
    norm_num at hmul

theorem pC_no_rat_root (x : ℚ) : ¬ (poly (12 : ℚ) (-1) 2).IsRoot x := by
  intro hx
  change (poly (12 : ℚ) (-1) 2).eval x = 0 at hx
  have h : 12 * x ^ 2 - 1 = 0 := by
    simpa [poly, sub_eq_add_neg] using hx
  apply three_not_square_rat
  exact ⟨6 * x, by nlinarith⟩

theorem pC_irreducible : Irreducible (Polynomial.map (algebraMap ℤ ℚ) pC) := by
  rw [pC_map]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [poly_degree (12 : ℚ) (-1) 2 (by norm_num)]
    decide
  · exact pC_no_rat_root

theorem forms_algebra (i : Fin 3) :
    0 < (forms i).natDegree ∧ 0 < (forms i).leadingCoeff ∧
      Irreducible (Polynomial.map (algebraMap ℤ ℚ) (forms i)) := by
  fin_cases i
  · change 0 < pL.natDegree ∧ 0 < pL.leadingCoeff ∧ _
    exact ⟨by norm_num [pL_degree], by norm_num [pL_leading], pL_irreducible⟩
  · change 0 < pC.natDegree ∧ 0 < pC.leadingCoeff ∧ _
    exact ⟨by norm_num [pC_degree], by norm_num [pC_leading], pC_irreducible⟩
  · change 0 < pR.natDegree ∧ 0 < pR.leadingCoeff ∧ _
    exact ⟨by norm_num [pR_degree], by norm_num [pR_leading], pR_irreducible⟩

-- 3. Local admissibility. One witness works for every prime: t = 0.
theorem forms_at_zero (i : Fin 3) : ((forms i).eval 0).natAbs = 1 := by
  fin_cases i <;> norm_num [forms, pL, pC, pR, poly]

theorem local_admissibility (p : ℕ) (hp : Nat.Prime p) :
    ∃ t : ℤ, ∀ i, ¬ p ∣ ((forms i).eval t).natAbs := by
  refine ⟨0, ?_⟩
  intro i hdiv
  rw [forms_at_zero] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

-- 4. Natural-number arms and the Cross Rule. All identities use m ≥ 1.
def L (m : ℕ) : ℕ := 6 * m - 1
def C (m : ℕ) : ℕ := 12 * m ^ 2 - 1
def R (m : ℕ) : ℕ := 6 * m + 1
def N (m : ℕ) : ℕ := 3 * C m

def PPP (m : ℕ) : Prop := Nat.Prime (L m) ∧ Nat.Prime (C m) ∧ Nat.Prime (R m)

theorem arm_bounds (m : ℕ) (hm : 1 ≤ m) : 2 ≤ L m ∧ 2 ≤ C m ∧ 2 ≤ R m := by
  have hsq : 1 ≤ m ^ 2 := by
    have hp : 0 < m ^ 2 := pow_pos (by omega) _
    omega
  unfold L C R
  omega

theorem cast_L (m : ℕ) (hm : 1 ≤ m) : (L m : ℤ) = 6 * (m : ℤ) - 1 := by
  unfold L
  rw [Nat.cast_sub (show 1 ≤ 6 * m by omega)]
  push_cast; rfl

theorem cast_C (m : ℕ) (hm : 1 ≤ m) : (C m : ℤ) = 12 * (m : ℤ) ^ 2 - 1 := by
  have hsq : 1 ≤ m ^ 2 := by
    have hp : 0 < m ^ 2 := pow_pos (by omega) _
    omega
  unfold C
  rw [Nat.cast_sub (show 1 ≤ 12 * m ^ 2 by omega)]
  push_cast; rfl

theorem cast_R (m : ℕ) : (R m : ℤ) = 6 * (m : ℤ) + 1 := by
  unfold R
  push_cast; rfl

theorem eval_L (m : ℕ) (hm : 1 ≤ m) : (pL.eval (m : ℤ)).toNat = L m := by
  have he : pL.eval (m : ℤ) = (L m : ℤ) := by
    rw [cast_L m hm]
    simp [pL, poly, sub_eq_add_neg]
  rw [he]; simp

theorem eval_C (m : ℕ) (hm : 1 ≤ m) : (pC.eval (m : ℤ)).toNat = C m := by
  have he : pC.eval (m : ℤ) = (C m : ℤ) := by
    rw [cast_C m hm]
    simp [pC, poly, sub_eq_add_neg]
  rw [he]; simp

theorem eval_R (m : ℕ) : (pR.eval (m : ℤ)).toNat = R m := by
  have he : pR.eval (m : ℤ) = (R m : ℤ) := by
    rw [cast_R m]
    simp [pR, poly]
  rw [he]; simp

theorem cross_identity (m : ℕ) (hm : 1 ≤ m) : N m + 2 = L m * R m := by
  have he : (3 : ℤ) * (C m : ℤ) + 2 = (L m : ℤ) * (R m : ℤ) := by
    rw [cast_C m hm, cast_L m hm, cast_R m]
    ring
  unfold N
  exact_mod_cast he

theorem arms_gap (m : ℕ) (hm : 1 ≤ m) : L m + 2 = R m := by
  unfold L R
  omega

-- 5. Exact semiprimes, with multiplicity (squares are allowed).
def P2 (n : ℕ) : Prop := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p * q

def SpecialP2P2 (m : ℕ) : Prop := P2 (N m) ∧ P2 (N m + 2)
def SpecialRightP2 (m : ℕ) : Prop := P2 (L m * R m)

-- A product of two integers ≥ 2 is an exact semiprime iff both are prime.
theorem p2_mul_iff (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    P2 (a * b) ↔ Nat.Prime a ∧ Nat.Prime b := by
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    have hdiv : p ∣ a * b := ⟨q, he⟩
    rcases hp.dvd_mul.mp hdiv with hpa | hpb
    · obtain ⟨k, hk⟩ := hpa
      have he' : p * (k * b) = p * q := by
        simpa [hk, mul_assoc] using he
      have hkb : k * b = q := mul_left_cancel₀ hp.ne_zero he'
      have hbq : b = q := (hq.eq_one_or_self_of_dvd b
        ⟨k, by simpa [mul_comm] using hkb.symm⟩).resolve_left (by omega)
      have hk1 : k = 1 := by
        apply mul_right_cancel₀ hq.ne_zero
        simpa [hbq] using hkb
      exact ⟨by simpa [hk, hk1] using hp, by simpa [hbq] using hq⟩
    · obtain ⟨k, hk⟩ := hpb
      have he' : p * (k * a) = p * q := by
        calc
          p * (k * a) = a * b := by rw [hk]; ring
          _ = p * q := he
      have hka : k * a = q := mul_left_cancel₀ hp.ne_zero he'
      have haq : a = q := (hq.eq_one_or_self_of_dvd a
        ⟨k, by simpa [mul_comm] using hka.symm⟩).resolve_left (by omega)
      have hk1 : k = 1 := by
        apply mul_right_cancel₀ hq.ne_zero
        simpa [haq] using hka
      exact ⟨by simpa [haq] using hq, by simpa [hk, hk1] using hp⟩
  · rintro ⟨hp, hq⟩
    exact ⟨a, b, hp, hq, rfl⟩

theorem left_p2_iff (m : ℕ) (hm : 1 ≤ m) : P2 (N m) ↔ Nat.Prime (C m) := by
  unfold N
  rw [p2_mul_iff 3 (C m) (by decide) (arm_bounds m hm).2.1]
  exact ⟨fun h => h.2, fun h => ⟨Nat.prime_three, h⟩⟩

theorem right_p2_iff (m : ℕ) (hm : 1 ≤ m) :
    SpecialRightP2 m ↔ Nat.Prime (L m) ∧ Nat.Prime (R m) := by
  unfold SpecialRightP2
  exact p2_mul_iff (L m) (R m) (arm_bounds m hm).1 (arm_bounds m hm).2.2

theorem ppp_iff_special_p2p2 (m : ℕ) (hm : 1 ≤ m) : PPP m ↔ SpecialP2P2 m := by
  unfold PPP SpecialP2P2
  rw [left_p2_iff m hm, cross_identity m hm]
  rw [p2_mul_iff (L m) (R m) (arm_bounds m hm).1 (arm_bounds m hm).2.2]
  constructor
  · rintro ⟨hl, hc, hr⟩
    exact ⟨hc, hl, hr⟩
  · rintro ⟨hc, hl, hr⟩
    exact ⟨hl, hc, hr⟩

-- First CRT intersection: no additional point of this particular track is P2.
def U (m t : ℕ) : ℕ := C m + 12 * (L m * R m) * t

theorem crt_identity (m t : ℕ) (hm : 1 ≤ m) :
    3 * U m t + 2 = (L m * R m) * (36 * t + 1) := by
  have hx : 3 * C m + 2 = L m * R m := cross_identity m hm
  calc
    3 * U m t + 2 = (3 * C m + 2) + 36 * (L m * R m) * t := by
      unfold U
      ring
    _ = (L m * R m) * (36 * t + 1) := by rw [hx]; ring

theorem first_crt_intersection (m t : ℕ) (hm : 1 ≤ m)
    (hl : Nat.Prime (L m)) (hr : Nat.Prime (R m)) :
    P2 (3 * U m t + 2) ↔ t = 0 := by
  rw [crt_identity m t hm]
  constructor
  · intro hs
    by_contra ht
    have ht2 : 2 ≤ 36 * t + 1 := by omega
    obtain ⟨hL, _, hR⟩ := arm_bounds m hm
    have hA : 2 ≤ L m * R m := by
      have h := Nat.mul_le_mul hL hR
      omega
    have hp := ((p2_mul_iff _ _ hA ht2).mp hs).1
    have he := hp.eq_one_or_self_of_dvd (L m) ⟨R m, rfl⟩
    rcases he with he | he
    · omega
    · have hcancel : L m * 1 = L m * R m := by simpa using he
      have hr1 : 1 = R m := mul_left_cancel₀ hl.ne_zero hcancel
      omega
  · intro ht
    subst t
    simp only [Nat.mul_zero, zero_add, mul_one]
    exact ⟨L m, R m, hl, hr, rfl⟩

theorem center_mod12 (m : ℕ) (hm : 1 ≤ m) : C m % 12 = 11 := by
  have hsq : 1 ≤ m ^ 2 := by
    have hp : 0 < m ^ 2 := pow_pos (by omega) _
    omega
  unfold C
  omega

-- 6. The sole conditional step: apply general H to the certified family.
theorem H_implies_unbounded_PPP (H : SchinzelH) : ∀ A : ℕ, ∃ m : ℕ, A < m ∧ PPP m := by
  intro A
  obtain ⟨m, hm, hall⟩ := H 3 (by decide) forms forms_algebra local_admissibility A
  have hm1 : 1 ≤ m := by omega
  have hl := hall (0 : Fin 3)
  have hc := hall (1 : Fin 3)
  have hr := hall (2 : Fin 3)
  change Nat.Prime ((pL.eval (m : ℤ)).toNat) at hl
  change Nat.Prime ((pC.eval (m : ℤ)).toNat) at hc
  change Nat.Prime ((pR.eval (m : ℤ)).toNat) at hr
  rw [eval_L m hm1] at hl
  rw [eval_C m hm1] at hc
  rw [eval_R m] at hr
  exact ⟨m, hm, hl, hc, hr⟩

-- Unbounded sets of natural numbers are infinite. The equivalence is unconditional.
theorem unbounded_ppp_iff_unbounded_special :
    (∀ A : ℕ, ∃ m : ℕ, A < m ∧ PPP m) ↔
    (∀ A : ℕ, ∃ m : ℕ, A < m ∧ SpecialP2P2 m) := by
  constructor <;> intro h A <;> obtain ⟨m, hm, hs⟩ := h A
  · exact ⟨m, hm, (ppp_iff_special_p2p2 m (by omega)).mp hs⟩
  · exact ⟨m, hm, (ppp_iff_special_p2p2 m (by omega)).mpr hs⟩

theorem H_implies_unbounded_special (H : SchinzelH) :
    ∀ A : ℕ, ∃ m : ℕ, A < m ∧ SpecialP2P2 m :=
  unbounded_ppp_iff_unbounded_special.mp (H_implies_unbounded_PPP H)

theorem special_implies_right (m : ℕ) (hm : 1 ≤ m) (hs : SpecialP2P2 m) :
    SpecialRightP2 m := by
  unfold SpecialRightP2
  have h := hs.2
  rwa [cross_identity m hm] at h

def Twin (p : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime (p + 2)

theorem right_implies_twin (m : ℕ) (hm : 1 ≤ m) (hs : SpecialRightP2 m) : Twin (L m) := by
  obtain ⟨hl, hr⟩ := (right_p2_iff m hm).mp hs
  unfold Twin
  rw [arms_gap m hm]
  exact ⟨hl, hr⟩

theorem unbounded_right_implies_unbounded_twins
    (h : ∀ A : ℕ, ∃ m : ℕ, A < m ∧ SpecialRightP2 m) :
    ∀ A : ℕ, ∃ p : ℕ, A < p ∧ Twin p := by
  intro A
  obtain ⟨m, hm, hs⟩ := h A
  refine ⟨L m, ?_, right_implies_twin m (by omega) hs⟩
  unfold L
  omega

theorem H_implies_unbounded_right (H : SchinzelH) :
    ∀ A : ℕ, ∃ m : ℕ, A < m ∧ SpecialRightP2 m := by
  intro A
  obtain ⟨m, hm, hs⟩ := H_implies_unbounded_special H A
  exact ⟨m, hm, special_implies_right m (by omega) hs⟩

theorem H_implies_unbounded_twins (H : SchinzelH) :
    ∀ A : ℕ, ∃ p : ℕ, A < p ∧ Twin p :=
  unbounded_right_implies_unbounded_twins (H_implies_unbounded_right H)

-- 7. Explicit finite regression tests; not substitutes for the proof.
example : PPP 1 := by norm_num [PPP, L, C, R]
example : PPP 2 := by norm_num [PPP, L, C, R]
example : PPP 3 := by norm_num [PPP, L, C, R]
example : N 1 = 33 ∧ N 1 + 2 = 35 := by norm_num [N, C]
example : N 2 = 141 ∧ N 2 + 2 = 143 := by norm_num [N, C]
example : N 3 = 321 ∧ N 3 + 2 = 323 := by norm_num [N, C]

-- 8. Kernel audit: check the listed dependencies after successful compilation.
#print axioms poly_leading
#print axioms pL_map
#print axioms pC_map
#print axioms pR_map
#print axioms three_not_square_rat
#print axioms pL_irreducible
#print axioms pR_irreducible
#print axioms pC_irreducible
#print axioms forms_algebra
#print axioms local_admissibility
#print axioms cross_identity
#print axioms first_crt_intersection
#print axioms center_mod12
#print axioms ppp_iff_special_p2p2
#print axioms H_implies_unbounded_PPP
#print axioms H_implies_unbounded_special
#print axioms H_implies_unbounded_right
#print axioms unbounded_right_implies_unbounded_twins
#print axioms H_implies_unbounded_twins

#check H_implies_unbounded_PPP
#check H_implies_unbounded_twins

#eval "AUDYT_PPP_H_REACHED_END"

end BergerPPP_H

end
