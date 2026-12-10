# Specjalne pary P₂P₂ pod hipotezą H / Special P₂P₂ pairs under Hypothesis H

> **GitHub Pages:** [Polski](https://ber34.github.io/Sierpinski-H-p2p2-special-PPP/pl.html) · [English](https://ber34.github.io/Sierpinski-H-p2p2-special-PPP/en.html) — abstrakty, cytowanie i formalizacja Lean 4 / abstracts, citation, and Lean 4 formalization.
> **Zenodo — rekord zbiorczy / collection record:** [10.5281/zenodo.24939049](https://doi.org/10.5281/zenodo.24939049).

**Adam Berger** · [Polski](#polski) · [English](#english)

> **Dowód warunkowy / Conditional proof.** Wniosek o nieskończenie wielu specjalnych parach półpierwszych i bliźniakach wymaga hipotezy H Schinzela–Sierpińskiego. Lean sprawdza implikację, nie dowodzi hipotezy H. / Infinitely many special semiprime pairs and twin primes are obtained assuming Schinzel–Sierpiński’s Hypothesis H. Lean checks the implication, not Hypothesis H itself.

## Polski

### Co znajduje się w repozytorium?

| Plik | Zawartość |
|---|---|
| [`Berger_H_Schinzel_Sierpinski_specjalne_P2P2.pdf`](Berger_H_Schinzel_Sierpinski_specjalne_P2P2.pdf) | Artykuł po polsku: Reguła Krzyża, dopuszczalność lokalna, pierwsze przecięcie CRT i dowód warunkowy pod hipotezą H Schinzela–Sierpińskiego. |
| [`Berger_H_Schinzel_Sierpinski_special_P2P2_EN.pdf`](Berger_H_Schinzel_Sierpinski_special_P2P2_EN.pdf) | Artykuł po angielsku: Reguła Krzyża, dopuszczalność lokalna, pierwsze przecięcie CRT i dowód warunkowy pod hipotezą H Schinzela–Sierpińskiego. |
| [`PPP_Schinzel_H_PL.lean`](PPP_Schinzel_H_PL.lean) | Formalizacja w Lean 4 z polskimi komentarzami. |
| [`PPP_Schinzel_H_EN.lean`](PPP_Schinzel_H_EN.lean) | Formalizacja w Lean 4 z angielskimi komentarzami. |

Dla $m\ge1$ przyjmujemy $L=6m-1$, $C=12m^2-1$ oraz $R=6m+1$. Zachodzą $R-L=2$ i $LR=3C+2$. Stan **PPP** oznacza, że wszystkie trzy wartości są pierwsze. Wtedy $(L,R)$ to para bliźniacza, a $(3C,LR)$ to specjalna para **P₂P₂**: każda z tych dwóch liczb ma dokładnie dwa czynniki pierwsze liczone z krotnością. Równoważność dotyczy tej konkretnej konstrukcji, nie dowolnej pary półpierwszych odległych o 2.

| Element | Co jest udowodnione |
|---|---|
| `ppp_iff_special_p2p2` | Równoważność PPP i specjalnego P₂P₂ w tej konstrukcji, bez hipotezy H. |
| `local_admissibility` | Żadna pierwsza nie dzieli wszystkich wartości iloczynu form: w zerze iloczyn wynosi 1. |
| `first_crt_intersection` | W badanym torze $U=C+12LR\,t$, przy pierwszych ramionach, $3U+2=LR(36t+1)$ jest półpierwsza dokładnie dla $t=0$. |
| `H_implies_unbounded_PPP`, `H_implies_unbounded_twins` | Dowolnie duże indeksy PPP i nieograniczone pary bliźniacze, **przy założeniu** `SchinzelH`. |

### Punkt 7 — od PPP do par bliźniaczych

Łańcuch z równania (7.1) w [polskiej wersji pracy](Berger_H_Schinzel_Sierpinski_specjalne_P2P2.pdf#page=7):

**Hipoteza H ⇒ nieskończenie wiele indeksów PPP ⇔ nieskończenie wiele indeksów specjalnego P₂P₂ ⇒ nieskończenie wiele par bliźniaczych.**

1. **H ⇒ PPP:** hipoteza H daje dowolnie duże indeksy $m$, dla których $L$, $C$ i $R$ są jednocześnie pierwsze (`H_implies_unbounded_PPP`).
2. **PPP ⇔ specjalne P₂P₂:** dla każdego $m\ge1$ liczba $3C$ jest półpierwsza wtedy i tylko wtedy, gdy $C$ jest pierwsza; $LR$ jest półpierwsza wtedy i tylko wtedy, gdy oba ramiona $L,R$ są pierwsze (`ppp_iff_special_p2p2`).
3. **Specjalne P₂P₂ ⇒ bliźniaki:** pierwsze ramiona różnią się o 2, a $L=6m-1$ rośnie wraz z $m$. Dowolnie duże indeksy dają więc różne, dowolnie duże pary (`special_implies_right`, `unbounded_right_implies_unbounded_twins`).

**Tylko pierwsza strzałka wymaga hipotezy H.** Środkowa równoważność i ostatnia implikacja są bezwarunkowe. Nie ma tu przejścia wstecz od samych bliźniaków do PPP: pierwszość $C$ jest dodatkowym warunkiem.

| $m$ | $(L,C,R)$ | $(3C,LR)$ | Wynik |
|---:|:---|:---|:---|
| 3 | (17, 107, 19) | (321, 323) | PPP; bliźniaki (17, 19). |
| 4 | (23, 191, 25) | (573, 575) | Nie jest PPP: $R=25=5^2$. |

![Oś kolejności wartości: trójka PPP i odpowiadająca jej para półpierwszych](grafiki/timeline-pl.png)

*Rysunek 1 z polskiego PDF-u (strona 5). Oś przedstawia kolejność liczb, nie skalę odległości ani proces powstawania liczb pierwszych.*

**Weryfikacja Lean:** obie wersje sprawdzono w Lean **4.37.0-rc2** z Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Obie kompilacje zakończyły się kodem 0 bez ostrzeżeń. Każdy plik dał 19 raportów aksjomatów; w raportach występują tylko standardowe `propext`, `Classical.choice` i `Quot.sound` lub ich podzbiory, bez `sorryAx`. `SchinzelH` jest jawną przesłanką twierdzeń o nieskończoności.

## English

### What’s in this repository?

| File | Contents |
|---|---|
| [`Berger_H_Schinzel_Sierpinski_special_P2P2_EN.pdf`](Berger_H_Schinzel_Sierpinski_special_P2P2_EN.pdf) | English paper: Cross Rule, local admissibility, first CRT intersection, and the conditional proof under Schinzel–Sierpiński’s Hypothesis H. |
| [`Berger_H_Schinzel_Sierpinski_specjalne_P2P2.pdf`](Berger_H_Schinzel_Sierpinski_specjalne_P2P2.pdf) | Polish paper: Cross Rule, local admissibility, first CRT intersection, and the conditional proof under Schinzel–Sierpiński’s Hypothesis H. |
| [`PPP_Schinzel_H_EN.lean`](PPP_Schinzel_H_EN.lean) | Lean 4 formalization with English comments. |
| [`PPP_Schinzel_H_PL.lean`](PPP_Schinzel_H_PL.lean) | Lean 4 formalization with Polish comments. |

For $m\ge1$, let $L=6m-1$, $C=12m^2-1$, and $R=6m+1$. Then $R-L=2$ and $LR=3C+2$. A **PPP** state means all three values are prime. In that case $(L,R)$ is a twin-prime pair, and $(3C,LR)$ is a special **P₂P₂** pair: each member has exactly two prime factors counted with multiplicity. The equivalence concerns this construction, not arbitrary semiprime pairs at distance 2.

| Result | Scope |
|---|---|
| `ppp_iff_special_p2p2` | Equivalence of PPP and special P₂P₂ in the construction, without assuming H. |
| `local_admissibility` | No prime divides every value of the product of the forms: at zero the product is 1. |
| `first_crt_intersection` | On the specified progression $U=C+12LR\,t$, with prime arms, $3U+2=LR(36t+1)$ is semiprime exactly when $t=0$. |
| `H_implies_unbounded_PPP`, `H_implies_unbounded_twins` | Arbitrarily large PPP indices and unbounded twin primes, **assuming** `SchinzelH`. |

### Section 7 — from PPP to twin-prime pairs

The chain from equation (7.1) in the [English paper](Berger_H_Schinzel_Sierpinski_special_P2P2_EN.pdf#page=7):

**Hypothesis H ⇒ infinitely many PPP indices ⇔ infinitely many special P₂P₂ indices ⇒ infinitely many twin-prime pairs.**

1. **H ⇒ PPP:** Hypothesis H gives arbitrarily large indices $m$ for which $L$, $C$, and $R$ are simultaneously prime (`H_implies_unbounded_PPP`).
2. **PPP ⇔ special P₂P₂:** for each $m\ge1$, $3C$ is semiprime exactly when $C$ is prime, and $LR$ is semiprime exactly when both arms $L,R$ are prime (`ppp_iff_special_p2p2`).
3. **Special P₂P₂ ⇒ twin primes:** the prime arms differ by 2, and $L=6m-1$ increases with $m$. Arbitrarily large indices therefore give distinct twin-prime pairs with arbitrarily large members (`special_implies_right`, `unbounded_right_implies_unbounded_twins`).

**Only the first arrow requires Hypothesis H.** The middle equivalence and the final implication are unconditional. There is no reverse implication here from twin primes alone to PPP: primality of $C$ is an extra condition.

| $m$ | $(L,C,R)$ | $(3C,LR)$ | Outcome |
|---:|:---|:---|:---|
| 3 | (17, 107, 19) | (321, 323) | PPP; twin primes (17, 19). |
| 4 | (23, 191, 25) | (573, 575) | Not PPP: $R=25=5^2$. |

![Numerical timeline: a PPP triple and its corresponding semiprime pair](grafiki/timeline-en.png)

*Figure 1 from the English PDF (page 4). The axis shows numerical order, not a scale of distances or a process of generating primes.*

**Lean verification:** both files were checked with Lean **4.37.0-rc2** and Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Both runs exited 0 with no warnings. Each file produced 19 axiom reports, restricted to standard `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. `SchinzelH` is an explicit hypothesis of the infinitude results.
