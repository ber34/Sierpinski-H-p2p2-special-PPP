# Specjalne pary P₂P₂ pod hipotezą H / Special P₂P₂ pairs under Hypothesis H

**Adam Berger** · [Polski](#polski) · [English](#english)

> **Dowód warunkowy / Conditional proof.** Wniosek o nieskończenie wielu specjalnych parach półpierwszych i bliźniakach wymaga hipotezy H Schinzela–Sierpińskiego. Lean sprawdza implikację, nie dowodzi hipotezy H. / Infinitely many special semiprime pairs and twin primes are obtained assuming Schinzel–Sierpiński’s Hypothesis H. Lean checks the implication, not Hypothesis H itself.

## Polski

Dla $m\ge1$ przyjmujemy $L=6m-1$, $C=12m^2-1$ oraz $R=6m+1$. Zachodzą $R-L=2$ i $LR=3C+2$. Stan **PPP** oznacza, że wszystkie trzy wartości są pierwsze. Wtedy $(L,R)$ to para bliźniacza, a $(3C,LR)$ to specjalna para **P₂P₂**: każda z tych dwóch liczb ma dokładnie dwa czynniki pierwsze liczone z krotnością. Równoważność dotyczy tej konkretnej konstrukcji, nie dowolnej pary półpierwszych odległych o 2.

| Element | Co jest udowodnione |
|---|---|
| `ppp_iff_special_p2p2` | Równoważność PPP i specjalnego P₂P₂ w tej konstrukcji, bez hipotezy H. |
| `local_admissibility` | Żadna pierwsza nie dzieli wszystkich wartości iloczynu form: w zerze iloczyn wynosi 1. |
| `first_crt_intersection` | W badanym torze $U=C+12LR\,t$, przy pierwszych ramionach, $3U+2=LR(36t+1)$ jest półpierwsza dokładnie dla $t=0$. |
| `H_implies_unbounded_PPP`, `H_implies_unbounded_twins` | Dowolnie duże indeksy PPP i nieograniczone pary bliźniacze, **przy założeniu** `SchinzelH`. |

| $m$ | $(L,C,R)$ | $(3C,LR)$ | Wynik |
|---:|:---|:---|:---|
| 3 | (17, 107, 19) | (321, 323) | PPP; bliźniaki (17, 19). |
| 4 | (23, 191, 25) | (573, 575) | Nie jest PPP: $R=25=5^2$. |

![Oś kolejności wartości: trójka PPP i odpowiadająca jej para półpierwszych](grafiki/timeline-pl.png)

*Rysunek 1 z polskiego PDF-u (strona 5). Oś przedstawia kolejność liczb, nie skalę odległości ani proces powstawania liczb pierwszych.*

| Plik | Zawartość |
|---|---|
| [PDF PL](Berger_H_Schinzel_Sierpinski_specjalne_P2P2.pdf) · [PDF EN](Berger_H_Schinzel_Sierpinski_special_P2P2_EN.pdf) | Praca: Reguła Krzyża, dopuszczalność lokalna, pierwsze przecięcie CRT i dowód warunkowy. |
| [Lean PL](PPP_Schinzel_H_PL.lean) · [Lean EN](PPP_Schinzel_H_EN.lean) | Dwie wersje formalizacji z komentarzami w odpowiednim języku. |

**Weryfikacja Lean:** obie wersje sprawdzono w Lean **4.37.0-rc2** z Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Obie kompilacje zakończyły się kodem 0 bez ostrzeżeń. Każdy plik dał 19 raportów aksjomatów; w raportach występują tylko standardowe `propext`, `Classical.choice` i `Quot.sound` lub ich podzbiory, bez `sorryAx`. `SchinzelH` jest jawną przesłanką twierdzeń o nieskończoności.

## English

For $m\ge1$, let $L=6m-1$, $C=12m^2-1$, and $R=6m+1$. Then $R-L=2$ and $LR=3C+2$. A **PPP** state means all three values are prime. In that case $(L,R)$ is a twin-prime pair, and $(3C,LR)$ is a special **P₂P₂** pair: each member has exactly two prime factors counted with multiplicity. The equivalence concerns this construction, not arbitrary semiprime pairs at distance 2.

| Result | Scope |
|---|---|
| `ppp_iff_special_p2p2` | Equivalence of PPP and special P₂P₂ in the construction, without assuming H. |
| `local_admissibility` | No prime divides every value of the product of the forms: at zero the product is 1. |
| `first_crt_intersection` | On the specified progression $U=C+12LR\,t$, with prime arms, $3U+2=LR(36t+1)$ is semiprime exactly when $t=0$. |
| `H_implies_unbounded_PPP`, `H_implies_unbounded_twins` | Arbitrarily large PPP indices and unbounded twin primes, **assuming** `SchinzelH`. |

| $m$ | $(L,C,R)$ | $(3C,LR)$ | Outcome |
|---:|:---|:---|:---|
| 3 | (17, 107, 19) | (321, 323) | PPP; twin primes (17, 19). |
| 4 | (23, 191, 25) | (573, 575) | Not PPP: $R=25=5^2$. |

![Numerical timeline: a PPP triple and its corresponding semiprime pair](grafiki/timeline-en.png)

*Figure 1 from the English PDF (page 4). The axis shows numerical order, not a scale of distances or a process of generating primes.*

| File | Contents |
|---|---|
| [English PDF](Berger_H_Schinzel_Sierpinski_special_P2P2_EN.pdf) · [Polish PDF](Berger_H_Schinzel_Sierpinski_specjalne_P2P2.pdf) | Paper: Cross Rule, local admissibility, first CRT intersection, and the conditional proof. |
| [English Lean](PPP_Schinzel_H_EN.lean) · [Polish Lean](PPP_Schinzel_H_PL.lean) | Two language versions of the formalization. |

**Lean verification:** both files were checked with Lean **4.37.0-rc2** and Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Both runs exited 0 with no warnings. Each file produced 19 axiom reports, restricted to standard `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. `SchinzelH` is an explicit hypothesis of the infinitude results.
