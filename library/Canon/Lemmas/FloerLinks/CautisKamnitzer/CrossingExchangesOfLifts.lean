/-
The crossings exchange dots, from lifts of their sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingLiftSheaf
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.CrossingExchanges
import Canon.Lemmas.FloerLinks.CautisKamnitzer.DotLifts
import Canon.Lemmas.FloerLinks.CautisKamnitzer.ExchangeInvariance

/-!
# The crossings exchange dots, from lifts of their sheaves

The two sheaves of a crossing lift in the directions `c` and `c ∘ (i, i + 1)`, so that their shifts
and twists exchange the dots if lifted sheaves in degree zero do.

## Main results

* `CautisKamnitzer.isKernelLift_crossing`, `CautisKamnitzer.isKernelLift_twistedCrossing`
* `CautisKamnitzer.hasCrossingExchanges_of_lifts`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {N n : ℕ} (hn₂ : n + 2 < N) (i : Fin (n + 1)) (c : Fin (n + 2) → ℂ) (d : ℤ)
  (w : Fin 2 → ℤ)

/-- **The sheaf of a crossing has a lift**, swapping the crossed entries. -/
theorem isKernelLift_crossing :
    IsKernelLift hn₂ hn₂ c (swapDirection i c) d w (crossingSheafLift hn₂ d w c i) where
  surjective := surjective_crossingSheafLift hn₂ d w c i
  exists_map_eq U _ _ hj x hx := exists_map_eq_of_crossingSheafLift_eq_zero hn₂ d w c i U hj x hx
  smul_exact := smulExact_tot_crossingSheafLift hn₂ d w c i
  smul_eq := productEps_smul_eq_crossingSheafLift hn₂ d w c i

/-- **So has the twisted sheaf.** -/
theorem isKernelLift_twistedCrossing :
    IsKernelLift hn₂ hn₂ c (swapDirection i c) d w (twistedCrossingSheafLift hn₂ d w c i) where
  surjective := surjective_twistedCrossingSheafLift hn₂ d w c i
  exists_map_eq U _ _ hj x hx :=
    exists_map_eq_of_twistedCrossingSheafLift_eq_zero hn₂ d w c i U hj x hx
  smul_exact := smulExact_tot_twistedCrossingSheafLift hn₂ d w c i
  smul_eq := productEps_smul_eq_twistedCrossingSheafLift hn₂ d w c i

variable {w}

/-- **The crossings exchange dots if lifted sheaves in degree zero do.** -/
theorem hasCrossingExchanges_of_lifts
    (hlift : ∀ {n m : ℕ} (hn : n < N) (hm : m < N) {c : Fin n → ℂ} {c' : Fin m → ℂ}
      {P : (chartPair hn hm 2 w).Modules} {Pt : (deformedPair hn hm c c' 2 w).Modules}
      {p : Pt ⟶ (deformedProductImage hn hm c c' 2 w).directImage.obj P},
      IsKernelLift hn hm c c' 2 w p →
        ∀ {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}, isBoundedCoherent _ A →
          ExchangesDots w hn hm ((DerivedCategory.singleFunctor _ 0).obj P) c c' A) :
    HasCrossingExchanges w N := by
  rintro n hn i s t M (rfl | rfl) K ⟨f⟩ e A hA
  · exact exchangesDots_shiftTwist s t
      (hlift hn hn ((isKernelLift_crossing hn i e 2 w).twist t) hA) f
  · exact exchangesDots_shiftTwist s t
      (hlift hn hn ((isKernelLift_twistedCrossing hn i e 2 w).twist t) hA) f

end CautisKamnitzer

end
