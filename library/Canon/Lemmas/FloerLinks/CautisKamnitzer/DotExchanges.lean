/-
The layers exchange dots, from lifts of their kernels.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.DotLifts
import Canon.Lemmas.FloerLinks.CautisKamnitzer.ExchangeInvariance

/-!
# The layers exchange dots, from lifts of their kernels

The kernels of caps, cups and resolved crossings are shifts and twists of sheaves with lifts in the
related directions, so that they exchange the dots if lifted sheaves in degree zero do.

## Main results

* `CautisKamnitzer.hasDotExchanges_of_lifts`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {w : Fin 2 → ℤ} {N : ℕ}

/-- **The kernels of the layers exchange dots if lifted sheaves in degree zero do.** -/
theorem hasDotExchanges_of_lifts
    (hlift : ∀ {n m : ℕ} (hn : n < N) (hm : m < N) {c : Fin n → ℂ} {c' : Fin m → ℂ}
      {P : (chartPair hn hm 2 w).Modules} {Pt : (deformedPair hn hm c c' 2 w).Modules}
      {p : Pt ⟶ (deformedProductImage hn hm c c' 2 w).directImage.obj P},
      IsKernelLift hn hm c c' 2 w p →
        ∀ {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}, isBoundedCoherent _ A →
          ExchangesDots w hn hm ((DerivedCategory.singleFunctor _ 0).obj P) c c' A) :
    HasDotExchanges w N where
  cap {n} hn hn₂ i a e _ hA :=
    exchangesDots_shiftTwist 0 (-(i.val : ℤ))
      (hlift hn hn₂ ((isKernelLift_cap hn hn₂ i a e 2 w).twist _) hA)
      (((chartPair hn hn₂ 2 w).derivedTwist _).mapIso ((shiftFunctorZero _ ℤ).app _).symm)
  cup {n} hn hn₂ i a e _ hA :=
    exchangesDots_shiftTwist 0 ((i.val : ℤ) + 1)
      (hlift hn₂ hn ((isKernelLift_cup hn hn₂ i a e 2 w).twist _) hA)
      (((chartPair hn₂ hn 2 w).derivedTwist _).mapIso ((shiftFunctorZero _ ℤ).app _).symm)
  still {n} hn₂ i h e _ hA := by
    cases h
    · exact exchangesDots_shiftTwist 0 0 (hlift hn₂ hn₂ ((isKernelLift_diagonal hn₂ e 2 w).twist 0) hA)
        ((shiftTwistZeroIso (chartPair hn₂ hn₂ 2 w)).symm.app _)
    · exact exchangesDots_shiftTwist 1 (-1)
        (hlift hn₂ hn₂ ((isKernelLift_diagonal hn₂ e 2 w).twist (-1)) hA) (Iso.refl _)
  turn {n} hn₂ i h a e _ hA := by
    have k : resolutionKernel w hn₂.le true false i ≅
        (shiftTwist _ 0 1).obj ((DerivedCategory.singleFunctor _ 0).obj
          (capComponentSheaf hn₂.le 2 w i)) :=
      ((chartPair hn₂ hn₂ 2 w).derivedTwist 1).mapIso ((shiftFunctorZero _ ℤ).app _).symm
    cases h
    · exact exchangesDots_shiftTwist 0 1
        (hlift hn₂ hn₂ ((isKernelLift_turn hn₂ i a e 2 w).twist 1) hA) k
    · exact exchangesDots_shiftTwist 1 0
        (hlift hn₂ hn₂ ((isKernelLift_turn hn₂ i a e 2 w).twist 0) hA)
        ((GradedRingDiagram.shiftTwist _ 1 (-1)).mapIso k ≪≫
          (shiftTwistAddIso _ (show (0 : ℤ) + 1 = 1 by omega)
            (show (1 : ℤ) + -1 = 0 by omega)).app _)

end CautisKamnitzer

end
