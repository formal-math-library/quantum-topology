import Canon.Published3.PDG.GradingShift

/-!
# The shift by zero in the derived category

The isomorphism of the shift of the image of a p-DG module with the image of the shifted module, in
the case of the shift by zero.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

attribute [local instance] gradingShift homotopyGradingShift derivedGradingShift

/-- The isomorphism for the shift by zero is the one between the shift by zero and the identity. -/
theorem shift_zero_hom (M : Mod A) :
    (_root_.PDG.derivedShiftIso M 0).hom ≫
        (derivedQ A).map ((toHomotopy A).map ((shiftFunctorZero (Mod A) ℤ).hom.app M)) =
      (shiftFunctorZero (DerivedCategory A) ℤ).hom.app (toDerived M) := by
  have h1 : (shiftFunctorZero (HomotopyCategory A) ℤ).hom.app ((toHomotopy A).obj M) =
      (toHomotopy A).map ((shiftFunctorZero (Mod A) ℤ).hom.app M) :=
    (shiftFunctorZero_hom_app_obj_of_induced (toHomotopy A) ℤ (homotopyShift A)
      (fun _ => Quotient.lift.isLift _ _ _) M).trans (Category.id_comp _)
  have := Localization.full_whiskeringLeft (derivedQ A) (quasiIso A) (DerivedCategory A)
  have := Localization.faithful_whiskeringLeft (derivedQ A) (quasiIso A) (DerivedCategory A)
  have h2 := shiftFunctorZero_hom_app_obj_of_induced (derivedQ A) ℤ (derivedShift A)
    (fun t => Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A t ⋙ derivedQ A)
      (derivedShift A t)) ((toHomotopy A).obj M)
  rw [h1] at h2
  exact h2.symm

end Published3.PDG

end
