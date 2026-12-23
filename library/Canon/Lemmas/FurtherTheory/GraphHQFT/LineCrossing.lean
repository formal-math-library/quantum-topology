/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.CrossedRibbon.ChargedLines
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# Rows of lines with charges

* `FurtherTheory.CrossedRibbon.crossHom_val`: the scalar of a crossing of two lines.
* `FurtherTheory.CrossedRibbon.rowAppendIso_val`: cutting a row of lines in two has the scalar `1`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (rowAppendIso)

namespace FurtherTheory.CrossedRibbon

variable {ι : Type} {d : ι → Equiv.Perm (Fin 3)}
  {V : ι → PointedSkel ℚ (Equiv.Perm (Fin 3) × Multiplicative ℤ)}

/-- The scalar of a positive crossing of the first two strands in a row of lines. -/
theorem crossHom_val (hV : ∀ i, lines.grading.component (d i) (V i))
    (a b : Equiv.Perm (Fin 3) × ι) (r : List (Equiv.Perm (Fin 3) × ι)) :
    (crossHom lines d V hV 0 true (a :: b :: r)).1 =
      2 ^ ((V a.2).as.2.toAdd * (V b.2).as.2.toAdd) := by
  have key : ∀ {X Y X' Y' R : PointedSkel ℚ (Equiv.Perm (Fin 3) × Multiplicative ℤ)}
      (f : X ⊗ Y ⟶ X' ⊗ Y'), ((α_ X Y R).inv ≫ f ▷ R ≫ (α_ X' Y' R).hom).1 = f.1 := fun f => by
    simp
  refine (key _).trans ((PointedSkel.comp_val _ _).trans ?_)
  refine (congrArg (_ * ·) ((PointedSkel.whiskerRight_val _ _).trans rfl)).trans ((mul_one _).trans ?_)
  exact Units.val_zpow_eq_zpow_val _ _

/-- Cutting a row of lines in two has the scalar `1`. -/
theorem rowAppendIso_val : ∀ r r' : List (Equiv.Perm (Fin 3) × ι),
    (rowAppendIso lines V r r').hom.1 = 1 ∧ (rowAppendIso lines V r r').inv.1 = 1
  | [], _ => ⟨PointedSkel.leftUnitor_inv_val _, PointedSkel.leftUnitor_hom_val _⟩
  | _ :: r, r' =>
    ⟨((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
        ((PointedSkel.whiskerLeft_val _ _).trans (rowAppendIso_val r r').1)
        (PointedSkel.associator_inv_val _ _ _))).trans (one_mul 1),
      ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·) (PointedSkel.associator_hom_val _ _ _)
        ((PointedSkel.whiskerLeft_val _ _).trans (rowAppendIso_val r r').2))).trans (one_mul 1)⟩

end FurtherTheory.CrossedRibbon
