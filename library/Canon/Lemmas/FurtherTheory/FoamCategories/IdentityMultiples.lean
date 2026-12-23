/-
Multiples of identity 2-morphisms of presented 2-categories.
-/
import Canon.Bicategory.Presented
import Canon.Lemmas.Bicategory.ShiftedFormalSums

/-!
# Multiples of identity 2-morphisms

Adjoining shifts and formal sums to a graded presented 2-category kills no multiple of the identity
2-morphism of an object that the relations do not kill.

* `FurtherTheory.smul_id_eq_zero_iff`: when a multiple of the identity vanishes.
-/

namespace FurtherTheory

open CategoryTheory PresentedBicategory

/-- Between formal sums of shifted 1-morphisms a multiple of the identity 2-morphism of an object
vanishes exactly if the same multiple of the empty diagram is a combination of the relations. -/
theorem smul_id_eq_zero_iff {X L G : Type*} {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell ℤ L G)}
    [Bicategory.Grading (PresentedBicategory ℤ act reg dom cod R)] (x : X) (n : ℤ) :
    let o : PresentedBicategory ℤ act reg dom cod R := mk x
    let a : Bicategory.FormalSums (Bicategory.Shifted _) := (⟨o⟩ : Bicategory.Shifted _)
    n • 𝟙 (𝟙 a) = 0 ↔ n • 1 ∈ ideal ℤ act reg dom cod R x [] [] := by
  intro o a
  let F : (𝟙 a ⟶ 𝟙 a) →+ (𝟙 o ⟶ 𝟙 o) :=
    { toFun := fun η => (η PUnit.unit PUnit.unit).1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hF : Function.Injective F := fun η θ h => funext fun _ => funext fun _ => Subtype.ext h
  have h1 : F (𝟙 (𝟙 a)) = 𝟙 (𝟙 o) :=
    congrArg Subtype.val (Mat_.id_apply_self (𝟙 a :) PUnit.unit)
  rw [← map_eq_zero_iff F hF, map_zsmul, h1, id_eq_cell,
    ← int_smul_eq_zsmul (inferInstance : Module ℤ (𝟙 o ⟶ 𝟙 o)) n]
  exact cell_eq_zero_iff (f := 𝟙 o) (g := 𝟙 o) (hm := Submodule.smul_mem _ n (one_mem_cells x []))

end FurtherTheory
