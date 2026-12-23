/-
Morphisms out of the simple objects of the matrix model.
-/
import Canon.Lemmas.FusionMat.Channel
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of the spaces of morphisms out of a simple object

`FusionMat.finrank_unitObj_hom`: they count the summands of one label.
-/

universe u v

open CategoryTheory

namespace FusionMat
attribute [local instance] Obj.fintype
variable {k : Type v} [Field k] {S : Type u} [DecidableEq S]

/-- The morphisms out of the simple object of label `s` have one coordinate for each summand of
label `s`. -/
theorem finrank_unitObj_hom (s : S) (X : Obj k S) :
    Module.finrank k (unitObj (k := k) s ⟶ X) = Fintype.card {i : X.1 // X.2.2 i = some s} := by
  classical
  let e : (unitObj (k := k) s ⟶ X) ≃ₗ[k] ({i : X.1 // X.2.2 i = some s} → k) :=
    { toFun := fun f i => f.1 (star s) i.1
      map_add' := fun f g => funext fun i => rfl
      map_smul' := fun c f => funext fun i => rfl
      invFun := fun g => ⟨fun _ i => if h : X.2.2 i = some s then g ⟨i, h⟩ else 0, fun _ i h =>
        dif_neg fun h' => h ⟨h'.symm, by simp [unitObj]⟩⟩
      left_inv := fun f => hom_ext fun j i => by
        by_cases h : X.2.2 i = some s
        · simp only [dif_pos h]
          rw [eq_star j]
        · simp only [dif_neg h]
          exact (val_eq_zero f fun h' => h h'.1.symm).symm
      right_inv := fun g => funext fun i => dif_pos i.2 }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

end FusionMat
