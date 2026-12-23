import Canon.LanglandsStatement.GradedVec

/-!
# The symmetry of graded vector spaces without signs

## Main results

* `LanglandsStatement.FinGradedVec.eq_plainSymmetry_iff`.
-/

universe u

open CategoryTheory MonoidalCategory GradedObject.Monoidal

namespace LanglandsStatement

/-- **The plain symmetry** is the only map that exchanges the factors in all pairs of degrees, with
no sign. -/
theorem FinGradedVec.eq_plainSymmetry_iff {k : Type u} [Field k] {Λ : Type u}
    [AddCommMonoid Λ] [DecidableEq Λ] {A B : FinGradedVec k Λ} (φ : A ⊗ B ⟶ B ⊗ A) :
    φ = (FinGradedVec.plainSymmetry.braiding A B).hom ↔ ∀ (a b l : Λ) (h : a + b = l),
      ιTensorObj A.obj B.obj a b l h ≫ φ.hom l =
        (β_ (A.obj a) (B.obj b)).hom ≫ ιTensorObj B.obj A.obj b a l ((add_comm b a).trans h) := by
  have h₁ (a b l : Λ) (h : a + b = l) : ιTensorObj A.obj B.obj a b l h ≫
      (GradedObject.Monoidal.braiding A.obj B.obj).hom l = (β_ (A.obj a) (B.obj b)).hom ≫
        ιTensorObj B.obj A.obj b a l ((add_comm b a).trans h) :=
    ι_tensorObjDesc (fun a b h => (β_ (A.obj a) (B.obj b)).hom ≫
      ιTensorObj B.obj A.obj b a l ((add_comm b a).trans h)) a b h
  refine ⟨fun h => h ▸ h₁, fun h => ?_⟩
  refine ObjectProperty.hom_ext _ (funext fun l => tensorObj_ext _ _ fun a b hab => ?_)
  exact (h a b l hab).trans (h₁ a b l hab).symm

end LanglandsStatement
