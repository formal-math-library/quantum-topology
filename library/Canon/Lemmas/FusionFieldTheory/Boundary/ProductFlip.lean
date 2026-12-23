/-
Products of tensor categories with their factors exchanged.
-/
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.TensorCat.TC.Presentation

/-!
# Products with exchanged factors

Every product of two finite tensor categories has one with the factors exchanged.

## Main results

* `FusionFieldTheory.Boundary.exists_isFlip`
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

universe w

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

/-- Every product of `C` and `D` has an exchange of its factors. -/
theorem exists_isFlip (P : FinTensorCat.Product C D E) :
    ∃ P' : FinTensorCat.Product D C E, P.IsFlip P' := by
  let F := CategoryTheory.Prod.swap D.carrier C.carrier
  let : F.Monoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => Iso.refl _ }
  refine ⟨{ functor := F ⋙ P.functor, isDeligneTensorProduct := P.isDeligneTensorProduct.flip },
    fun c d => Iso.refl _, fun f g => ?_, fun c c' d d' => ?_, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change μ P.functor (c, d) (c', d') ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ P.functor (c, d) (c', d') ≫ P.functor.map (𝟙 _)
    simp
  · change ε P.functor ≫ 𝟙 _ = ε P.functor ≫ P.functor.map (𝟙 _)
    simp

end FusionFieldTheory.Boundary
