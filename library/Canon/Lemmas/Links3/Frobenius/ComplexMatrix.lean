import Canon.Lemmas.Links3.Frobenius.MatrixObject
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Data.Complex.Basic

/-!
# Rational two by two matrices as complex ones

Extension of scalars from the rational to the complex numbers, applied to the module of rational
`2 × 2` matrices.

## Main definitions

* `Published3.KnowledgeableFrobenius.complexBraided`: extension of scalars is a braided functor.
* `Published3.KnowledgeableFrobenius.complexify a`: the rational matrix `a` in the extended module.

## Main statements

* `Published3.KnowledgeableFrobenius.μ_complexify`: the coherence map on two rational matrices.
* `Published3.KnowledgeableFrobenius.complexify_injective`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct ChangeOfRings

noncomputable section

namespace Published3.KnowledgeableFrobenius

/-- Extension of scalars takes the interchange of two factors to the interchange of the extended
factors. -/
theorem map_braiding_δ (M N : ModuleCat.{0} ℚ) :
    (ModuleCat.extendScalars (algebraMap ℚ ℂ)).map (β_ M N).hom ≫
        Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (algebraMap ℚ ℂ)) N M =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (algebraMap ℚ ℂ)) M N ≫ (β_ _ _).hom :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap ℚ ℂ)).homEquiv _ _).injective <|
    ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl

/-- Extension of scalars from the rational to the complex numbers is a braided functor. -/
abbrev complexBraided : (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℚ ℂ)).Braided where
  braided M N := by
    rw [← cancel_epi (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (algebraMap ℚ ℂ)) M N),
      Functor.Monoidal.δ_μ_assoc, ← Category.assoc, ← map_braiding_δ, Category.assoc,
      Functor.Monoidal.δ_μ, Category.comp_id]

/-- A rational matrix as an element of the extension of scalars of the module of rational
matrices. -/
def complexify (a : Matrix (Fin 2) (Fin 2) ℚ) :
    (ModuleCat.extendScalars (algebraMap ℚ ℂ)).obj matrixObject.A :=
  (1 : ℂ) ⊗ₜ[ℚ, algebraMap ℚ ℂ] a

/-- The coherence map of extension of scalars on two rational matrices. -/
theorem μ_complexify (a b : Matrix (Fin 2) (Fin 2) ℚ) :
    Functor.LaxMonoidal.μ (ModuleCat.extendScalars (algebraMap ℚ ℂ)) matrixObject.A
      matrixObject.A (complexify a ⊗ₜ[ℂ] complexify b) =
      (1 : ℂ) ⊗ₜ[ℚ, algebraMap ℚ ℂ] (a ⊗ₜ[ℚ] b) :=
  ConcreteCategory.congr_hom (Functor.Monoidal.δ_μ (ModuleCat.extendScalars (algebraMap ℚ ℂ))
    matrixObject.A matrixObject.A) ((1 : ℂ) ⊗ₜ[ℚ, algebraMap ℚ ℂ] (a ⊗ₜ[ℚ] b))

/-- A rational matrix is determined by its image. -/
theorem complexify_injective : Function.Injective complexify := by
  intro a b h
  ext i j
  let p : matrixObject.A ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
    ModuleCat.ofHom (Matrix.entryLinearMap ℚ ℚ i j)
  have key (c : Matrix (Fin 2) (Fin 2) ℚ) :
      ((ModuleCat.extendScalars (algebraMap ℚ ℂ)).map p ≫
        Functor.OplaxMonoidal.η (ModuleCat.extendScalars (algebraMap ℚ ℂ))).hom (complexify c) =
      ((c i j : ℚ) : ℂ) := by
    rw [ModuleCat.extendScalars_η]
    exact mul_one ((c i j : ℚ) : ℂ)
  exact Rat.cast_injective (α := ℂ) ((key a).symm.trans ((congrArg _ h).trans (key b)))

end Published3.KnowledgeableFrobenius
