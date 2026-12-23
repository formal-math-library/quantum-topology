import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Presentation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedProductSections
import Canon.LanglandsStatement.ExtensionCharacter

/-!
# Functions on an affine open times an affine scheme

For an affine open `U` of a scheme `C` over `k` the functions on `U × Spec R` are `O(U) ⊗ R`.

## Main definitions

* `LanglandsStatement.chartCoordinates`: the comparison map.

## Main results

* `LanglandsStatement.bijective_chartCoordinates`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands BunUnipotent.Cospan
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))} (R : CommAlgCat.{u} k)

/-- Functions on an open of `C` as functions on its inverse image in `C × Spec R`. -/
def baseInclusion (U : C.left.Opens) :
    overSections C.hom U →ₐ[k]
      overSections (C ⊗ affineBase R).hom ((fst C (affineBase R)).left ⁻¹ᵁ U) :=
  overMap (fst C (affineBase R)).left (Over.w _) le_rfl

/-- The scalars as functions on the inverse image. -/
def scalarInclusion (U : C.left.Opens) :
    R →ₐ[k] overSections (C ⊗ affineBase R).hom ((fst C (affineBase R)).left ⁻¹ᵁ U) :=
  (overMap (snd C (affineBase R)).left (Over.w _) le_top).comp (toSpecSections R)

/-- The comparison of `O(U) ⊗ R` with the functions on `U × Spec R`. -/
def chartCoordinates (U : C.left.Opens) :
    overSections C.hom U ⊗[k] R →ₐ[k]
      overSections (C ⊗ affineBase R).hom ((fst C (affineBase R)).left ⁻¹ᵁ U) :=
  Algebra.TensorProduct.lift (baseInclusion R U) (scalarInclusion R U)
    fun _ _ ↦ Commute.all _ _

/-- The comparison on a pure tensor. -/
theorem chartCoordinates_tmul (U : C.left.Opens) (o : overSections C.hom U) (r : R) :
    chartCoordinates R U (o ⊗ₜ r) = baseInclusion R U o * scalarInclusion R U r :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- **The functions on an affine open times `Spec R`.** -/
theorem bijective_chartCoordinates {U : C.left.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (chartCoordinates R U) :=
  bijective_productSectionsMap C.hom U hU

end LanglandsStatement
