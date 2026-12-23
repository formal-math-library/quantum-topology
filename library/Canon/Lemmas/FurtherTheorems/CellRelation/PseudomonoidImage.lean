/-
Related homomorphisms carry a pseudomonoid to related cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.Lemmas.FurtherTheorems.CellRelation.SymmetricHomomorphism

/-!
# The images of a pseudomonoid under related homomorphisms

Let the cells of a symmetric monoidal bicategory `N` be related to those of `N'`, with the symmetric
monoidal structures, and let `Z` and `Z'` be related homomorphisms `M → N` and `M → N'`.  Then the
cells of the image of a balanced pseudomonoid of `M` under `Z` are related to those of the image
under `Z'`.

## Main results

* `FurtherTheorems.CellRelation.hom_mapMul`, `hom_mapOne`, `iso_mapAssoc`, `iso_mapLeftUnit`,
  `iso_mapRightUnit`, `iso_mapBraid`, `iso_mapTwist`: the cells of the images are related.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheorems.CellRelation

attribute [local instance] Functor.obj Functor.map Functor.map₂ Functor.mapId Functor.mapComp
  Trans.app Trans.naturality
  Tensor.obj Tensor.hom Tensor.cell Tensor.idIso Tensor.tensorator Tensor.assocApp Tensor.assocNat
  Unit.unit Unit.lApp Unit.rApp Braided.bApp
  Homomorphism.ι Homomorphism.ω Homomorphism.γ Homomorphism.δ Homomorphism.u

variable {M : SymMonBicat.{w, v, u}} {N : SymMonBicat.{w₁, v₁, u₁}} {N' : SymMonBicat.{w₂, v₂, u₂}}
  (R : CellRelation N.carrier N'.carrier) [R.Symmetric] {Z : SymmetricMonoidalHomomorphism M N}
  {Z' : SymmetricMonoidalHomomorphism M N'} [R.Homomorphism Z Z'] (P : Pseudomonoid M.monoidal)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 20000

omit [R.Symmetric] in
theorem hom_mapMul : R.Hom (Z.mapMul P) (Z'.mapMul P) :=
  inferInstanceAs (R.Hom (Z.χ.hom.app _ ≫ Z.map P.mul) (Z'.χ.hom.app _ ≫ Z'.map P.mul))

omit [R.Symmetric] in
theorem hom_mapOne : R.Hom (Z.mapOne P) (Z'.mapOne P) :=
  inferInstance

theorem iso_mapAssoc : R.Iso (Z.mapAssoc P) (Z'.mapAssoc P) := by
  unfold MonoidalHomomorphism.mapAssoc TensorComparison.mapAssoc mapMulLeft mapMulRight χNatRight
    χNatLeft χNat ωFig Pseudofunctor.mapComp₃ tensorComparisonNat TensorAssociator.tensorCompRight
    TensorAssociator.tensorCompLeft χApp
  infer_instance

theorem iso_mapLeftUnit : R.Iso (Z.mapLeftUnit P) (Z'.mapLeftUnit P) := by
  unfold MonoidalHomomorphism.mapLeftUnit TensorComparison.mapLeftUnit mapMulLeft χNatRight χNat
    γFig tensorComparisonNat TensorAssociator.tensorCompRight χApp
  infer_instance

theorem iso_mapRightUnit : R.Iso (Z.mapRightUnit P) (Z'.mapRightUnit P) := by
  unfold MonoidalHomomorphism.mapRightUnit TensorComparison.mapRightUnit mapMulRight χNatLeft χNat
    tensorComparisonNat TensorAssociator.tensorCompLeft χApp
  infer_instance

theorem iso_mapBraid {A : M.carrier} {m : M.monoidal.tensorObj A A ⟶ A}
    (β : m ≅ M.sylleptic.braiding.bApp A A ≫ m) : R.Iso (Z.mapBraid β) (Z'.mapBraid β) := by
  unfold BraidedMonoidalHomomorphism.mapBraid TensorComparison.mapBraid χApp
  infer_instance

omit [R.Symmetric] in
theorem iso_mapTwist {A : M.carrier} (θ : 𝟙 A ≅ 𝟙 A) : R.Iso (Z.mapTwist θ) (Z'.mapTwist θ) := by
  unfold Pseudofunctor.mapTwist
  infer_instance

end FurtherTheorems.CellRelation
