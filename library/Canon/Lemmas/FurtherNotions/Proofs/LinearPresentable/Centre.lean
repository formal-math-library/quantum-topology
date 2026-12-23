import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.Assembly
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalOver
import Canon.Lemmas.InfinityCat.ModuleCategory.CentreFunctor
import Canon.Lemmas.InfinityCat.ModuleCategory.CentreUniqueness

/-!
# Linear presentable infinity-categories form a symmetric monoidal infinity-category

For a commutative algebra `B` in `Pr^L` the modules over `B` are the presentable infinity-categories
that are linear over `B`.  As `Pr^L` has geometric realisations, preserved by its tensor product in
each variable, they form a symmetric monoidal infinity-category, with no condition on `B`.  So every
associative algebra among them has a centre, and over the unit it is the centre of the underlying
algebra in `Pr^L`.

## Main results

* `FurtherNotions.LinearPresentable.isSymmetricMonoidal`
* `FurtherNotions.LinearPresentable.exists_isHochschildCentre`
* `FurtherNotions.LinearPresentable.isHochschildCentre_iff_underlying`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat
open FurtherTheory FieldTheoryResults.SurfaceTFT

namespace FurtherNotions.LinearPresentable

/-- Presentable infinity-categories form a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_prLTensor : IsSymmetricMonoidal PrLTensor.proj.{w, w + 1} :=
  PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{w, w + 1}
    InfinityCat.hasUniversalObject.{w}

variable (B : (commutativeAlgebras PrLTensor.proj.{w, w + 1}) _⦋0⦌)

/-- **Presentable infinity-categories that are linear over `B` form a symmetric monoidal
infinity-category**, for every commutative algebra `B` in `Pr^L`. -/
theorem isSymmetricMonoidal :
    IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj.{w, w + 1} B) :=
  have := isSymmetricMonoidal_prLTensor.{w}
  have : InnerFibration PrLTensor.proj.{w, w + 1} := PrLTensor.innerFibration_proj
  commutativeModulesOver.isSymmetricMonoidal_proj _ _
    (commutativeModules.isCoCartesianFibration_proj_of_transports hasTransports_prLTensor.{w})

variable {B} {A : assNerve.{w + 1 + 1} ⟶ commutativeModulesOver PrLTensor.proj.{w, w + 1} B}
  (hA : IsOperadMap AssociativeCut.forgetMap (commutativeModulesOver.proj PrLTensor.proj B) A)
include hA

/-- **Every algebra among linear presentable infinity-categories has a centre.** -/
theorem exists_isHochschildCentre :
    ∃ (T M Z : SSet.{w + 1}) (p : T ⟶ NDelta.{w + 1} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M),
      IsHochschildCentre (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B) A p r F :=
  let ⟨_, _, _, _, _, _, h⟩ := have := isSymmetricMonoidal B
    FurtherTheory.exists_isHochschildCentre (isOperadMap_forgetLinear B) hA
  ⟨_, _, _, _, _, _, h, .inr ⟨B, rfl⟩⟩

/-- **Over the unit of `Pr^L`** linearity is no condition: the centre of an algebra is that of the
underlying algebra in `Pr^L`. -/
theorem isHochschildCentre_iff_underlying
    (h : ∀ e, IsCoCartesianEdge PrLTensor.proj ((algebraSection PrLTensor.proj B).app (op ⦋1⦌) e))
    {T M Z : SSet.{w + 1}} {p : T ⟶ NDelta.{w + 1} 1} {r : M ⟶ T} {F : Z ⟶ (ihom M).obj M} :
    IsHochschildCentre (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B) A p r F ↔
      IsHochschildCentre PrLTensor.proj (𝟙 _) (A ≫ forgetLinear B) p r F :=
  have := isSymmetricMonoidal_prLTensor.{w}
  have := isSymmetricMonoidal B
  isHochschildCentre_iff_of_isTrivial h hA

end FurtherNotions.LinearPresentable
