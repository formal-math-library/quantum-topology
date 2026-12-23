import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.CenterOverLinear
import Canon.TensorCat.DrinfeldCenter
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Centres of module categories and of abelian categories

* `FurtherTheory.monoidalLinear_moduleCat`: for an algebra `R` over a field `k` the tensor
  product of `R`-modules is `k`-bilinear.
* `FurtherTheory.exists_abelian_drinfeldCenter`: the centre of an abelian monoidal category
  with exact tensor product is abelian, with the addition of morphisms of the category, and the
  forgetful functor is exact.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

/-- For a commutative algebra `R` over a field `k`, the tensor product of `R`-modules is
`k`-linear in each variable. -/
theorem monoidalLinear_moduleCat (k : Type w) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    MonoidalLinear k (ModuleCat.{u} R) := by
  have key : ∀ {Y Z : ModuleCat.{u} R} (r : k) (f : Y ⟶ Z),
      r • f = algebraMap k R r • f := by
    intro Y Z r f
    ext y
    rfl
  refine ⟨fun X {Y Z} r f => ?_, fun r {Y Z} f X => ?_⟩
  · rw [key, key, MonoidalLinear.whiskerLeft_smul]
  · rw [key, key, MonoidalLinear.smul_whiskerRight]

/-- The centre of an abelian monoidal category with exact tensor product, with the addition of
morphisms of the category, is abelian, and the forgetful functor is exact. -/
theorem exists_abelian_drinfeldCenter (C : Type u) [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C]
    [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
    [∀ U : C, PreservesFiniteLimits (tensorRight U)]
    [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
    [∀ U : C, PreservesFiniteColimits (tensorRight U)] :
    (∃ a : Abelian (TensorCat.DrinfeldCenter C),
        a.toPreadditive = TensorCat.DrinfeldCenter.instPreadditive) ∧
      PreservesFiniteLimits (TensorCat.DrinfeldCenter.forget C) ∧
        PreservesFiniteColimits (TensorCat.DrinfeldCenter.forget C) := by
  let abZ : Abelian (Center C) := CategoryTheory.Center.abelian
  have hp : abZ.toPreadditive =
      (TensorCat.DrinfeldCenter.instPreadditive : Preadditive (TensorCat.DrinfeldCenter C)) := by
    apply Preadditive.ext
    funext X Y
    apply AddCommGroup.ext
    rfl
  refine ⟨⟨abZ, hp⟩, ?_⟩
  let : Abelian (TensorCat.DrinfeldCenter C) := abZ
  let F := TensorCat.DrinfeldCenter.forget C
  have : F.Additive := ⟨fun {X Y} {f g} => rfl⟩
  have hker : ∀ {X Y : TensorCat.DrinfeldCenter C} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) F := fun {X Y} f =>
    preservesLimit_of_preserves_limit_cone (CategoryTheory.Center.kernelIsLimit f)
      ((KernelFork.isLimitMapConeEquiv _ F).symm (kernelIsKernel _))
  have hcok : ∀ {X Y : TensorCat.DrinfeldCenter C} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) F := fun {X Y} f =>
    preservesColimit_of_preserves_colimit_cocone (CategoryTheory.Center.cokernelIsColimit f)
      ((CokernelCofork.isColimitMapCoconeEquiv _ F).symm (cokernelIsCokernel _))
  have hbb : @HasBinaryBiproducts (TensorCat.DrinfeldCenter C) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ TensorCat.DrinfeldCenter.instPreadditive) := by
    rw [← hp]
    exact @Abelian.hasBinaryBiproducts (Center C) _ abZ
  exact ⟨Functor.preservesFiniteLimits_of_preservesKernels F,
    Functor.preservesFiniteColimits_of_preservesCokernels F⟩

end FurtherTheory

end
