import Canon.Analysis.InnerProductSpace.Hil
import Canon.TensorCat.CStarPositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Hilbert spaces as a dagger category

The category `Hil` of Hilbert spaces and bounded linear maps is linear over `ℂ`, with the adjoint
as dagger. A file that uses these structures makes them local instances.

## Main definitions

* `FurtherNotions.HilbertSpaces.preadditive`, `FurtherNotions.HilbertSpaces.linear`: sums and multiples of
  bounded linear maps.
* `FurtherNotions.HilbertSpaces.daggerCategory`: the adjoint of bounded linear maps.

## Main results

* `FurtherNotions.HilbertSpaces.isCStarPositive`: `f† ∘ f` has a square root, so the dagger is
  positive.
* `FurtherNotions.HilbertSpaces.spectralRadius_comp_dagger`: the spectral radius of `f† ∘ f` is the
  square of the operator norm of `f`.
-/

universe u

namespace FurtherNotions.HilbertSpaces

open CategoryTheory TensorCat
open scoped ENNReal

/-- Bounded linear maps are added pointwise. -/
@[instance_reducible]
def preadditive : Preadditive Hil.{u} where
  homGroup X Y := inferInstanceAs (AddCommGroup (X →L[ℂ] Y))
  add_comp _ _ _ f f' g := ContinuousLinearMap.comp_add g f f'
  comp_add _ _ _ f g g' := ContinuousLinearMap.add_comp g g' f

attribute [local instance] preadditive

/-- Bounded linear maps are multiplied by numbers pointwise. -/
@[instance_reducible]
def linear : Linear ℂ Hil.{u} where
  homModule X Y := inferInstanceAs (Module ℂ (X →L[ℂ] Y))
  smul_comp _ _ _ r f g := ContinuousLinearMap.comp_smul g r f
  comp_smul _ _ _ f r g := ContinuousLinearMap.smul_comp r g f

attribute [local instance] linear

/-- The dagger is the adjoint of bounded linear maps. -/
@[instance_reducible]
noncomputable def daggerCategory : DaggerCategory Hil.{u} where
  dagger {X Y} := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := X) (F := Y)).toLinearEquiv.toLinearMap
  dagger_comp f g := ContinuousLinearMap.adjoint_comp g f
  dagger_dagger f := ContinuousLinearMap.adjoint_adjoint f

attribute [local instance] daggerCategory

/-- A morphism as the bounded linear map that it is. -/
def toMap {X Y : Hil.{u}} (f : X ⟶ Y) : X →L[ℂ] Y := f

/-- The endomorphisms of a Hilbert space in the category are its algebra of bounded operators. -/
def endEquiv (X : Hil.{u}) : End X ≃ₐ[ℂ] (X →L[ℂ] X) where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' r := (Algebra.algebraMap_eq_smul_one (A := X →L[ℂ] X) r).symm

/-- The dagger of Hilbert spaces is positive: `f† ∘ f` is the square of its square root. -/
theorem isCStarPositive : IsCStarPositive Hil.{u} := by
  intro X Y f
  let a : X →L[ℂ] X := ContinuousLinearMap.adjoint (toMap f) ∘L toMap f
  have ha : 0 ≤ a := (ContinuousLinearMap.nonneg_iff_isPositive a).2
    (ContinuousLinearMap.isPositive_adjoint_comp_self (toMap f))
  have hs : ContinuousLinearMap.adjoint (CFC.sqrt a) = CFC.sqrt a :=
    (CFC.sqrt_nonneg a).isSelfAdjoint
  refine ⟨(CFC.sqrt a : X →L[ℂ] X), ?_⟩
  change a = ContinuousLinearMap.adjoint (CFC.sqrt a) ∘L CFC.sqrt a
  rw [hs]
  exact (CFC.sqrt_mul_sqrt_self a ha).symm

/-- The spectral radius of `f† ∘ f` is the square of the operator norm of `f`. -/
theorem spectralRadius_comp_dagger {X Y : Hil.{u}} (f : X ⟶ Y) :
    spectralRadius ℂ (End.of (f ≫ DaggerCategory.dagger f)) = ‖toMap f‖ₑ ^ 2 := by
  let a : X →L[ℂ] X := ContinuousLinearMap.adjoint (toMap f) ∘L toMap f
  have ha : IsSelfAdjoint a := ((ContinuousLinearMap.nonneg_iff_isPositive a).2
    (ContinuousLinearMap.isPositive_adjoint_comp_self (toMap f))).isSelfAdjoint
  have h : spectralRadius ℂ (End.of (f ≫ DaggerCategory.dagger f)) = spectralRadius ℂ a := by
    unfold spectralRadius
    rw [← AlgEquiv.spectrum_eq (endEquiv X)]
    rfl
  have hn : ‖a‖₊ = ‖toMap f‖₊ ^ 2 := NNReal.eq <| by
    rw [sq]
    exact ContinuousLinearMap.norm_adjoint_comp_self (toMap f)
  rw [h, ha.spectralRadius_eq_nnnorm, hn]
  exact ENNReal.coe_pow _ 2

end FurtherNotions.HilbertSpaces
