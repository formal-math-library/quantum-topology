import Canon.RingTheory.Bialgebra.ExtAlgebra
import Canon.TensorCat.UnitExt

/-!
# Maps out of the Yoneda algebra

An additive map out of `Ext^•(X, X)` is given by one in each degree.  This is the only file of the
finite generation argument that uses how the Yoneda algebra and its actions are built.

## Main definitions

* `GarsideBaxter.FiniteGeneration.yonedaLift`: the additive map given in each degree.

## Main statements

* `GarsideBaxter.FiniteGeneration.yoneda_of_injective`: a degree is included injectively.
* `GarsideBaxter.FiniteGeneration.bijective_of_map_of`: a map bijective in each degree is
  bijective.
* `GarsideBaxter.FiniteGeneration.extAction_eq_mapTo`,
  `GarsideBaxter.FiniteGeneration.unitExtAction_eq_mapTo`: the two actions as maps of functors.
-/

noncomputable section

universe t w w' v v' u u'

open CategoryTheory Abelian MonoidalCategory

namespace GarsideBaxter.FiniteGeneration

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C} {M : Type*}
  [AddCommMonoid M]

/-- The additive map out of the Yoneda algebra given in each degree. -/
def yonedaLift (f : ∀ n, Ext X X n →+ M) : ExtAlgebra X →+ M :=
  DirectSum.toAddMonoid f

/-- The value of the lift in one degree. -/
theorem yonedaLift_of (f : ∀ n, Ext X X n →+ M) (n : ℕ) (x : Ext X X n) :
    yonedaLift f (ExtAlgebra.of n x) = f n x :=
  DirectSum.toAddMonoid_of f n x

/-- A degree is included injectively in the Yoneda algebra. -/
theorem yoneda_of_injective (n : ℕ) :
    Function.Injective (ExtAlgebra.of (X := X) n) :=
  DirectSum.of_injective n

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] {Y : D}

/-- An additive map which is bijective in each degree is bijective. -/
theorem bijective_of_map_of {F : Type*} [FunLike F (ExtAlgebra X) (ExtAlgebra Y)]
    [AddMonoidHomClass F (ExtAlgebra X) (ExtAlgebra Y)] (φ : F)
    (g : ∀ n, Ext X X n →+ Ext Y Y n)
    (hφ : ∀ n x, φ (ExtAlgebra.of n x) = ExtAlgebra.of n (g n x))
    (hg : ∀ n, Function.Bijective (g n)) : Function.Bijective φ := by
  let ψ : ExtAlgebra Y →+ ExtAlgebra X := yonedaLift fun n =>
    (ExtAlgebra.of n).comp (AddEquiv.ofBijective (g n) (hg n)).symm.toAddMonoidHom
  have hψ : ∀ n y, ψ (ExtAlgebra.of n y) =
      ExtAlgebra.of n ((AddEquiv.ofBijective (g n) (hg n)).symm y) := fun n y => yonedaLift_of _ n y
  refine Function.bijective_iff_has_inverse.2 ⟨ψ, fun x => ?_, fun y => ?_⟩
  · induction x using ExtAlgebra.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | of' n f =>
      rw [hφ, hψ]
      exact congrArg _ ((AddEquiv.ofBijective (g n) (hg n)).symm_apply_apply f)
  · induction y using ExtAlgebra.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | of' n f =>
      rw [hψ, hφ]
      exact congrArg _ ((AddEquiv.ofBijective (g n) (hg n)).apply_symm_apply f)

/-- The action on the self-extensions of a module, as the map of the tensor functor. -/
theorem extAction_eq_mapTo {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (N : ModuleCat.{u} H) :
    Bialgebra.extAction (k := k) N = ExtAlgebra.mapTo k (Bialgebra.tensorRightFunctor k N)
      (Bialgebra.trivialTensorIso k N) := by
  delta Bialgebra.extAction
  rfl

/-- The action on the self-extensions of an object, as the map of the tensor functor. -/
theorem unitExtAction_eq_mapTo (k : Type t) [Field k] [Linear k C] [MonoidalCategory C]
    [TensorCat.IsMultitensor k C] [MonoidalPreadditive C] [MonoidalLinear k C] (Z : C)
    [Limits.PreservesFiniteLimits (tensorRight Z)]
    [Limits.PreservesFiniteColimits (tensorRight Z)] :
    TensorCat.unitExtAction k Z = ExtAlgebra.mapTo k (tensorRight Z) (λ_ Z) := by
  delta TensorCat.unitExtAction
  rfl

end GarsideBaxter.FiniteGeneration

end
