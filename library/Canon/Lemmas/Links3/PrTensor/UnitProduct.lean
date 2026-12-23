/-
The relative tensor product of a tensor category with a module category over itself.
-/
import Canon.Lemmas.PrTensor.BimodZero
import Canon.Lemmas.PrTensor.Bimodule
import Canon.PrTensor.RelativeProduct

/-!
# The relative tensor product `A ⊠_A N`

* `Published3.unitProduct A N`: the module category `N` with the action of `A` is a relative
  Deligne–Kelly tensor product of `A` and `N` over `A`.
* `Published3.isCocontinuousLinear_const`: the constant functor at a zero object is cocontinuous and
  linear.
-/

namespace Published3

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

universe u

variable {k : Type u} [Field k]

/-- The module category `N` of `A`, with the action functor `(a, n) ↦ a ⊙ₗ n`, as the relative
Deligne–Kelly tensor product `A ⊠_A N`. -/
def unitProduct (A : Type (u + 1)) [Category.{u} A] [MonoidalCategory A] [Preadditive A]
    [Linear k A] (N : Type (u + 1)) [Category.{u} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction A N] (hN : IsLocallyPresentable.{u} N)
    (h : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A N)) :
    RelativeDeligneKellyProduct k A A N where
  carrier := N
  functor := BalancedFunctor.ofLeftAction k A N h.isRightExactBilinear
  isUniversal := isRelativeDeligneKellyProduct_ofLeftAction hN h

variable (k) in
/-- The vector spaces with the tensor product, as the relative tensor product `Vect ⊠_Vect Vect`. -/
def vectProduct : RelativeDeligneKellyProduct k (ModuleCat.{u} k) (ModuleCat.{u} k)
    (ModuleCat.{u} k) :=
  unitProduct (ModuleCat.{u} k) (ModuleCat.{u} k) (isPrTensor_moduleCat k).locallyPresentable
    (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor

/-- The constant functor at a zero object is additive, linear and preserves colimits. -/
theorem isCocontinuousLinear_const {X Y : Type (u + 1)} [Category.{u} X] [Preadditive X]
    [Linear k X] [Category.{u} Y] [Preadditive Y] [Linear k Y] {z : Y} (hz : IsZero z) :
    IsCocontinuousLinear k ((Functor.const X).obj z) :=
  ⟨⟨fun {_ _ _ _} => hz.eq_of_src _ _⟩, ⟨fun _ _ => hz.eq_of_src _ _⟩,
    PrTensorLemmas.preservesColimitsOfSize_const_of_isZero hz⟩

variable (k) in
/-- The constant functor at the zero space is not the identity functor of the vector spaces. -/
theorem isEmpty_const_iso_id :
    IsEmpty ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k PUnit.{u + 1}) ≅
      𝟭 (ModuleCat.{u} k)) := by
  refine ⟨fun e => ?_⟩
  have h : IsZero (ModuleCat.of k k) :=
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit.{u + 1})).of_iso
      (e.app (ModuleCat.of k k)).symm
  exact one_ne_zero (α := k) (congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom 1)
    (h.eq_of_src (𝟙 _) 0))

end Published3
