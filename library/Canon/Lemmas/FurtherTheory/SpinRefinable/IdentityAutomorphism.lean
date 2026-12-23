/-
The automorphism of the identity functor given by the double braiding with an invertible object.
-/
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.FusionGrading

/-!
# The automorphism of the identity functor of an invertible object

The double braiding with an invertible object `X` is `𝟙 X ⊗ α`, for an automorphism `α` of the
identity functor.

* `FurtherTheory.isEquivalence_tensorLeft`: the tensor product with an invertible object is an
  equivalence.
* `FurtherTheory.doubleBraiding_iff_exists_aut`: the double braidings with an invertible object are
  given scalars exactly when these are the values of its automorphism.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherTheory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product with an invertible object is an equivalence. -/
theorem isEquivalence_tensorLeft {X : C} (hX : IsInvertible X) : (tensorLeft X).IsEquivalence := by
  obtain ⟨Z, ⟨e⟩, ⟨e'⟩⟩ := (exists_exactPairing_isIso_iff X).1 hX
  exact (CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Z)
    ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso e'.symm ≪≫ tensorLeftTensor Z X)
    ((tensorLeftTensor X Z).symm ≪≫ (tensoringLeft C).mapIso e ≪≫
      leftUnitorNatIso C)).isEquivalence_functor

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] [IsFusion k C]

/-- The double braidings of an invertible object with the simple objects are the scalars `s`
exactly when the automorphism of the identity functor that it defines acts by these scalars. -/
theorem doubleBraiding_iff_exists_aut {X : C} (hX : IsInvertible X) (s : SimpleClass C → k) :
    (∀ b : SimpleClass C, (β_ X b.out).hom ≫ (β_ b.out X).hom = s b • 𝟙 (X ⊗ b.out)) ↔
      ∃ α : Aut (𝟭 C), (∀ Y : C, X ◁ α.hom.app Y = (β_ X Y).hom ≫ (β_ Y X).hom) ∧
        ∀ b : SimpleClass C, α.hom.app b.out = s b • 𝟙 b.out := by
  have := isEquivalence_tensorLeft hX
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  constructor
  · intro h
    have hp : ∀ Y : C, X ◁ (tensorLeft X).preimage ((β_ X Y).hom ≫ (β_ Y X).hom) =
        (β_ X Y).hom ≫ (β_ Y X).hom := fun Y => (tensorLeft X).map_preimage _
    let α : Aut (𝟭 C) := NatIso.ofComponents
      (fun Y => (tensorLeft X).preimageIso (β_ X Y ≪≫ β_ Y X)) fun {Y Z} f =>
        (tensorLeft X).map_injective (by simp [hp])
    exact ⟨α, hp, fun b => (tensorLeft X).map_injective
      ((hp b.out).trans ((h b).trans (by simp [MonoidalLinear.whiskerLeft_smul])))⟩
  · rintro ⟨α, hα, h⟩ b
    have := hα b.out
    rw [h b] at this
    exact this.symm.trans (by simp [MonoidalLinear.whiskerLeft_smul])

end FurtherTheory
