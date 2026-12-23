/-
The suspension of a braided fusion category is the 2-category of its module categories.
-/
import Canon.HigherFusion.FusionTwo.IsSuspension
import Canon.Lemmas.FurtherTheory.FusionTwo.SuspensionUnique
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SuspensionProducts

/-!
# The suspension of a braided fusion category

The braiding of a braided fusion category `B` makes its delooping a monoidal 2-category, and this
structure induces one on the 2-category of the module categories over `B`, the completion of the
delooping. The suspensions of `B` are the monoidal 2-categories that are equivalent to it.

## Main results

* `HigherFusion.isSuspension_iff`: the description of the suspensions.
* `HigherFusion.exists_isSuspension`: there is one, and it is a fusion 2-category.
-/

universe w v u w' v' u'

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory Limits

namespace HigherFusion

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (B : Type (max u v)) [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]

/-- **The suspension of a braided fusion category.** Let `M` be a monoidal structure on the
2-category of the module categories over `B` that extends the structure which the braiding gives
the delooping of `B`. A linear monoidal 2-category is a suspension of `B` exactly if it is
monoidally equivalent to `M`. -/
theorem isSuspension_iff {M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
    (d : DeloopingExtension M) {D : Type u'} [Bicategory.{w', v'} D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D} :
    IsSuspension k B MD ↔ AreMonoidallyEquivalent k MD M := by
  refine ⟨fun ⟨_, _, d', _, h, _⟩ => FurtherTheory.areMonoidallyEquivalent_trans h
    (FurtherTheory.areMonoidallyEquivalent_of_deloopingExtension.{w, v, u} k d' d), fun h => ?_⟩
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k B
  have : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
    inferInstanceAs (IsIdempotentComplete B)
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k Bᴹᵒᵖ
  have : ∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b) := fun a b =>
    inferInstanceAs (IsIdempotentComplete
      ((show Bicategory.MonoidalDelooping Bᴹᵒᵖ from a) ⟶ b))
  have := TensorCat.IsMultitensor.hasCoequalizers k Bᴹᵒᵖ
  have := TensorCat.IsMultitensor.preservesColimits_tensorLeft k (C := Bᴹᵒᵖ)
  have := TensorCat.IsMultitensor.preservesColimits_tensorRight k (C := Bᴹᵒᵖ)
  have key {M' : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
      (d' : DeloopingExtension M') : AreMonoidallyEquivalent k MD M' :=
    FurtherTheory.areMonoidallyEquivalent_trans h
      (FurtherTheory.areMonoidallyEquivalent_of_deloopingExtension.{w, v, u} k d d')
  -- the products over `B` are chosen for the reversed braiding of the opposite category
  let _ := reverseBraiding B
  obtain ⟨P⟩ := TensorCat.Suspension.nonempty_products.{w, v, u} k B
  refine ⟨P.monoidalBicategory, Suspension.completion.{w, v, u} k B,
    Suspension.deloopingExtension.{w, v, u} k B P,
    Suspension.nonempty_relativeDeligneTensor.{w, v, u} k B P,
    key (Suspension.deloopingExtension.{w, v, u} k B P),
    Suspension.completion_isEquivalence.{w, v, u} k B, ⟨Suspension.completionEquiv.{w, v, u} k B⟩,
    fun Q R => ?_⟩
  obtain ⟨e, he₁, he₂⟩ := exists_iso_tensorMonad Q R
  exact ⟨tensorMonad Q R, e, he₁, he₂, nonempty_tensorObj_equivalence.{w, v, u} k B P Q R⟩

/-- **Every braided fusion category has a suspension**: the structure of the delooping extends to
the 2-category of the module categories, which is then a fusion 2-category. -/
theorem exists_isSuspension :
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ),
      Nonempty (DeloopingExtension M) ∧ IsSuspension k B M ∧ IsFusionTwoCategory k M := by
  have hl := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  have hf := SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u} (k := k) (A := Bᴹᵒᵖ)
  have key {M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
      (d : DeloopingExtension M) : IsSuspension k B M :=
    (isSuspension_iff.{w, v, u} k B d).2 (areMonoidallyEquivalent_refl k M)
  let _ := reverseBraiding B
  obtain ⟨P⟩ := TensorCat.Suspension.nonempty_products.{w, v, u} k B
  have d := Suspension.deloopingExtension.{w, v, u} k B P
  exact ⟨P.monoidalBicategory, ⟨d⟩, key d,
    { isLinear := Suspension.isLinear_monoidalBicategory P
      isFiniteSemisimpleTwoCategory := hf
      exists_rightDual := fun X => P.exists_rightDual.{w, v, u} hf X
      exists_leftDual := fun X => P.exists_leftDual.{w, v, u} hf X
      simple_unit := TensorCat.Suspension.simple_id_regular_mop k B }⟩

end HigherFusion
