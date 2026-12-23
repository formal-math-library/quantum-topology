import Canon.CategoryTheory.Monoidal.Module.Rigid
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Other.Proofs.Category.RigidCompactlyGenerated
import Canon.PrTensor.Basic
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Rigid tensor categories with compact generators

Let `k` be a field and `C` a braided monoidal `k`-linear category. The proofs on factorization
homology call `C` rigid and compactly generated when it is locally finitely presentable, its tensor
product is bilinear, cocontinuous in each variable and keeps compact objects, its unit is compact,
and each compact object has both duals. This is the official notion of a rigid tensor category in
the world of compactly generated presentable categories, `CategoryTheory.LFPCat.IsRigid`.

The cp-rigid tensor categories, `PrTensor.IsCpRigid`, are other ones: there enough compact objects
are projective, and only those need duals. When there are enough compact projective objects, a
category is rigid and compactly generated exactly when it is cp-rigid, its unit is compact, and its
other compact objects have duals too.

## Main statements

* `Published2.Links.PresentableTensor.isRigidCompactlyGenerated_iff`: the notion of the proofs is
  the official one.
* `Published2.Links.PresentableTensor.isRigidCompactlyGenerated_iff_isCpRigid`: comparison with
  cp-rigid tensor categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace Published2.Links.PresentableTensor

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- **Rigid tensor categories with compact generators.** A braided monoidal linear category is
rigid and compactly generated in the sense of the proofs exactly when it is a rigid tensor category
among the compactly generated presentable categories, in the official sense. -/
theorem isRigidCompactlyGenerated_iff :
    Canon.IsRigidCompactlyGenerated k C ↔
      ∃ (_ : IsLocallyFinitelyPresentable.{v} C)
        (_ : LFPCat.IsTensorCategory (⟨⟨C⟩⟩ : LFPCat.{w, v, u} k)),
        LFPCat.IsRigid (⟨⟨C⟩⟩ : LFPCat.{w, v, u} k) := by
  constructor
  · intro h
    refine ⟨h.isLocallyFinitelyPresentable, ?_, fun X hX => ?_⟩
    · have := h.isLocallyFinitelyPresentable
      exact
        { isBilinearCocontinuous_tensor :=
            ⟨fun X => ⟨inferInstanceAs (tensorLeft X).Additive,
              inferInstanceAs ((tensorLeft X).Linear k), h.preservesColimits_tensorLeft X⟩,
            fun X => ⟨inferInstanceAs (tensorRight X).Additive,
              inferInstanceAs ((tensorRight X).Linear k), h.preservesColimits_tensorRight X⟩⟩
          isFinitelyPresentable_tensorUnit := h.isFinitelyPresentable_unit
          isFinitelyPresentable_tensorObj := fun hX hY => h.isFinitelyPresentable_tensor _ _ hX hY }
    · obtain ⟨⟨l⟩, ⟨r⟩⟩ := h.hasDuals_of_compact X hX
      exact ⟨⟨_, ⟨r.exact⟩⟩, ⟨_, ⟨l.exact⟩⟩⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact
      { isLocallyFinitelyPresentable := h₁
        preservesColimits_tensorLeft := fun X =>
          (h₂.isBilinearCocontinuous_tensor.1 X).choose_spec.2
        preservesColimits_tensorRight := fun X =>
          (h₂.isBilinearCocontinuous_tensor.2 X).choose_spec.2
        isFinitelyPresentable_unit := h₂.isFinitelyPresentable_tensorUnit
        isFinitelyPresentable_tensor := fun _ _ hX hY => h₂.isFinitelyPresentable_tensorObj hX hY
        hasDuals_of_compact := fun X hX =>
          have ⟨⟨Y, ⟨e⟩⟩, ⟨Z, ⟨e'⟩⟩⟩ := h₃ X hX
          ⟨⟨{ leftDual := Z, exact := e' }⟩, ⟨{ rightDual := Y, exact := e }⟩⟩ }

end General

variable (k : Type u) [Field k] (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- **Comparison with cp-rigid tensor categories.** A category with enough compact projective
objects is rigid and compactly generated exactly when it is cp-rigid, its unit is compact and each
of its compact objects has both duals. -/
theorem isRigidCompactlyGenerated_iff_isCpRigid (hC : PrTensor.HasEnoughCompactProjectives k C) :
    Canon.IsRigidCompactlyGenerated k C ↔
      PrTensor.IsCpRigid k C ∧ IsFinitelyPresentable.{u} (𝟙_ C) ∧ ∀ X : C,
        IsFinitelyPresentable.{u} X → Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X) := by
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ := hC
  have hlfp := PrTensorLemmas.isLocallyFinitelyPresentable_of_colimitsClosure_eq_top k G hG hclosure
  constructor
  · intro h
    have hc := fun X (hX : PrTensor.IsCompactProjective k X) => h.hasDuals_of_compact X
      (PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k X hX)
    exact ⟨{
      locallyPresentable := ⟨⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, hlfp⟩⟩
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      preservesColimits_tensorLeft := h.preservesColimits_tensorLeft
      preservesColimits_tensorRight := h.preservesColimits_tensorRight
      hasEnoughCompactProjectives := ⟨hcolim, ι, G, hG, hclosure⟩
      hasRightDual_of_isCompactProjective := fun X hX => (hc X hX).2
      hasLeftDual_of_isCompactProjective := fun X hX => (hc X hX).1 },
      h.isFinitelyPresentable_unit, h.hasDuals_of_compact⟩
  · rintro ⟨h, h₁, h₂⟩
    exact {
      isLocallyFinitelyPresentable := hlfp
      preservesColimits_tensorLeft := h.preservesColimits_tensorLeft
      preservesColimits_tensorRight := h.preservesColimits_tensorRight
      isFinitelyPresentable_unit := h₁
      isFinitelyPresentable_tensor := fun X Y hX hY => by
        obtain ⟨⟨l⟩, -⟩ := h₂ X hX
        have := h.preservesColimits_tensorLeft l.leftDual
        have := Cardinal.fact_isRegular_aleph0.{u}
        have : (tensorLeft l.leftDual).IsCardinalAccessible Cardinal.aleph0.{u} := ⟨inferInstance⟩
        have := l.exact
        exact (tensorLeftAdjunction l.leftDual X).isCardinalPresentable_leftAdjoint_obj
          Cardinal.aleph0.{u} Y
      hasDuals_of_compact := h₂ }

end Published2.Links.PresentableTensor
