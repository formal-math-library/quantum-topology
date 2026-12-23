/-
Nested Fredholm operators of one index.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Nested Fredholm operators

A differential operator acts on several spaces of sections.  If two of them are contained in each
other and the operator has the same index on both, it has the same solutions there.

## Main results

* `ScaledHalfPlane.exists_eq_of_nested`: solutions of nested operators of one index.
-/

open Function

namespace ScaledHalfPlane

/-- **Nested operators of one index.**  An operator `A` that is contained in an operator `A'` of the
same index, with dense right-hand sides, has the same solutions. -/
theorem exists_eq_of_nested {W W' L L' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup L'] [NormedSpace ℝ L'] {A : W →L[ℝ] L} {A' : W' →L[ℝ] L'}
    (hA : A.IsFredholm) (hA' : A'.IsFredholm) (hind : A.toLinearMap.index = A'.toLinearMap.index)
    {i : W →L[ℝ] W'} {j : L →L[ℝ] L'} (hi : Injective i) (hd : DenseRange j)
    (h : ∀ x, A' (i x) = j (A x)) {x' : W'} {y : L} (hx : A' x' = j y) :
    ∃ x, i x = x' ∧ A x = y := by
  have := hA.finite_ker
  have := hA.finite_coker
  have := hA'.finite_ker
  have := hA'.finite_coker
  -- the kernels and cokernels are mapped to each other
  let f : A.toLinearMap.ker →ₗ[ℝ] A'.toLinearMap.ker :=
    i.toLinearMap.restrict fun x hx => (h x).trans (by rw [show A x = 0 from hx, map_zero])
  have hf : Injective f := fun x x' e => Subtype.ext (hi (congrArg Subtype.val e))
  let g : L ⧸ A.toLinearMap.range →ₗ[ℝ] L' ⧸ A'.toLinearMap.range :=
    Submodule.mapQ _ _ j.toLinearMap (by rintro _ ⟨x, rfl⟩; exact ⟨i x, h x⟩)
  have hg : Surjective g := by
    have hs : A'.toLinearMap.range ⊔ j.toLinearMap.range = ⊤ :=
      SetLike.coe_injective ((Submodule.isClosed_mono_of_finiteDimensional_quotient
        hA'.isClosed_range le_sup_left).closure_eq.symm.trans
          (Dense.mono (by rintro _ ⟨y, rfl⟩; exact Submodule.mem_sup_right ⟨y, rfl⟩) hd).closure_eq)
    intro q
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hs ▸ Submodule.mem_top (x := z))
    exact ⟨Submodule.mkQ _ y, by simp [g]⟩
  have h₁ := LinearMap.finrank_le_finrank_of_injective hf
  have h₂ := LinearMap.finrank_le_finrank_of_surjective hg
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub] at hind
  -- so they are equal
  have hf' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by lia)).1 hf
  have hg' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by lia)).2 hg
  obtain ⟨x, rfl⟩ : y ∈ A.toLinearMap.range := by
    refine (Submodule.Quotient.mk_eq_zero _).1 (hg' ?_)
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x', hx⟩
  obtain ⟨k, hk⟩ := hf' ⟨x' - i x, by
    show A' (x' - i x) = 0
    rw [map_sub, hx, h]
    exact sub_self _⟩
  refine ⟨x + k, ?_, ?_⟩
  · rw [map_add]
    exact (congrArg (i x + ·) (congrArg Subtype.val hk)).trans (add_sub_cancel _ _)
  · rw [map_add, show A k = 0 from k.2]
    exact add_zero _

end ScaledHalfPlane
