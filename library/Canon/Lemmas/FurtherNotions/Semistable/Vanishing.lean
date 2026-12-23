/-
Maps between bundles whose slopes exclude them.
-/
import Canon.Lemmas.FurtherNotions.Semistable.LargestDegree

/-!
# Maps from tensor products of bundles on a curve

Let the quotients of two bundles have slopes at least `α` and `μ₁`, and the subbundles of a third
one slopes at most `μ₂ < α + μ₁`. Then the tensor product of the first two has no map to the third.

## Main results

* `FurtherNotions.Semistable.bundleDegree_le_of_injective`
* `FurtherNotions.Semistable.eq_zero_of_slopes`
-/

open AlgebraicSet CurveField Module

universe u

namespace FurtherNotions.Semistable

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsCurveField k K] [IsAlgClosed k]
  [CharZero k] {A V₁ V₂ : Type u} [AddCommGroup A] [Module k A] [Module K A] [IsScalarTower k K A]
  [AddCommGroup V₁] [Module k V₁] [Module K V₁] [IsScalarTower k K V₁]
  [AddCommGroup V₂] [Module k V₂] [Module K V₂] [IsScalarTower k K V₂]
  [FiniteDimensional K A] [FiniteDimensional K V₁] [FiniteDimensional K V₂]
  {M : Place k K → Submodule k A} {L₁ : Place k K → Submodule k V₁}
  {L₂ : Place k K → Submodule k V₂}

/-- **The slope of a bundle of maps** from a bundle whose quotients have slope at least `μ₁` to one
whose subbundles have slope at most `μ₂`. -/
theorem bundleDegree_le_of_injective [Nontrivial A] (hM : IsLatticeFamily M)
    (hL₁ : IsLatticeFamily L₁) (hL₂ : IsLatticeFamily L₂) {β : A →ₗ[K] V₁ →ₗ[K] V₂}
    (hinj : Function.Injective β) (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L₁ x, β a v ∈ L₂ x) {μ₁ μ₂ : ℚ}
    (h₁ : ∀ W : Submodule K V₁,
      μ₁ * finrank K (V₁ ⧸ W) ≤ bundleDegree (CurveField.quotient L₁ W))
    (h₂ : ∀ W : Submodule K V₂, (bundleDegree (restrict L₂ W) : ℚ) ≤ μ₂ * finrank K W) :
    (bundleDegree M : ℚ) ≤ (μ₂ - μ₁) * finrank K A := by
  have hA : (0 : ℚ) < finrank K A := by exact_mod_cast finrank_pos
  by_contra! hlt
  obtain ⟨q, hq, hq'⟩ := exists_between ((lt_div_iff₀ hA).2 hlt)
  obtain ⟨K', A', _, _, _, _, _, _, _, _, _, _, _, ι, v, hι, hv, hdeg⟩ := hasLine hM hq'
  have := isCurveField_of_finiteDimensional k K K'
  have hι₁ := TensorProduct.isBaseChange K V₁ K'
  have hι₂ := TensorProduct.isBaseChange K V₂ K'
  obtain ⟨β', hinj', hβ'⟩ := exists_injective_baseChange hι hι₁ hι₂ hinj
  have hφ : β' v ≠ 0 := fun h => hv (hinj' (h.trans (map_zero _).symm))
  have : FiniteDimensional K' A' := Module.Finite.equiv hι.equiv
  have hL₁' := hL₁.pull hι₁
  obtain ⟨N, hN, hNdeg, hNv⟩ := (hM.pull hι).exists_line hv
  have h3 := bundleDegree_quotient_ker_add_le hL₁' (hL₂.pull hι₂) hN (β' v) fun y c hc w hw => by
    rw [← LinearMap.smul_apply, ← map_smul]
    exact pull_apply_mem hβ' hβ y (hNv y c hc) hw
  have h4 := bundleDegree_restrict_add_quotient hL₁' (β' v).ker
  have h5 := bundleDegree_restrict_pull_le hL₁ hι₁
    (c := bundleDegree L₁ - μ₁ * finrank K V₁) (μ := μ₁) (fun W ↦ by
      have h := bundleDegree_restrict_add_quotient hL₁ W
      have h' := W.finrank_quotient_add_finrank
      have h'' := h₁ W
      qify at h h'
      rw [← h, ← h']
      linarith) (β' v).ker
  have h6 := CurveField.bundleDegree_restrict_pull_le hL₂ hι₂ h₂ (β' v).range
  have h7 := (β' v).finrank_range_add_finrank_ker
  have h8 := bundleDegree_pull hL₁ hι₁
  have hr : (0 : ℚ) < finrank K' (β' v).range := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hφ
      (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h))
  have hd : (0 : ℚ) < finrank K K' := by exact_mod_cast finrank_pos
  rw [finrank_baseChange] at h7
  rw [← hNdeg] at hdeg
  have h9 := mul_pos (mul_pos hd hr) (sub_pos.2 hq)
  have h10 := mul_le_mul_of_nonneg_left hdeg hr.le
  qify at h3 h4 h7 h8
  rw [h8] at h4
  rw [← h7] at h5
  linarith

/-- **Slopes exclude maps**: a map from a tensor product whose quotients have larger slopes than the
subbundles of its target is zero. -/
theorem eq_zero_of_slopes (hM : IsLatticeFamily M) (hL₁ : IsLatticeFamily L₁)
    (hL₂ : IsLatticeFamily L₂) {β : A →ₗ[K] V₁ →ₗ[K] V₂}
    (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L₁ x, β a v ∈ L₂ x) {α μ₁ μ₂ : ℚ}
    (hA : ∀ W : Submodule K A, α * finrank K (A ⧸ W) ≤ bundleDegree (CurveField.quotient M W))
    (h₁ : ∀ W : Submodule K V₁,
      μ₁ * finrank K (V₁ ⧸ W) ≤ bundleDegree (CurveField.quotient L₁ W))
    (h₂ : ∀ W : Submodule K V₂, (bundleDegree (restrict L₂ W) : ℚ) ≤ μ₂ * finrank K W)
    (h : μ₂ < α + μ₁) : β = 0 := by
  by_contra hβ0
  have : Nontrivial (A ⧸ β.ker) :=
    Submodule.Quotient.nontrivial_iff.2 fun h ↦ hβ0 (LinearMap.ker_eq_top.1 h)
  have h3 := bundleDegree_le_of_injective (hM.quotient β.ker) hL₁ hL₂ (β := β.ker.liftQ β le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    (by
      rintro x _ ⟨a, ha, rfl⟩ v hv
      exact hβ x a ha v hv) h₁ h₂
  have h4 := hA β.ker
  have h5 : (0 : ℚ) < finrank K (A ⧸ β.ker) := Nat.cast_pos.2 finrank_pos
  nlinarith

end FurtherNotions.Semistable
