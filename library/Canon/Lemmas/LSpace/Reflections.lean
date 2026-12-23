import Canon.Lemmas.FoundationalLemmas.Hopkins.PowerEquiv
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A convergent sequence of reflections of a universe

For an orthonormal basis `e` of a universe, the reflections in the lines through
`e₀ + eₙ₊₁ / (n + 1)` converge in norm at every point, but their values at `e₀` span an
infinite-dimensional subspace. So they do not converge for the colimit topology of the universe.
-/

universe u

open CoordinateFree

namespace AdditionalLemmas

/-- A universe has a sequence of isometries that converges in norm at every point and whose values
at some point span an infinite-dimensional subspace. -/
theorem exists_continuous_reflections (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] : ∃ φ : OnePoint ℕ → U →ₗᵢ[ℝ] U, (∀ x, Continuous fun k => φ k x) ∧
      ∃ x, ¬ FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun k => φ k x)) := by
  obtain ⟨b, hb⟩ := FoundationalLemmas.Hopkins.exists_orthonormalBasis_nat (U := U)
  let v (k : OnePoint ℕ) : U := k.elim (b 0) fun n => b 0 + (1 / ((n : ℝ) + 1)) • b (n + 1)
  have hv : Continuous v := (OnePoint.continuous_iff_from_nat v).2 <| by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
    change _ = ‖b 0 + (1 / ((n : ℝ) + 1)) • b (n + 1) - b 0‖
    rw [add_sub_cancel_left, norm_smul, hb.1, mul_one, Real.norm_of_nonneg (by positivity)]
  have hv0 (k : OnePoint ℕ) : inner ℝ (v k) (b 0) = 1 := by
    have h0 : inner ℝ (b 0) (b 0) = 1 := by rw [real_inner_self_eq_norm_sq, hb.1, one_pow]
    induction k with
    | infty => exact h0
    | coe n =>
      change inner ℝ (b 0 + (1 / ((n : ℝ) + 1)) • b (n + 1)) (b 0) = 1
      rw [inner_add_left, inner_smul_left, hb.2 (Nat.succ_ne_zero n), mul_zero, add_zero, h0]
  have hn (k : OnePoint ℕ) : ‖v k‖ ^ 2 ≠ 0 := fun h => by
    have := hv0 k
    rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h), inner_zero_left] at this
    exact zero_ne_one this
  have hφx (k : OnePoint ℕ) (x : U) : (ℝ ∙ v k).reflection.toLinearIsometry x =
      2 • (inner ℝ (v k) x / ‖v k‖ ^ 2) • v k - x :=
    Submodule.reflection_singleton_apply (𝕜 := ℝ) (v k) x
  refine ⟨fun k => (ℝ ∙ v k).reflection.toLinearIsometry, fun x => ?_, b 0, fun hfin => ?_⟩
  · simp only [hφx]
    fun_prop (disch := exact hn _)
  let W : Submodule ℝ U := Submodule.span ℝ
    (Set.range fun k => (ℝ ∙ v k).reflection.toLinearIsometry (b 0)) ⊔ ℝ ∙ b 0
  have hW0 : b 0 ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hWv (k : OnePoint ℕ) : v k ∈ W := by
    have h : (ℝ ∙ v k).reflection.toLinearIsometry (b 0) + b 0 ∈ W :=
      W.add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)) hW0
    rw [hφx, sub_add_cancel, hv0, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
    exact (W.smul_mem_iff (mul_ne_zero (by norm_num) (one_div_ne_zero (hn k)))).1 h
  have hWb (n : ℕ) : b n ∈ W := by
    cases n with
    | zero => exact hW0
    | succ n =>
      have h : v n - b 0 ∈ W := W.sub_mem (hWv n) hW0
      change b 0 + (1 / ((n : ℝ) + 1)) • b (n + 1) - b 0 ∈ W at h
      rw [add_sub_cancel_left] at h
      exact (W.smul_mem_iff (by positivity)).1 h
  have hW : W = ⊤ := top_le_iff.1 (b.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hWb))
  have : FiniteDimensional ℝ (⊤ : Submodule ℝ U) := by
    rw [← hW]
    exact @Submodule.finiteDimensional_sup _ _ _ _ _ _ _ hfin _
  have : FiniteDimensional ℝ U := Module.Finite.of_surjective (⊤ : Submodule ℝ U).subtype
    fun x => ⟨⟨x, trivial⟩, rfl⟩
  exact (Module.rank_lt_aleph0 ℝ U).ne IsUniverse.rank_eq_aleph0

end AdditionalLemmas
