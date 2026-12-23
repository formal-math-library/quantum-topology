/-
Definitions and first lemmas: series as maps of their coefficients.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Series

/-!
# Series as maps of their coefficients: definitions and first lemmas

## Main definitions

* `KnotContact.seriesMap f`: the linear map `t ↦ ∑ t i • f i`.
-/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

universe u

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℕ → F} {C : ℝ}

/-- Series with absolutely summable coefficients and bounded terms converge. -/
theorem hasSum_smul_lp (t : lp (fun _ : ℕ => ℝ) 1) (hf : ∀ i, ‖f i‖ ≤ C) :
    HasSum (fun i => t i • f i) (∑' i, t i • f i) ∧ ‖∑' i, t i • f i‖ ≤ C * ‖t‖ := by
  have h1 := (summable_norm_lp t).hasSum.mul_right C
  have h2 (i : ℕ) : ‖t i • f i‖ ≤ ‖t i‖ * C := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
  rw [tsum_norm_lp, mul_comm] at h1
  exact ⟨(Summable.of_norm_bounded h1.summable h2).hasSum, tsum_of_norm_bounded h1 h2⟩

open Classical in
/-- The sum of the series `∑ t i • f i` as a linear map of the coefficients; zero if the terms `f i`
are not bounded. -/
def seriesMap (f : ℕ → F) : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] F :=
  if h : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C then
    LinearMap.mkContinuous
      { toFun := fun t => ∑' i, t i • f i
        map_add' := fun s t => by
          refine HasSum.unique (hasSum_smul_lp (s + t) h.choose_spec).1 ?_
          refine ((hasSum_smul_lp s h.choose_spec).1.add
            (hasSum_smul_lp t h.choose_spec).1).congr_fun fun i => ?_
          exact add_smul (s i : ℝ) (t i) (f i)
        map_smul' := fun c t => by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          exact tsum_const_smul'' c }
      h.choose fun t => (hasSum_smul_lp t h.choose_spec).2
  else 0

theorem seriesMap_apply (hf : ∀ i, ‖f i‖ ≤ C) (t : lp (fun _ : ℕ => ℝ) 1) :
    seriesMap f t = ∑' i, t i • f i := by
  rw [seriesMap, dif_pos ⟨C, hf⟩]
  rfl

end

end KnotContact

end
