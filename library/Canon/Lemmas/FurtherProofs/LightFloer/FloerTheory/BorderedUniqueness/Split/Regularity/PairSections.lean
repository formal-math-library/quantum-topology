/-
Lemmas of `PairSections`, with lighter imports.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.PairCoefficients

/-!
# Chart families along glued triangles

The lemmas of `FloerTheory.BorderedUniqueness.Split.Regularity.PairSections`
that the proofs of the Floer groups use.

## Main results

* `FloerTheory.BorderedUniqueness.Lp_eq_zero_of_parts'`
* `FloerTheory.BorderedUniqueness.exists_graph_margin'`
* `FloerTheory.BorderedUniqueness.norm_le_of_parts'`
* `FloerTheory.BorderedUniqueness.norm_leftVec_le'`
* `FloerTheory.BorderedUniqueness.norm_rightVec_le'`
-/

open Set Metric Filter MeasureTheory SymmetricProductSpace HeegaardFloer FloerAnalysis

open FloerAnalysis.Punctured

open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Parts of small norm make a small vector. -/
theorem norm_le_of_parts' {d m : ℕ} {w : Fin (d + m) → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : ‖leftVec w‖ ≤ r) (h₂ : ‖rightVec w‖ ≤ r) : ‖w‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 (Fin.addCases (fun k => (norm_le_pi_norm (leftVec w) k).trans h₁)
    fun k => (norm_le_pi_norm (rightVec w) k).trans h₂)

/-- The first part is not longer. -/
theorem norm_leftVec_le' {d m : ℕ} (w : Fin (d + m) → ℂ) : ‖leftVec w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm w _

/-- The last part is not longer. -/
theorem norm_rightVec_le' {d m : ℕ} (w : Fin (d + m) → ℂ) : ‖rightVec w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm w _

/-- Near a map of the disc the graph over the strip stays in an open set around its graph. -/
theorem exists_graph_margin' {X : Type*} [MetricSpace X] (g : C(closedBall (0 : ℂ) 1, X))
    {O : Set (ℂ × X)} (hO : IsOpen O) (hg : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), g z) ∈ O) :
    ∃ δ > 0, ∀ q ∈ triangleStrip, ∀ z, dist z (stripForm g q) < δ → (trianglePoint q, z) ∈ O := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range (continuous_subtype_val.prodMk
    g.continuous)).exists_thickening_subset_open hO (range_subset_iff.2 hg)
  refine ⟨δ, hδ, fun q hq z hz => hsub (mem_thickening_iff.2 ⟨_,
    ⟨⟨trianglePoint q, (trianglePoint_mem hq).1⟩, rfl⟩, ?_⟩)⟩
  have hval : stripForm g q = g ⟨trianglePoint q, (trianglePoint_mem hq).1⟩ :=
    StripDisc.diskExtension_apply (trianglePoint_mem hq).1
  rw [hval] at hz
  rw [Prod.dist_eq, dist_self, max_lt_iff]
  exact ⟨hδ, hz⟩

section Parts

variable {d m : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An element of `L^p` is zero when its parts are. -/
theorem Lp_eq_zero_of_parts' (f : Lp (Fin (d + m) → ℂ) p (puncturedMeasure C))
    (h₁ : (leftCLM d m).compLpL p (puncturedMeasure C) f = 0)
    (h₂ : (rightCLM d m).compLpL p (puncturedMeasure C) f = 0) : f = 0 := by
  refine Lp.ext ?_
  filter_upwards [(leftCLM d m).coeFn_compLpL f, (rightCLM d m).coeFn_compLpL f,
    Lp.coeFn_zero (Fin (d + m) → ℂ) p (puncturedMeasure C),
    Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C),
    Lp.coeFn_zero (Fin m → ℂ) p (puncturedMeasure C)] with x e₁ e₂ z z₁ z₂
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [z]
  exact eq_of_parts (e₁.symm.trans z₁) (e₂.symm.trans z₂)

end Parts

end FloerTheory.BorderedUniqueness

end
