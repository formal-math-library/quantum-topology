/-
Static terms on a wide strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WidePassages

/-!
# Static terms on a wide strip

A term on a wide strip has walls which move slowly. At each time it is a static term, whose walls
are at rest. So two static terms on a wide strip are joined through static terms.

## Main results

* `FurtherProofs.InstantonKnot.IsWideTerm.static`: the static term at a time.
* `FurtherProofs.InstantonKnot.IsWideTerm.exists_lineMap`: **static terms between two others.**
-/

open scoped BoundedContinuousFunction
open Set MeasureTheory FloerAnalysis
open AffineMap (lineMap lineMap_apply_zero lineMap_apply_one)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {d : ℕ} {K κ r L α β : ℝ}

/-- A function on the strip as it is at the time `t`. -/
private def frozen {E : Type*} [NormedAddCommGroup E] (S : ℝ × ℝ →ᵇ E) (t : ℝ) : ℝ × ℝ →ᵇ E :=
  S.compContinuous ⟨fun p => (p.1, t), by fun_prop⟩

private theorem pageStripTerm_frozen
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    pageStripTerm α β (frozen S t) = .const ℝ (pageStripTerm α β S t) := by
  ext1 u
  rfl

/-- **The static term** of a term on the wide strip at the time `t`. -/
theorem IsWideTerm.static {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (h : IsWideTerm K κ r L α β Q b) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : 0 < r) (t : ℝ) :
    ∃ Q', ‖Q'‖ ≤ ‖Q‖ ∧ pageStripTerm 0 1 Q' = .const ℝ (pageStripTerm 0 1 Q t) ∧
      IsWideTerm K κ r L α β Q' (.const ℝ (b t)) := by
  obtain ⟨B, m, m', c, c', S, hw, hS, rfl⟩ := h
  refine ⟨frozen Q t, Q.norm_compContinuous_le _, pageStripTerm_frozen Q t, B,
    fun j => frozen (m j) t, 0, fun j => frozen (c j) t, 0, frozen S t, fun j =>
      ⟨fun _ => (hw j).isThinWall t, fun {s} _ u => hasDerivAt_const u (m j (s, t)),
        fun {s} _ u => hasDerivAt_const u (c j (s, t)), fun _ _ => ?_⟩, ?_, ?_⟩
  · have h1 : 0 ≤ K / r := div_nonneg hK hr.le
    simpa using mul_nonneg hκ (add_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => h1) _))
  · exact ((S - Q).norm_compContinuous_le _).trans hS
  · ext1 u
    rfl

/-- **Static terms between two others** on the wide strip. -/
theorem IsWideTerm.exists_lineMap
    {Q Q' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {b b' : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    {a : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (h : IsWideTerm K κ r L α β Q (.const ℝ b)) (h' : IsWideTerm K κ r L α β Q' (.const ℝ b'))
    (hQ : pageStripTerm 0 1 Q = .const ℝ a) (hQ' : pageStripTerm 0 1 Q' = .const ℝ a) (hK : 0 < K)
    (hκ : 0 < κ) (hr : 0 < r) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ S, ‖S‖ ≤ max ‖Q‖ ‖Q'‖ ∧ pageStripTerm 0 1 S = .const ℝ a ∧
      IsWideTerm (2 * K) κ r L α β S (.const ℝ (lineMap b b' z)) := by
  rcases hz.1.eq_or_lt with rfl | h0
  · rw [lineMap_apply_zero]
    exact ⟨Q, le_max_left _ _, hQ, h.mono hr hκ.le (by linarith)⟩
  rcases hz.2.eq_or_lt with rfl | h1
  · rw [lineMap_apply_one]
    exact ⟨Q', le_max_right _ _, hQ', h'.mono hr hκ.le (by linarith)⟩
  obtain ⟨t, rfl⟩ : z ∈ range Real.sigmoid := Real.range_sigmoid ▸ ⟨h0, h1⟩
  obtain ⟨S, hS, h2, h3⟩ := (isWideTerm_passage h h' hK hr (abs_of_pos hκ).le).static
    (by positivity) hκ.le hr (t / κ)
  refine ⟨S, hS.trans (norm_stripPassage_le _ _ _), ?_, ?_⟩
  · rw [h2, pageStripTerm_stripPassage hQ hQ', passage_apply, AffineMap.lineMap_same_apply]
  · rwa [passage_apply, mul_div_cancel₀ _ hκ.ne'] at h3

end FurtherProofs.InstantonKnot
