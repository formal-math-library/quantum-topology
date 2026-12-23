/-
Operators over a line which are bounded below along a path of terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TimeDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Translations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Lower bounds along a path of terms

Let the operators `1 + b R` over a line move along a path of terms `b`, and let finitely many
equations control their kernels.  If the first operator with these equations is invertible then so
are all.  The same is true for the static operators which are their limits.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.norm_le_of_tendsto`: lower bounds for static limits.
* `FurtherProofs.InstantonKnot.IsGreen.isInvertible_const_of_path`: **static limits** along a
  path.
* `FurtherProofs.InstantonKnot.isInvertible_borderedBy_of_path`: **operators with equations**
  along a path.
-/

open Filter MeasureTheory Set Topology
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Paths which are moved far away tend to zero weakly. -/
theorem tendsto_inner_movePath (w g : SquarePaths H) :
    Tendsto (fun c => ⟪w, movePath c g⟫) (cocompact ℝ) (𝓝 0) := by
  have hs : Measurable fun t : ℝ => |t| := by fun_prop
  have h1 : Tendsto (fun r => ‖tailLp hs r w‖ * (‖g‖ + ‖tailLp hs r g‖) + ‖w‖ * ‖tailLp hs r g‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_tailLp hs w).mul ((tendsto_tailLp hs g).const_add ‖g‖)).add
      ((tendsto_tailLp hs g).const_mul ‖w‖)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := (h1.eventually_lt_const hε).exists
  filter_upwards [(isCompact_closedBall (0 : ℝ) (2 * r)).compl_mem_cocompact] with c hc
  have hc' : 2 * r < |c| := by simpa using hc
  have h2 : ∀ᵐ t, |t| < r → movePath c (g - tailLp hs r g) t = 0 := by
    filter_upwards [coeFn_cutPath_one c (g - tailLp hs r g),
      (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae
        ((Lp.coeFn_sub g (tailLp hs r g)).and (coeFn_tailLp hs r g))] with t h3 h4 ht
    have h5 : r ≤ |t + c| := by
      have h6 := abs_sub_abs_le_abs_sub c (-t)
      rw [abs_neg, sub_neg_eq_add, add_comm c] at h6
      linarith
    rw [movePath_apply, h3, h4.1, Pi.sub_apply, h4.2,
      indicator_of_mem (show t + c ∈ {x | r ≤ |x|} from h5), sub_self]
  have h3 : movePath c g = movePath c (g - tailLp hs r g) + movePath c (tailLp hs r g) := by
    rw [← map_add, sub_add_cancel]
  rw [dist_zero_right, h3, inner_add_right]
  refine ((norm_add_le _ _).trans (add_le_add ((abs_inner_le_tailLp hs r w h2).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) ?_)).trans_lt hr
  · exact (LinearIsometryEquiv.norm_map _ _).trans_le (norm_sub_le _ _)
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

variable {R : SquarePaths H →L[ℝ] SquarePaths H}

/-- Operators `1 + b R` on translated paths. -/
theorem IsGreen.greenOperator_movePath (hR : IsGreen R) (b : ℝ →ᵇ H →L[ℝ] H) (c : ℝ)
    (f : SquarePaths H) : greenOperator R b (movePath (-c) f) =
      movePath (-c) (f + fibreMul volume 2 (b.compContinuous ⟨(· + c), by fun_prop⟩) (R f)) := by
  rw [map_add]
  refine congrArg (movePath (-c) f + ·) ?_
  refine (congrArg (fibreMul volume 2 b) (hR.apply_movePath (-c) f)).trans
    (cutPath_one_fibreMul (fun t => ?_) (R f)).symm
  exact congrArg b (neg_add_cancel_right t c).symm

/-- **Static limits are bounded below** if operators which converge to them are so, up to finitely
many further equations. -/
theorem IsGreen.norm_le_of_tendsto (hR : IsGreen R) {l : Filter ℝ} [l.NeBot]
    [l.IsCountablyGenerated] (hl : ∀ t, Tendsto (t + ·) l l) (hl' : l ≤ cocompact ℝ)
    {b : ℝ →ᵇ H →L[ℝ] H} {β : H →L[ℝ] H}
    (hb : Tendsto b l (𝓝 β)) {k : ℕ} {w : Fin k → SquarePaths H} {C : ℝ}
    (h : ∀ f, ‖R f‖ ≤ C * (‖greenOperator R b f‖ + ‖fun i => ⟪w i, R f⟫‖)) (f : SquarePaths H) :
    ‖R f‖ ≤ C * ‖greenOperator R (.const ℝ β) f‖ := by
  let T (c : ℝ) : ℝ →ᵇ H →L[ℝ] H := b.compContinuous ⟨(· + c), by fun_prop⟩
  have h0 (t : ℝ) : Tendsto (fun c => T c t) l (𝓝 (BoundedContinuousFunction.const ℝ β t)) :=
    hb.comp (hl t)
  have h1 := (tendsto_fibreMul (w := T) (C := ‖b‖) (.of_forall fun c t => b.norm_coe_le_norm _) h0
    (R f)).const_add f
  have h2 : Tendsto (fun c => fun i => ⟪w i, movePath (-c) (R f)⟫) l (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => (tendsto_inner_movePath (w i) (R f)).comp
      ((Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact.mono_left hl')
  have h3 := (h1.norm.add h2.norm).const_mul C
  rw [norm_zero, add_zero] at h3
  refine ge_of_tendsto' h3 fun c => ?_
  have h4 := h (movePath (-c) f)
  rwa [hR.greenOperator_movePath, hR.apply_movePath, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at h4

/-- Operators `1 + b R` are bounded below if their solutions have bounded values. -/
private theorem norm_le_of_norm_apply_le {b : ℝ →ᵇ H →L[ℝ] H} {f : SquarePaths H} {C r : ℝ}
    (h : ‖R f‖ ≤ C * r) (h' : ‖greenOperator R b f‖ ≤ r) : ‖f‖ ≤ (1 + ‖b‖ * |C|) * r := by
  have h1 : f = greenOperator R b f - fibreMul volume 2 b (R f) := eq_sub_of_add_eq rfl
  have h2 := norm_fibreMul_le (b := b) b.norm_coe_le_norm (R f)
  have h3 : C * r ≤ |C| * r :=
    mul_le_mul_of_nonneg_right (le_abs_self C) ((norm_nonneg _).trans h')
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add h' (h2.trans
    (mul_le_mul_of_nonneg_left (h.trans h3) (norm_nonneg b)))).trans_eq (by ring))

/-- Paths of terms have continuous limits. -/
theorem continuous_of_forall_tendsto {Z E : Type*} [TopologicalSpace Z] [NormedAddCommGroup E]
    {l : Filter ℝ} [l.NeBot] {b : Z → ℝ →ᵇ E} (hb : Continuous b) {p : Z → E}
    (hp : ∀ z, Tendsto (b z) l (𝓝 (p z))) : Continuous p :=
  continuous_iff_continuousAt.2 fun z => Metric.continuousAt_iff'.2 fun ε hε => by
    filter_upwards [Metric.continuousAt_iff'.1 hb.continuousAt (ε / 2) (half_pos hε)] with y hy
    exact (le_of_tendsto' ((hp y).dist (hp z)) fun t =>
      (BoundedContinuousFunction.dist_coe_le_dist t).trans hy.le).trans_lt (half_lt_self hε)

variable [CompleteSpace H] {b : unitInterval → ℝ →ᵇ H →L[ℝ] H} (hb : Continuous b) {k : ℕ}
  {w : Fin k → SquarePaths H}
  (h : ∀ s, ∃ C, ∀ f, ‖R f‖ ≤ C * (‖greenOperator R (b s) f‖ + ‖fun i => ⟪w i, R f⟫‖))
include hb h

/-- **Static limits along a path** of terms are invertible if the first one is so. -/
theorem IsGreen.isInvertible_const_of_path (hR : IsGreen R) {l : Filter ℝ} [l.NeBot]
    [l.IsCountablyGenerated] (hl : ∀ t, Tendsto (t + ·) l l) (hl' : l ≤ cocompact ℝ)
    {p : unitInterval → H →L[ℝ] H} (hp : ∀ s, Tendsto (b s) l (𝓝 (p s)))
    (h0 : (greenOperator R (.const ℝ (p 0))).IsInvertible) (s : unitInterval) :
    (greenOperator R (.const ℝ (p s))).IsInvertible := by
  refine isInvertible_of_isBelow (continuous_greenOperator_const continuous_const
    (continuous_of_forall_tendsto hb hp)) (fun s => ?_) h0 s
  obtain ⟨C, hC⟩ := h s
  refine ⟨(1 + ‖BoundedContinuousFunction.const ℝ (p s)‖ * |C|)⁻¹, by positivity, fun f => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact norm_le_of_norm_apply_le (hR.norm_le_of_tendsto hl hl' (hp s) hC f) le_rfl

set_option synthInstance.maxHeartbeats 40000 in
/-- **Operators with further equations** along a path of terms are invertible if the first one is
so. -/
theorem isInvertible_borderedBy_of_path {u : Fin 0 → SquarePaths H}
    (h0 : (borderedBy (greenOperator R (b 0)) u (fun i => innerSL ℝ (w i) ∘L R) 0).IsInvertible)
    (s : unitInterval) :
    (borderedBy (greenOperator R (b s)) u (fun i => innerSL ℝ (w i) ∘L R) 0).IsInvertible := by
  have h1 (s : unitInterval) :
      borderedBy (greenOperator R (b s)) u (fun i => innerSL ℝ (w i) ∘L R) 0 =
        borderedBy (.id ℝ _) u (fun i => innerSL ℝ (w i) ∘L R) 0 +
          .inl ℝ _ _ ∘L (fibreMul volume 2 (b s) ∘L R) ∘L .fst ℝ _ _ := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [borderedBy_apply, greenOperator]
  have h2 : Continuous fun s =>
      borderedBy (greenOperator R (b s)) u (fun i => innerSL ℝ (w i) ∘L R) 0 := by
    simp only [h1]
    exact continuous_const.add (continuous_const.clm_comp
      ((((fibreMul volume 2).continuous.comp hb).clm_comp continuous_const).clm_comp
        continuous_const))
  refine isInvertible_of_isBelow h2 (fun s => ?_) h0 s
  obtain ⟨C, hC⟩ := h s
  refine ⟨(1 + ‖b s‖ * |2 * (|C|)|)⁻¹, by positivity, fun f => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h3 : borderedBy (greenOperator R (b s)) u (fun i => innerSL ℝ (w i) ∘L R) 0 f =
      (greenOperator R (b s) f.1, fun i => ⟪w i, R f.1⟫) := by
    simp [borderedBy_apply]
  have h4 : ‖f‖ = ‖f.1‖ := by
    rw [Prod.norm_def, Subsingleton.elim f.2 0, norm_zero, max_eq_left (norm_nonneg _)]
  have h5 := norm_fst_le (greenOperator R (b s) f.1, fun i => ⟪w i, R f.1⟫)
  have h6 := norm_snd_le (greenOperator R (b s) f.1, fun i => ⟪w i, R f.1⟫)
  rw [h3, h4]
  refine norm_le_of_norm_apply_le ((hC f.1).trans ?_) h5
  rw [mul_assoc, mul_left_comm, two_mul]
  exact mul_le_mul (le_abs_self C) (add_le_add h5 h6) (by positivity) (abs_nonneg C)

end FurtherProofs.InstantonKnot
