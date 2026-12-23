/-
Nonlinear maps which are close to a map on the pieces of a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Exhausting

/-!
# Maps which are close to a map on the pieces

The inverse function theorem on long necks asks for nonlinear maps that are close to their
derivatives on small balls, uniformly in the length of the neck.  This holds if in the limit the
maps come from a strictly differentiable map on the pieces.

## Main result

* `FurtherProofs.InstantonKnot.IsExhausting.exists_forall_norm_sub_le`.
-/

open Filter Topology Metric

namespace FurtherProofs.InstantonKnot

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {P : ∀ i, Pieces (E i) (F i) E' F'} {T : ∀ i, E i →L[ℝ] F i} {S : E' →L[ℝ] F'}

/-- **Maps which are close to a map on the pieces** are close to their derivatives, uniformly. -/
theorem IsExhausting.exists_forall_norm_sub_le (hP : IsExhausting l P) (hT : IsSplitting l P T S)
    {g : E' → F'} (hg : HasStrictFDerivAt g S 0) {f : ∀ i, E i → F i} {R : ∀ i, E i →L[ℝ] E'}
    {m : ι → F' →L[ℝ] F'} {e : ι → E'} (he : Tendsto e l (𝓝 0)) {c : ℝ}
    (hc : ∀ᶠ i in l, ‖R i‖ ≤ c ∧ ‖m i‖ ≤ c)
    (hcut : ∀ ε > 0, ∀ᶠ i in l, ∀ u, ‖m i (S (R i u)) - S ((P i).cut u)‖ ≤ ε * ‖u‖)
    (hf : ∀ ε > 0, ∃ η > 0, ∀ᶠ i in l, ∀ u v, ‖u‖ ≤ η → ‖v‖ ≤ η →
      ‖(P i).cutF (f i u - f i v) - m i (g (R i u + e i) - g (R i v + e i))‖ ≤ ε * ‖u - v‖) :
    ∀ ε > 0, ∃ η > 0, ∀ᶠ i in l, ∀ u ∈ closedBall 0 η, ∀ v ∈ closedBall 0 η,
      ‖f i u - f i v - T i (u - v)‖ ≤ ε * ‖u - v‖ := by
  intro ε hε
  obtain ⟨b, hb1, hcb, hb⟩ := hP.exists_one_le c
  have hb0 : 0 < b := one_pos.trans_le hb1
  set δ : ℝ := ε / (4 * b)
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ, hρ, hgρ⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.isLittleO.def (c := δ / b ^ 2) (by positivity))
  obtain ⟨η, hη, h1⟩ := hf δ hδ
  refine ⟨min η (ρ / (4 * b)), lt_min hη (by positivity), ?_⟩
  filter_upwards [hb, hc, hT δ hδ, hcut δ hδ, h1, he.eventually (ball_mem_nhds 0 (half_pos hρ))]
    with i hi hci hTi hcuti h1i hei u hu v hv
  rw [mem_closedBall_zero_iff, le_min_iff] at hu hv
  rw [dist_zero_right] at hei
  have hR (w : E i) : ‖R i w‖ ≤ b * ‖w‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (hci.1.trans hcb) w
  have h2 {w : E i} (hw : ‖w‖ ≤ ρ / (4 * b)) : ‖R i w + e i‖ < ρ := by
    have h3 := (hR w).trans (mul_le_mul_of_nonneg_left hw hb0.le)
    have h4 : b * (ρ / (4 * b)) = ρ / 4 := by field_simp
    linarith [norm_add_le (R i w) (e i)]
  have h3 := hgρ (R i u + e i, R i v + e i) (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt (h2 hu.2) (h2 hv.2))
  rw [add_sub_add_right_eq_sub, ← map_sub] at h3
  have h4 : ‖m i (g (R i u + e i) - g (R i v + e i) - S (R i (u - v)))‖ ≤ δ * ‖u - v‖ := by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hci.2.trans hcb) _).trans
      ((mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left (hR (u - v))
        (by positivity))) hb0.le).trans_eq ?_)
    field_simp
  have h5 : (P i).cutF (f i u - f i v - T i (u - v)) =
      ((P i).cutF (f i u - f i v) - m i (g (R i u + e i) - g (R i v + e i))) +
        m i (g (R i u + e i) - g (R i v + e i) - S (R i (u - v))) +
        (m i (S (R i (u - v))) - S ((P i).cut (u - v))) +
        (S ((P i).cut (u - v)) - (P i).cutF (T i (u - v))) := by
    rw [map_sub, map_sub (m i) (_ - _)]
    abel
  have h6 : ‖(P i).cutF (f i u - f i v - T i (u - v))‖ ≤ 4 * (δ * ‖u - v‖) := by
    rw [h5]
    refine norm_add₄_le.trans ?_
    linarith [h1i u v hu.1 hv.1, hcuti (u - v), hTi.comm_cut (u - v)]
  rw [← (P i).glueF_cutF (f i u - f i v - T i (u - v))]
  refine (hi.norm_glueF _).trans ((mul_le_mul_of_nonneg_left h6 hb0.le).trans_eq ?_)
  simp only [δ]
  field_simp

end FurtherProofs.InstantonKnot
