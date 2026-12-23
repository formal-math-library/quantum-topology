import Canon.Lemmas.Hyperbolic.FrameFlow.Equicontinuity
import Canon.Lemmas.Hyperbolic.FrameFlow.Mautner
import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Exponential decay of matrix coefficients along the frame flow

If a smooth representation has no fixed vector and its almost invariant vectors are nearly in the
range of compact operators, as on the orthogonal complement of the constants in `L²` of a compact
quotient, then matrix coefficients of the flow decay exponentially in a second-order Sobolev norm.
-/

noncomputable section

open MeasureTheory Matrix Complex Filter
open scoped RealInnerProductSpace Topology

namespace Hyperbolic.FrameFlow.SmoothRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : SmoothRep E)

lemma norm_flowAvg_eq_norm_heat (x : E) (t : ℝ) :
    ‖S.flowAvg x t‖ = ‖S.heat (Real.exp (2 * t)) x‖ := by
  rw [flowAvg, heat_rep_flow, one_mul, norm_rep]

/-- Almost invariant bounded vectors are uniformly contracted by late averages. -/
lemma exists_uniform_contraction (hinv : ∀ x : E, (∀ g, S.rep g x = x) → x = 0)
    (hcpt : ∀ U ∈ 𝓝 (1 : G), ∃ A : E →L[ℝ] E, IsCompactOperator A ∧
      ∀ (x : E) (δ : ℝ), (∀ g ∈ U, ‖S.rep g x - x‖ ≤ δ) → ‖A x - x‖ ≤ δ)
    {ε : ℝ} (hε : 0 < ε) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (x : E) (K : ℝ), ‖x‖ ≤ K →
      (∀ g ∈ U, ‖S.rep g x - x‖ ≤ ε / 4 * K) → ‖S.flowAvg x T‖ ≤ ε * K := by
  obtain ⟨A, hA, hAU⟩ := hcpt U hU
  have htb : TotallyBounded (A '' Metric.closedBall 0 1) :=
    (hA.isCompact_closure_image_closedBall (f := (A : E →ₗ[ℝ] E)) 1).totallyBounded.subset
      subset_closure
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.1 htb (ε / 4) (by linarith)
  have hT : ∀ᶠ T : ℝ in atTop, ∀ y ∈ s, ‖S.flowAvg y T‖ < ε / 4 := by
    refine (hs.eventually_all).2 fun y _ => ?_
    simp only [norm_flowAvg_eq_norm_heat]
    exact ((S.tendsto_norm_heat_atTop hinv y).comp (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop two_pos))).eventually_lt_const (by linarith)
  obtain ⟨T, hT, hT0⟩ := (hT.and (eventually_ge_atTop 0)).exists
  refine ⟨T, hT0, fun x K hK hx => ?_⟩
  rcases ((norm_nonneg x).trans hK).eq_or_lt with rfl | hK0
  · simpa using (S.norm_flowAvg_le x T).trans hK
  have hball : A (K⁻¹ • x) ∈ A '' Metric.closedBall 0 1 :=
    Set.mem_image_of_mem _ (by simpa [norm_smul, abs_of_pos hK0, inv_mul_le_iff₀ hK0] using hK)
  obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.1 (hcover hball)
  rw [Metric.mem_ball, dist_eq_norm, map_smul] at hyx
  have h1 : ‖A x - K • y‖ ≤ ε / 4 * K := by
    have e : A x - K • y = K • (K⁻¹ • A x - y) := by rw [smul_sub, smul_inv_smul₀ hK0.ne']
    rw [e, norm_smul, Real.norm_of_nonneg hK0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hyx.le hK0.le
  have h2 := hAU x _ hx
  have hsplit : x = (x - A x) + (A x - K • y) + K • y := by abel
  rw [hsplit, flowAvg_add, flowAvg_add, flowAvg_smul]
  refine norm_add₃_le.trans ?_
  have g1 := (S.norm_flowAvg_le (x - A x) T).trans ((norm_sub_rev x (A x)).trans_le h2)
  have g2 := (S.norm_flowAvg_le (A x - K • y) T).trans h1
  have g3 : ‖K • S.flowAvg y T‖ ≤ ε / 4 * K := by
    rw [norm_smul, Real.norm_of_nonneg hK0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hT y hy).le hK0.le
  nlinarith

/-- The averages of flowed smooth vectors decay exponentially. -/
lemma exists_norm_flowAvg_le_exp (hinv : ∀ x : E, (∀ g, S.rep g x = x) → x = 0)
    (hcpt : ∀ U ∈ 𝓝 (1 : G), ∃ A : E →L[ℝ] E, IsCompactOperator A ∧
      ∀ (x : E) (δ : ℝ), (∀ g ∈ U, ‖S.rep g x - x‖ ≤ δ) → ‖A x - x‖ ≤ δ) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ ∀ (v : S.dom) (t : ℝ), 0 ≤ t →
      ‖S.flowAvg (v : E) t‖ ≤ C * S.sobolev v * Real.exp (-(q * t)) := by
  obtain ⟨U, hU, ω, hω, heq⟩ := S.exists_equicontinuous_time
  have hV : U ∩ {g | ω g ≤ 1 / 8} ∈ 𝓝 (1 : G) :=
    inter_mem hU (hω.eventually_le_const (by norm_num))
  obtain ⟨T, hT0, hT⟩ := S.exists_uniform_contraction hinv hcpt (ε := 1 / 2) (by norm_num) hV
  set L := T + 5 with hL
  have hrec : ∀ (v : S.dom) (r : ℝ), 0 ≤ r → ‖S.flowAvg (v : E) (r + L)‖ ≤
      (‖S.flowAvg (v : E) r‖ + S.sobolev v * Real.exp (-(r / 8))) / 2 := by
    intro v r hr
    obtain ⟨t', ht', hg⟩ := heq v (r + 3) (by linarith)
    rw [add_sub_cancel_right] at hg
    set K := ‖S.flowAvg (v : E) r‖ + S.sobolev v * Real.exp (-((r + 3) / 8))
    have hKle : K ≤ ‖S.flowAvg (v : E) r‖ + S.sobolev v * Real.exp (-(r / 8)) := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
        (S.sobolev_nonneg v))
    have hxK : ‖S.flowAvg (v : E) t'‖ ≤ K :=
      (S.norm_flowAvg_antitone (v : E) (by linarith [ht'.1] : r ≤ t')).trans
        (le_add_of_nonneg_right (mul_nonneg (S.sobolev_nonneg v) (Real.exp_pos _).le))
    have h := hT _ K hxK fun g hgV => (hg g hgV.1).trans
      (mul_le_mul_of_nonneg_right (hgV.2.trans (by norm_num)) ((norm_nonneg _).trans hxK))
    refine le_trans ?_ ((h.trans (mul_le_mul_of_nonneg_left hKle (by norm_num))).trans_eq (by ring))
    have e : S.flowAvg (S.flowAvg (v : E) t') T =
        S.heat (1 + Real.exp (-(2 * T))) (S.rep (flow (T + t')) (v : E)) := by
      have e0 : S.rep (flow T) (S.flowAvg (v : E) t') =
          S.heat (Real.exp (-(2 * T))) (S.rep (flow (T + t')) (v : E)) := by
        rw [flow_add, rep_mul_apply, heat_rep_flow, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rfl
      simp only [flowAvg] at e0 ⊢
      rw [e0, S.heat_heat one_pos (Real.exp_pos _)]
    have e1 : S.flowAvg (v : E) (T + t' + 1) =
        S.rep (flow 1) (S.heat (1 * Real.exp (2 * 1)) (S.rep (flow (T + t')) (v : E))) := by
      rw [← heat_rep_flow, ← rep_mul_apply, ← flow_add, add_comm (1 : ℝ)]; rfl
    refine (S.norm_flowAvg_antitone (v : E)
      (show T + t' + 1 ≤ r + L by linarith [ht'.2])).trans ?_
    simp only [e1, norm_rep, e]
    refine S.norm_heat_mono (by positivity) ?_ _
    have : Real.exp (-(2 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [Real.add_one_le_exp (2 * 1 : ℝ)]
  have hLpos : 0 < L := by linarith
  set q := min (1 / 8) (Real.log (3 / 2) / L)
  have hq : 0 < q := lt_min (by norm_num) (div_pos (Real.log_pos (by norm_num)) hLpos)
  have hqL : Real.exp (q * L) ≤ 3 / 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num) , ← le_div_iff₀ hLpos]
    exact min_le_right _ _
  refine ⟨6, q, by norm_num, hq, fun v => ?_⟩
  have hN := S.sobolev_nonneg v
  suffices h : ∀ n : ℕ, ∀ t, 0 ≤ t → t < (n + 1) * L →
      ‖S.flowAvg (v : E) t‖ ≤ 6 * S.sobolev v * Real.exp (-(q * t)) by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / L)
    exact h n t ht (by rw [div_lt_iff₀ hLpos] at hn; nlinarith)
  intro n
  induction n with
  | zero =>
    intro t ht htL
    have h1 : 2 / 3 ≤ Real.exp (-(q * t)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hq.le)).trans (hqL.trans (by norm_num))
      simpa using htL.le
    exact ((S.norm_flowAvg_le _ t).trans (S.norm_le_sobolev v)).trans (by nlinarith)
  | succ n ih =>
    intro t ht htn
    rcases lt_or_ge t ((n + 1) * L) with h | h
    · exact ih t ht h
    · push_cast at htn
      have hr : 0 ≤ t - L := by nlinarith
      have h1 := hrec v (t - L) hr
      have h2 := ih (t - L) hr (by linarith)
      rw [sub_add_cancel] at h1
      have h3 : Real.exp (-((t - L) / 8)) ≤ Real.exp (-(q * (t - L))) :=
        Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_right (min_le_left (1 / 8 : ℝ) (Real.log (3 / 2) / L)) hr
          linarith)
      have h4 : Real.exp (-(q * (t - L))) = Real.exp (q * L) * Real.exp (-(q * t)) := by
        rw [← Real.exp_add]; ring_nf
      have h5 := mul_le_mul_of_nonneg_right hqL (Real.exp_pos (-(q * t))).le
      rw [h4] at h2 h3
      nlinarith [mul_le_mul_of_nonneg_left h3 hN, mul_le_mul_of_nonneg_left h5 hN,
        mul_nonneg hN (Real.exp_pos (-(q * t))).le]

/-- Exponential decay of matrix coefficients along the flow. -/
theorem exists_abs_inner_rep_flow_le_exp (hinv : ∀ x : E, (∀ g, S.rep g x = x) → x = 0)
    (hcpt : ∀ U ∈ 𝓝 (1 : G), ∃ A : E →L[ℝ] E, IsCompactOperator A ∧
      ∀ (x : E) (δ : ℝ), (∀ g ∈ U, ‖S.rep g x - x‖ ≤ δ) → ‖A x - x‖ ≤ δ) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ ∀ (v w : S.dom) (t : ℝ), 0 ≤ t →
      |⟪S.rep (flow t) (v : E), (w : E)⟫| ≤
        C * S.sobolev v * S.sobolev w * Real.exp (-(q * t)) := by
  obtain ⟨C, q, hC, hq, h⟩ := S.exists_norm_flowAvg_le_exp hinv hcpt
  refine ⟨C + 6, min (q / 2) (1 / 2), by positivity, lt_min (by linarith) (by norm_num),
    fun v w t ht => ?_⟩
  set δ := Real.exp (-t)
  have hδ : 0 < δ := Real.exp_pos _
  have hv := S.sobolev_nonneg v
  have hw := S.sobolev_nonneg w
  have hmain : ‖S.heat δ (S.rep (flow t) (v : E))‖ ≤
      C * S.sobolev v * Real.exp (-(min (q / 2) (1 / 2) * t)) := by
    have e : ‖S.heat δ (S.rep (flow t) (v : E))‖ = ‖S.flowAvg (v : E) (t / 2)‖ := by
      rw [heat_rep_flow, norm_rep, norm_flowAvg_eq_norm_heat, ← Real.exp_add]
      ring_nf
    rw [e]
    refine (h v (t / 2) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    nlinarith [min_le_left (q / 2) (1 / 2 : ℝ)]
  have hsmall : ‖(w : E) - S.heat δ (w : E)‖ ≤
      6 * S.sobolev w * Real.exp (-(min (q / 2) (1 / 2) * t)) := by
    rw [norm_sub_rev]
    have h0 : √δ ≤ Real.exp (-(min (q / 2) (1 / 2) * t)) := by
      rw [← Real.exp_half]
      exact Real.exp_le_exp.2 (by nlinarith [min_le_right (q / 2) (1 / 2 : ℝ)])
    refine (S.norm_heat_sub_self_le hδ w).trans ?_
    calc 3 * √δ * (‖(S.deriv fMat w : E)‖ + ‖(S.deriv (I • fMat) w : E)‖)
        ≤ 3 * Real.exp (-(min (q / 2) (1 / 2) * t)) * (S.sobolev w + S.sobolev w) :=
          mul_le_mul (by linarith)
            (add_le_add (S.norm_deriv_le_sobolev 4 w) (S.norm_deriv_le_sobolev 5 w))
            (by positivity) (by positivity)
      _ = _ := by ring
  have hsplit : ⟪S.rep (flow t) (v : E), (w : E)⟫ =
      ⟪S.heat δ (S.rep (flow t) (v : E)), (w : E)⟫ +
        ⟪S.rep (flow t) (v : E), (w : E) - S.heat δ (w : E)⟫ := by
    rw [inner_heat S hδ, inner_sub_right]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hmain (S.norm_le_sobolev w) (norm_nonneg _)
      (by positivity)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul ((S.norm_rep _ _).trans_le (S.norm_le_sobolev v))
      hsmall (norm_nonneg _) hv))).trans_eq ?_)
  ring

end Hyperbolic.FrameFlow.SmoothRep
