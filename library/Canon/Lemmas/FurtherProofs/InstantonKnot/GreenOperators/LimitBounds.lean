/-
The limits of operators over a line which are bounded below.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Translations

/-!
# Limits of operators which are bounded below

Let an operator over a line differ from `1 + b R` by a limit of operators of finite rank.  If it is
bounded below, so are the constant operators at the limits of `b`, since paths which are moved far
away see nothing else.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.norm_le_of_mem_greenHull`: estimates for the constant
  operators at the limits.
* `FurtherProofs.InstantonKnot.IsGreen.isBelow_of_mem_greenHull`: **the constant operators at the
  limits are bounded below.**
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (coeFn_fibreMul fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {R : SquarePaths H →L[ℝ] SquarePaths H} {b : ℝ →ᵇ H →L[ℝ] H} {σ : ℝ} {β₀ β₁ : H →L[ℝ] H}

/-- Bounded operators tend to zero if they do so on paths which vanish at late times. -/
private theorem tendsto_of_forall_near {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {B : ι → SquarePaths H →L[ℝ] F} {C : ℝ} (hC : ∀ i, ‖B i‖ ≤ C)
    (h : ∀ (M : ℝ) (f : SquarePaths H), (∀ᵐ t, M ≤ |t| → f t = 0) →
      Tendsto (fun i => B i f) l (𝓝 0)) (f : SquarePaths H) : Tendsto (fun i => B i f) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hm : Measurable fun t : ℝ => |t| := by fun_prop
  obtain ⟨M, hM⟩ := ((tendsto_tailLp hm f).eventually_lt_const
    (u := ε / (2 * (|C| + 1))) (by positivity)).exists
  have h1 : ∀ᵐ t, M ≤ |t| → (f - tailLp hm M f) t = 0 := by
    filter_upwards [Lp.coeFn_sub f (tailLp hm M f), coeFn_tailLp hm M f] with t h1 h2 ht
    rw [h1, Pi.sub_apply, h2, indicator_of_mem (by exact ht), sub_self]
  filter_upwards [Metric.tendsto_nhds.1 (h M _ h1) (ε / 2) (half_pos hε)] with i hi
  rw [dist_zero_right] at hi ⊢
  have h2 := (B i).le_of_opNorm_le ((hC i).trans (le_abs_self C)) (tailLp hm M f)
  have h3 := norm_add_le (B i (f - tailLp hm M f)) (B i (tailLp hm M f))
  rw [← map_add, sub_add_cancel] at h3
  have h4 := (lt_div_iff₀ (by positivity)).1 hM
  nlinarith [norm_nonneg (tailLp hm M f)]

private theorem coeFn_movePath (c : ℝ) (f : SquarePaths H) :
    movePath c f =ᵐ[volume] fun t => f (t + c) := by
  filter_upwards [coeFn_cutPath 1 c f] with t h1
  rw [movePath_apply, h1]
  exact one_smul ℝ _

/-- Terms which tend to zero are small on paths which are moved far away. -/
private theorem tendsto_fibreMul_movePath (hσ : σ * σ = 1)
    (hb : Tendsto (fun t => b (σ * t)) atTop (𝓝 0)) (f : SquarePaths H) :
    Tendsto (fun c => fibreMul volume 2 b (movePath (-(σ * c)) f)) atTop (𝓝 0) := by
  refine tendsto_of_forall_near (B := fun c => fibreMul volume 2 b ∘L
    (movePath (H := H) (-(σ * c))).toContinuousLinearEquiv.toContinuousLinearMap) (C := ‖b‖)
    (fun c => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun f => ?_)
    (fun M f hf => ?_) f
  · exact (norm_fibreMul_le b.norm_coe_le_norm _).trans_eq
      (congrArg (‖b‖ * ·) ((movePath _).norm_map f))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := (eventually_forall_norm_sub_le_of_atTop hσ hb
    (ε := ε / (2 * (‖f‖ + 1))) (by positivity)).exists
  filter_upwards [eventually_ge_atTop (r + M)] with c hc
  rw [dist_zero_right]
  refine lt_of_le_of_lt (b := ε / (2 * (‖f‖ + 1)) * ‖f‖) ?_ ?_
  · refine (Lp.norm_le_mul_norm_of_ae_le_mul ?_).trans_eq
      (congrArg (_ * ·) ((movePath (H := H) (-(σ * c))).norm_map f))
    filter_upwards [coeFn_fibreMul b (movePath (-(σ * c)) f), coeFn_movePath (-(σ * c)) f,
      (measurePreserving_add_right (volume : Measure ℝ) (-(σ * c))).quasiMeasurePreserving.ae hf]
      with t h1 h2 h3
    refine (congrArg norm h1).trans_le ?_
    rcases le_or_gt M |t + -(σ * c)| with h4 | h4
    · rw [h2, h3 h4, map_zero, norm_zero, mul_zero]
    · refine (b t).le_of_opNorm_le ?_ _
      have h5 := hr t ?_
      · rwa [sub_zero] at h5
      · have h6 : |σ * (t + -(σ * c))| < M := by
          rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
          · rwa [one_mul]
          · rwa [neg_one_mul (t + _), abs_neg]
        have h7 := (abs_lt.1 h6).1
        have h8 : σ * (t + -(σ * c)) = σ * t - c := by linear_combination -c * hσ
        linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg f]

variable [CompleteSpace H]

/-- Limits of operators of finite rank are small on paths which are moved far away. -/
private theorem tendsto_apply_movePath {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : SquarePaths H →L[ℝ] F} (hA : A ∈ approximable (SquarePaths H) F) {l : Filter ι} {c : ι → ℝ}
    (hc : Tendsto (fun i => |c i|) l atTop) (f : SquarePaths H) :
    Tendsto (fun i => A (movePath (c i) f)) l (𝓝 0) := by
  have h1 (φ : SquarePaths H →L[ℝ] ℝ) : Tendsto (fun i => φ (movePath (c i) f)) l (𝓝 0) := by
    refine tendsto_of_forall_near (B := fun i => φ ∘L
      (movePath (H := H) (c i)).toContinuousLinearEquiv.toContinuousLinearMap) (C := ‖φ‖)
      (fun i => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f => ?_)
      (fun M f hf => ?_) f
    · exact (φ.le_opNorm _).trans_eq (congrArg (‖φ‖ * ·) ((movePath _).norm_map f))
    have hm : Measurable fun t : ℝ => |t| := by fun_prop
    obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ (SquarePaths H)).surjective φ
    have h2 := ((tendsto_tailLp hm w).comp (tendsto_atTop_add_const_right l (-M) hc)).mul_const ‖f‖
    rw [zero_mul] at h2
    refine squeeze_zero_norm (fun i => ?_) h2
    refine (abs_inner_le_tailLp hm (|c i| + -M) w ?_).trans_eq
      (congrArg (_ * ·) ((movePath (H := H) (c i)).norm_map f))
    filter_upwards [coeFn_movePath (c i) f,
      (measurePreserving_add_right (volume : Measure ℝ) (c i)).quasiMeasurePreserving.ae hf]
      with t h3 h4 ht
    refine h3.trans (h4 ?_)
    have h5 := abs_sub_abs_le_abs_sub (c i) (-t)
    rw [abs_neg, sub_neg_eq_add, add_comm (c i)] at h5
    linarith
  have h2 := tendsto_of_mem_approximable_comp hA
    (A := fun i => ContinuousLinearMap.toSpanSingleton ℝ (movePath (c i) f)) (A₀ := 0) (l := l)
    (C := ‖f‖) (.of_forall fun i => ?_) fun φ => ?_
  · have h3 := ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).continuous.tendsto _).comp h2
    rw [ContinuousLinearMap.comp_zero, map_zero] at h3
    exact h3.congr fun i => congrArg A (one_smul ℝ _)
  · rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact ((movePath (H := H) (c i)).norm_map f).le
  · have h3 := (h1 φ).norm
    rw [norm_zero] at h3
    rw [ContinuousLinearMap.comp_zero]
    refine squeeze_zero_norm (fun i => le_of_eq ?_) h3
    rw [ContinuousLinearMap.comp_toSpanSingleton, ContinuousLinearMap.norm_toSpanSingleton]

/-- Paths which are moved far away only see the second limit. -/
private theorem tendsto_norm_movePath (hR : IsGreen R) (hσ : σ * σ = 1)
    {K : SquarePaths H →L[ℝ] SquarePaths H} (hK : K ∈ greenHull σ R β₀ β₁) (f : SquarePaths H) :
    Tendsto (fun s => ‖K (movePath (-(σ * s)) f)‖) atTop
      (𝓝 ‖greenOperator R (.const ℝ β₁) f‖) := by
  obtain ⟨_, ⟨b, -, hb, rfl⟩, hK⟩ := hK
  have h1 : Tendsto (fun t => (b - BoundedContinuousFunction.const ℝ β₁) (σ * t)) atTop (𝓝 0) :=
    (sub_self β₁) ▸ hb.sub_const β₁
  have h2 := tendsto_fibreMul_movePath hσ h1 (R f)
  have h3 := tendsto_apply_movePath hK (c := fun c => -(σ * c)) (l := atTop)
    ((tendsto_abs_atTop_atTop).congr fun c => by
      have h4 : |σ| = 1 := by rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
      rw [abs_neg, abs_mul, h4, one_mul]) f
  have h4 := (h2.add h3).norm
  rw [add_zero, norm_zero] at h4
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h4)
  have h5 : fibreMul volume 2 (.const ℝ β₁) (movePath (-(σ * s)) (R f)) =
      movePath (-(σ * s)) (fibreMul volume 2 (.const ℝ β₁) (R f)) := by
    have h6 := norm_fibreMul_cutPath_sub_le (b := .const ℝ β₁) (b' := .const ℝ β₁) (θ := 1)
      (c := -(σ * s)) le_rfl (fun _ => abs_one.le) (fun t _ => (norm_eq_zero.2 (sub_self β₁)).le)
      (R f)
    rw [zero_mul] at h6
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h6)
  have h6 : movePath (-(σ * s)) (greenOperator R (.const ℝ β₁) f) = movePath (-(σ * s)) f +
      movePath (-(σ * s)) (fibreMul volume 2 (.const ℝ β₁) (R f)) := map_add _ _ _
  have h7 : greenOperator R b (movePath (-(σ * s)) f) = movePath (-(σ * s)) f +
      fibreMul volume 2 b (R (movePath (-(σ * s)) f)) := rfl
  have h8 := map_sub (fibreMul (V := H) (U := H) (volume : Measure ℝ) 2) b (.const ℝ β₁)
  rw [← (movePath (H := H) (-(σ * s))).norm_map (greenOperator R (.const ℝ β₁) f)]
  refine (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm ?_)
  rw [h6, ← h5, sub_apply, h7, hR.apply_movePath, h8, sub_apply]
  abel

/-- **Bounds for the constant operators at the limits.** -/
theorem IsGreen.norm_le_of_mem_greenHull (hR : IsGreen R) (hσ : σ * σ = 1)
    {K : SquarePaths H →L[ℝ] SquarePaths H} (hK : K ∈ greenHull σ R β₀ β₁) {F : Type*} [Norm F]
    {B : SquarePaths H → F} (hB : ∀ c f, ‖B (movePath c f)‖ = ‖B f‖) {C : ℝ}
    (h : ∀ f, ‖B f‖ ≤ C * ‖K f‖) (f : SquarePaths H) :
    ‖B f‖ ≤ C * ‖greenOperator R (.const ℝ β₀) f‖ ∧
      ‖B f‖ ≤ C * ‖greenOperator R (.const ℝ β₁) f‖ := by
  have h1 {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} (hσ : σ * σ = 1) (hK : K ∈ greenHull σ R β₀ β₁) :
      ‖B f‖ ≤ C * ‖greenOperator R (.const ℝ β₁) f‖ :=
    ge_of_tendsto' ((tendsto_norm_movePath hR hσ hK f).const_mul C) fun s =>
      (hB _ f).symm.trans_le (h _)
  refine ⟨h1 (σ := -σ) (β₀ := β₁) (by rwa [neg_mul_neg]) ?_, h1 hσ hK⟩
  obtain ⟨_, ⟨b, h₀, h₁, rfl⟩, hK⟩ := hK
  refine ⟨_, ⟨b, ?_, ?_, rfl⟩, hK⟩
  · exact (h₁.comp tendsto_neg_atBot_atTop).congr fun t => congrArg b (by simp)
  · exact (h₀.comp tendsto_neg_atTop_atBot).congr fun t => congrArg b (by simp)

/-- **The constant operators at the limits are bounded below.** -/
theorem IsGreen.isBelow_of_mem_greenHull (hR : IsGreen R) (hσ : σ * σ = 1)
    {K : SquarePaths H →L[ℝ] SquarePaths H} (hK : K ∈ greenHull σ R β₀ β₁) (h : IsBelow K) :
    IsBelow (greenOperator R (.const ℝ β₀)) ∧ IsBelow (greenOperator R (.const ℝ β₁)) := by
  obtain ⟨c, hc, h⟩ := h
  have h1 := hR.norm_le_of_mem_greenHull hσ hK (B := id) (fun c f => (movePath c).norm_map f)
    fun f => (le_inv_mul_iff₀ hc).2 (h f)
  exact ⟨⟨c, hc, fun f => (le_inv_mul_iff₀ hc).1 (h1 f).1⟩,
    ⟨c, hc, fun f => (le_inv_mul_iff₀ hc).1 (h1 f).2⟩⟩

end FurtherProofs.InstantonKnot
