/-
Tangencies of two balls along a common part of their boundaries.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Tangency

/-!
# Tangencies on common parts of boundaries

Where the zero sets of two functions agree the differentials are proportional, so two balls have
the same tangencies on a common connected part of their boundaries, with signs differing by one
factor. A boundary which is vertical along a segment is horizontal nowhere on it; so the levels of
a straight ball are regular.

## Main results

* `HandleCalculus.Gamma4.exists_sign_of_agree`
* `HandleCalculus.Gamma4.isTangency_iff_of_smul`
* `HandleCalculus.Gamma4.not_isTangency_of_vertical`,
  `HandleCalculus.Gamma4.IsStraight.isRegularLevel`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {f g : ℂ × ℝ → ℝ}

/-- Where the zeros of `f` are zeros of `g` the differential of `g` is a multiple of that of
`f`. -/
theorem fderiv_mul_comm_of_zeros (hf : Continuous f) {x : ℂ × ℝ} (hfd : DifferentiableAt ℝ f x)
    (hgd : DifferentiableAt ℝ g x) (hx : f x = 0) (hz : ∀ᶠ p in 𝓝 x, f p = 0 → g p = 0)
    (v N : ℂ × ℝ) : fderiv ℝ g x v * fderiv ℝ f x N = fderiv ℝ g x N * fderiv ℝ f x v := by
  set S := fderiv ℝ f x
  set T := fderiv ℝ g x
  rcases eq_or_ne S 0 with hS | hS
  · simp [hS]
  suffices key : ∀ w, S w = 0 → T w = 0 by
    have h := key (S N • v - S v • N) (by simp; ring)
    simp only [map_sub, map_smul, smul_eq_mul] at h
    linarith
  intro w hw
  by_contra hne
  wlog hpos : 0 < T w generalizing w with H
  · exact H (-w) (by simp [hw]) (by simpa using hne)
      (by simpa using (lt_or_gt_of_ne hne).resolve_right hpos)
  obtain ⟨N, hN⟩ : ∃ N, 0 < S N := by
    by_contra! h
    exact hS (ContinuousLinearMap.ext fun u => le_antisymm (h u) (by simpa using h (-u)))
  set η := T w / (2 * (|T N| + 1))
  have hη : 0 < η := by positivity
  have hηN : η * |T N| ≤ T w / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg (T N)]
  set M := ‖w‖ + η * ‖N‖ + 1
  have hM : 0 < M := by positivity
  have hgx : g x = 0 := hz.self_of_nhds hx
  have ho := hgd.hasFDerivAt.isLittleO.def (show 0 < T w / (4 * M) by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ho.and hz)
  have hlo : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x + t • (w + (-η) • N)) < 0 :=
    eventually_neg_of_fderiv_neg hfd hx (by simp [hw, S]; nlinarith)
  have hhi : ∀ᶠ t in 𝓝[>] (0 : ℝ), -f (x + t • (w + η • N)) < 0 :=
    eventually_neg_of_fderiv_neg (F := fun q => -f q) hfd.neg (by simp [hx])
      (by rw [fderiv_fun_neg]; simp [hw, S]; nlinarith)
  obtain ⟨t, ⟨ht1, ht2⟩, ht, htδ⟩ :=
    ((hlo.and hhi).and (Ioo_mem_nhdsGT (show 0 < δ / M by positivity))).exists
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc (f := fun θ : ℝ => f (x + t • (w + θ • N)))
    (neg_le_self hη.le) (hf.comp (by fun_prop)).continuousOn ⟨ht1.le, (neg_neg_iff_pos.1 ht2).le⟩
  have habs : |θ| ≤ η := abs_le.2 hθ
  have hnorm : ‖t • (w + θ • N)‖ < t * M := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    refine mul_lt_mul_of_pos_left ?_ ht
    refine ((norm_add_le _ _).trans ?_).trans_lt (lt_add_one _)
    gcongr
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  obtain ⟨hlin, hzero⟩ := hball (x + t • (w + θ • N)) (mem_ball_iff_norm.2 (by
    rw [add_sub_cancel_left]
    exact hnorm.trans_le ((lt_div_iff₀ hM).1 htδ).le))
  rw [hzero hθ0, hgx, sub_zero, zero_sub, norm_neg, add_sub_cancel_left, map_smul, map_add,
    map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ht] at hlin
  have h1 : T w / 2 ≤ T w + θ * T N := by
    nlinarith [neg_abs_le (θ * T N), abs_mul θ (T N),
      mul_le_mul_of_nonneg_right habs (abs_nonneg (T N))]
  have h2 : T w / (4 * M) * ‖t • (w + θ • N)‖ ≤ t * (T w / 4) := by
    calc T w / (4 * M) * ‖t • (w + θ • N)‖ ≤ T w / (4 * M) * (t * M) := by gcongr
      _ = t * (T w / 4) := by field_simp
  nlinarith [le_abs_self (T w + θ * T N)]

/-- **One sign along a common part.** Two functions with nonzero differentials whose zeros agree
near the points of a dense part of a connected set have proportional differentials on it, with a
factor of one sign. -/
theorem exists_sign_of_agree (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {P P₀ : Set (ℂ × ℝ)}
    (hP : IsPreconnected P) (hcl : P ⊆ closure P₀) (hf' : ∀ y ∈ P, fderiv ℝ f y ≠ 0)
    (hg' : ∀ y ∈ P, fderiv ℝ g y ≠ 0) (hfz : ∀ y ∈ P₀, f y = 0)
    (hagree : ∀ y ∈ P₀, ∀ᶠ p in 𝓝 y, f p = 0 → g p = 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ y ∈ P, ∃ l : ℝ, 0 < ε * l ∧ fderiv ℝ g y = l • fderiv ℝ f y := by
  have hcf : ∀ v, Continuous fun y => fderiv ℝ f y v := fun v =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcg : ∀ v, Continuous fun y => fderiv ℝ g y v := fun v =>
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  set C := {y | ∀ v N, fderiv ℝ g y v * fderiv ℝ f y N = fderiv ℝ g y N * fderiv ℝ f y v}
  have hC : IsClosed C := by
    simp only [C, ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun N =>
      isClosed_eq ((hcg v).mul (hcf N)) ((hcg N).mul (hcf v))
  have hPC : P ⊆ C := hcl.trans <| hC.closure_subset_iff.2 fun y hy v N =>
    fderiv_mul_comm_of_zeros hf.continuous (hf.differentiable (by simp) y)
      (hg.differentiable (by simp) y) (hfz y hy) (hagree y hy) v N
  have hsmul : ∀ y ∈ P, ∃ l : ℝ, l ≠ 0 ∧ fderiv ℝ g y = l • fderiv ℝ f y := fun y hy => by
    obtain ⟨N, hN⟩ : ∃ N, fderiv ℝ f y N ≠ 0 := by
      by_contra! h
      exact hf' y hy (ContinuousLinearMap.ext h)
    have e : fderiv ℝ g y = (fderiv ℝ g y N / fderiv ℝ f y N) • fderiv ℝ f y :=
      ContinuousLinearMap.ext fun v => by
        rw [smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hN]
        exact hPC hy v N
    refine ⟨fderiv ℝ g y N / fderiv ℝ f y N, fun h0 => hg' y hy ?_, e⟩
    rw [e, h0, zero_smul]
  set U : ℝ → Set (ℂ × ℝ) := fun σ => {y | ∃ v, 0 < fderiv ℝ f y v ∧ 0 < σ * fderiv ℝ g y v}
  have hUo : ∀ σ, IsOpen (U σ) := fun σ => by
    simp only [U, ofPred_exists]
    exact isOpen_iUnion fun v => (isOpen_lt continuous_const (hcf v)).inter
      (isOpen_lt continuous_const (continuous_const.mul (hcg v)))
  have hU : ∀ σ y (l : ℝ), y ∈ U σ → fderiv ℝ g y = l • fderiv ℝ f y → 0 < σ * l := by
    rintro σ y l ⟨v, hv, hσ⟩ e
    rw [e, smul_apply, smul_eq_mul, ← mul_assoc] at hσ
    exact (mul_pos_iff_of_pos_right hv).1 hσ
  have hcov : P ⊆ U 1 ∪ U (-1) := fun y hy => by
    obtain ⟨l, hl, e⟩ := hsmul y hy
    obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ f y v := by
      by_contra! h
      exact hf' y hy (ContinuousLinearMap.ext fun u => le_antisymm (h u) (by simpa using h (-u)))
    rcases hl.lt_or_gt with h | h
    · exact Or.inr ⟨v, hv, by simp [e]; nlinarith⟩
    · exact Or.inl ⟨v, hv, by simp [e]; positivity⟩
  have hdis : P ∩ (U 1 ∩ U (-1)) = ∅ := eq_empty_iff_forall_notMem.2 fun y ⟨hy, h1, h2⟩ => by
    obtain ⟨l, -, e⟩ := hsmul y hy
    linarith [hU 1 y l h1 e, hU (-1) y l h2 e]
  rcases isPreconnected_iff_subset_of_disjoint.1 hP _ _ (hUo 1) (hUo (-1)) hcov hdis with h | h
  · refine ⟨1, one_ne_zero, fun y hy => ?_⟩
    obtain ⟨l, -, e⟩ := hsmul y hy
    exact ⟨l, hU 1 y l (h hy) e, e⟩
  · refine ⟨-1, by norm_num, fun y hy => ?_⟩
    obtain ⟨l, -, e⟩ := hsmul y hy
    exact ⟨l, hU (-1) y l (h hy) e, e⟩

/-- Proportional differentials give the same tangencies, with the sign of the factor. -/
theorem isTangency_iff_of_smul {φ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {y : ℂ × ℝ} {ε l τ : ℝ}
    (hφ : ballFun φ y = 0) (hψ : ballFun ψ y = 0) (hl : 0 < ε * l)
    (e : fderiv ℝ (ballFun ψ) y = l • fderiv ℝ (ballFun φ) y) :
    IsTangency (ψ '' unitBall) y τ ↔ IsTangency (φ '' unitBall) y (ε * τ) := by
  have hl0 : l ≠ 0 := right_ne_zero_of_mul hl.ne'
  simp only [isTangency_image_iff, hφ, hψ, true_and, e, smul_apply,
    smul_eq_mul, mul_eq_zero, hl0, false_or]
  refine and_congr_right fun _ => ?_
  set D := fderiv ℝ (ballFun φ) y (0, 1)
  constructor <;> intro h
  · have := mul_pos hl h
    rw [show ε * l * (τ * (l * D)) = l ^ 2 * (ε * τ * D) by ring] at this
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  · have := mul_pos hl h
    rw [show ε * l * (ε * τ * D) = ε ^ 2 * (τ * (l * D)) by ring] at this
    exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (left_ne_zero_of_mul hl.ne'))).1 this

/-- The boundary is not horizontal at the end of a vertical segment in it. -/
theorem not_isTangency_of_vertical {B : Set (ℂ × ℝ)} {x : ℂ × ℝ} {r d : ℝ} (hr : 0 < r)
    (hd : d ≠ 0) (hseg : ∀ t ∈ Icc 0 r, (x.1, x.2 + t * d) ∈ frontier B) {τ : ℝ} :
    ¬ IsTangency B x τ := by
  rintro ⟨φ, rfl, -, -, hτ⟩
  have hD : HasDerivAt (fun t : ℝ => ballFun φ (x.1, x.2 + t * d))
      (fderiv ℝ (ballFun φ) x (0, d)) 0 :=
    ((contDiff_ballFun φ).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) x.1).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x.2)) (by simp)
  have hz : HasDerivWithinAt (fun t : ℝ => ballFun φ (x.1, x.2 + t * d)) 0 (Icc 0 r) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr_of_mem (fun t ht => by
      have := hseg t ht
      rw [frontier_image_unitBall] at this
      exact this) (left_mem_Icc.2 hr.le)
  have h0 : fderiv ℝ (ballFun φ) x (0, d) = 0 :=
    (uniqueDiffOn_Icc hr 0 (left_mem_Icc.2 hr.le)).eq_deriv _ hD.hasDerivWithinAt hz
  rw [show ((0, d) : ℂ × ℝ) = d • ((0 : ℂ), (1 : ℝ)) by simp, map_smul, smul_eq_mul,
    mul_eq_zero, or_iff_right hd] at h0
  simp [h0] at hτ

/-- The levels of a straight ball are regular. -/
theorem IsStraight.isRegularLevel {A : Finset ℝ} {B : Set (ℂ × ℝ)} (h : IsStraight A B) {a : ℝ}
    (ha : a ∈ A) : IsRegularLevel B a := by
  obtain ⟨w, hw, hA⟩ := h
  rintro ⟨x, z⟩ τ hx (rfl : z = a)
  have hm : (x, z) ∈ frontier B := by
    obtain ⟨φ, rfl, h0, -⟩ := id hx
    rw [frontier_image_unitBall]
    exact h0
  exact not_isTangency_of_vertical hw one_ne_zero (fun t ht => (hA z ha x _ (by
    rw [mul_one, add_sub_cancel_left, abs_of_nonneg ht.1]; exact ht.2)).2 hm) hx

end HandleCalculus.Gamma4

end
