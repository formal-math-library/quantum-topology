/-
A formula of Green for the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.SquareLength
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian

/-!
# The potential of a point of the projective plane

The Green function of the projective plane with the metric of Fubini and Study is an elementary
function of the distance.  So the value of a function at a point differs from its mean by an
explicit integral of its Laplacian, and this integral is bounded by the inequality of Hardy.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsCosineSq.integral_norm_sq_div_le`: the inequality of
  Hardy.
* `FurtherProofs.InstantonKnot.MetricFrame.IsCosineSq.abs_sub_average_le`: the formula of Green.
* `FurtherProofs.InstantonKnot.MetricFrame.IsCosineSq.abs_sub_average_le_of_le`: the bound for the
  value at a point.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot (laplacian)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of a function of a function. -/
theorem frameDeriv_comp_real {ι : Type*} {X : ι → (x : M) → TangentSpace I x} {i : ι} {r : M → ℝ}
    {G : ℝ → ℝ} {g : ℝ} {x : M} (hr : MDifferentiableAt I 𝓘(ℝ) r x) (hG : HasDerivAt G g (r x)) :
    frameDeriv X i (fun y => G (r y)) x = g * frameDeriv X i r x := by
  have h := (hG.hasFDerivAt.hasMFDerivAt.comp x hr.hasMFDerivAt).mfderiv
  exact (DFunLike.congr_fun h (X i x)).trans (mul_comm (frameDeriv X i r x) g)

variable [IsManifold I ∞ M]

/-- The gradient of a function of a function. -/
theorem gradient_comp_real {n : ℕ} {T : MetricFrame I M n} {r : M → ℝ}
    {G : ℝ → ℝ} {g : ℝ} {x : M} (hr : MDifferentiableAt I 𝓘(ℝ) r x) (hG : HasDerivAt G g (r x)) :
    (MetricBundle.trivial T ℝ).gradient (fun y => G (r y)) x =
      g • (MetricBundle.trivial T ℝ).gradient r x := by
  ext i
  simp [MetricBundle.deriv_trivial, frameDeriv_comp_real hr hG]

variable [FiniteDimensional ℝ E]

/-- The Laplacian of a function of a function. -/
theorem laplacian_comp_real {n : ℕ} {T : MetricFrame I M n} {r : M → ℝ} {x : M}
    (hr : ContMDiffAt I 𝓘(ℝ) ∞ r x) {G G' : ℝ → ℝ} {g : ℝ}
    (hG : ∀ᶠ y in 𝓝 x, HasDerivAt G (G' (r y)) (r y)) (hG' : HasDerivAt G' g (r x)) :
    laplacian (MetricBundle.trivial T ℝ) (fun y => G (r y)) x =
      g * ‖(MetricBundle.trivial T ℝ).gradient r x‖ ^ 2 +
        G' (r x) * laplacian (MetricBundle.trivial T ℝ) r x := by
  set F := MetricBundle.trivial T ℝ
  have hs : F.IsSmoothAt r x := hr
  have hd : MDifferentiableAt I 𝓘(ℝ) r x := hr.mdifferentiableAt (by simp)
  have h1 : F.gradient (fun y => G (r y)) =ᶠ[𝓝 x] fun y => G' (r y) • F.gradient r y := by
    filter_upwards [hG, hs.eventually_isDiffAt] with y hy hy'
      using gradient_comp_real (MetricBundle.isDiffAt_trivial.1 hy') hy
  have h2 := F.divergence_smul (φ := fun y => G' (r y))
    (hG'.differentiableAt.mdifferentiableAt.comp x hd) hs.gradient.isDiffAt
  have h3 : laplacian F (fun y => G (r y)) x =
      F.divergence (fun y => G' (r y) • F.gradient r y) x := by
    simp only [laplacian, MetricBundle.divergence, MetricBundle.deriv_congr_of_eventuallyEq h1]
  rw [h3, h2, laplacian, add_comm, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, smul_eq_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [frameDeriv_comp_real hd hG']
  simp [F, MetricBundle.deriv_trivial]
  ring

namespace MetricFrame.IsCosineSq

variable {T : MetricFrame I M 4} {p : M} {r : M → ℝ}

/-- The squared cosine has values between zero and one. -/
theorem mem_Icc (h : T.IsCosineSq p r) (x : M) : r x ∈ Icc (0 : ℝ) 1 := by
  have h1 : r x ≤ 1 := by
    rcases eq_or_ne x p with rfl | hx
    exacts [h.apply_self.le, (h.lt_one x hx).le]
  refine ⟨le_of_not_gt fun h0 => ?_, h1⟩
  nlinarith [h.norm_sq_gradient x, sq_nonneg ‖(MetricBundle.trivial T ℝ).gradient r x‖]

theorem sub_add_pos (h : T.IsCosineSq p r) {s : ℝ} (hs : 0 < s) (x : M) : 0 < 1 - r x + s := by
  linarith [(h.mem_Icc x).2]

/-- The logarithm of the distance. -/
theorem log_sub_add (h : T.IsCosineSq p r) {s : ℝ} (hs : 0 < s) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => -Real.log (1 - r x + s)) ∧
      (∀ x, laplacian (MetricBundle.trivial T ℝ) (fun x => -Real.log (1 - r x + s)) x =
        4 * r x * (1 - r x) / (1 - r x + s) ^ 2 + (4 - 12 * r x) / (1 - r x + s)) ∧
      ∀ x, ‖(MetricBundle.trivial T ℝ).gradient (fun x => -Real.log (1 - r x + s)) x‖ ^ 2 ≤
        4 / (1 - r x + s) := by
  have hY := h.sub_add_pos hs
  have hd : ∀ y, HasDerivAt (fun t : ℝ => 1 - t + s) (-1) (r y) := fun y =>
    ((hasDerivAt_id (r y)).const_sub 1).add_const s
  have hG : ∀ y, HasDerivAt (fun t => -Real.log (1 - t + s)) (1 - r y + s)⁻¹ (r y) := fun y =>
    ((hd y).log (hY y).ne').neg.congr_deriv (by rw [neg_div, neg_neg, one_div])
  have hG' : ∀ y, HasDerivAt (fun t : ℝ => (1 - t + s)⁻¹) ((1 - r y + s) ^ 2)⁻¹ (r y) := fun y =>
    ((hd y).inv (hY y).ne').congr_deriv (by rw [neg_neg, one_div])
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t + s) (r x) := by fun_prop
    exact (h1.log (hY x).ne').neg.contMDiffAt.comp x (h.contMDiff x)
  · rw [laplacian_comp_real (h.contMDiff x) (.of_forall hG) (hG' x), h.norm_sq_gradient,
      h.laplacian_eq]
    ring
  · rw [gradient_comp_real (h.contMDiff.mdifferentiable (by simp) x) (hG x), norm_smul, mul_pow,
      h.norm_sq_gradient, Real.norm_eq_abs, sq_abs, inv_pow, ← div_eq_inv_mul,
      div_le_div_iff₀ (pow_pos (hY x) 2) (hY x)]
    have h1 : r x * (1 - r x) ≤ 1 - r x + s := by nlinarith [sq_nonneg (1 - r x), hY x]
    nlinarith [mul_le_mul_of_nonneg_right h1 (hY x).le]

/-- The Green function, made smooth. -/
theorem inv_sub_log (h : T.IsCosineSq p r) {s : ℝ} (hs : 0 < s) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => (1 - r x + s)⁻¹ - Real.log (1 - r x + s)) ∧
      ∀ x, laplacian (MetricBundle.trivial T ℝ)
        (fun x => (1 - r x + s)⁻¹ - Real.log (1 - r x + s)) x =
          8 - (8 * s * (1 + s) / (1 - r x + s) ^ 3 + 4 * s ^ 2 / (1 - r x + s) ^ 2 +
            4 * s / (1 - r x + s)) := by
  have hY := h.sub_add_pos hs
  have hd : ∀ y, HasDerivAt (fun t : ℝ => 1 - t + s) (-1) (r y) := fun y =>
    ((hasDerivAt_id (r y)).const_sub 1).add_const s
  have h1 : ∀ y, HasDerivAt (fun t : ℝ => (1 - t + s)⁻¹) ((1 - r y + s) ^ 2)⁻¹ (r y) := fun y =>
    ((hd y).inv (hY y).ne').congr_deriv (by rw [neg_neg, one_div])
  have hG : ∀ y, HasDerivAt (fun t : ℝ => (1 - t + s)⁻¹ - Real.log (1 - t + s))
      (((1 - r y + s) ^ 2)⁻¹ + (1 - r y + s)⁻¹) (r y) := fun y =>
    ((h1 y).sub ((hd y).log (hY y).ne')).congr_deriv (by rw [neg_div, one_div, sub_neg_eq_add])
  have hG' : ∀ y, HasDerivAt (fun t : ℝ => ((1 - t + s) ^ 2)⁻¹ + (1 - t + s)⁻¹)
      (2 / (1 - r y + s) ^ 3 + ((1 - r y + s) ^ 2)⁻¹) (r y) := fun y =>
    ((((hd y).pow 2).inv (pow_pos (hY y) 2).ne').add (h1 y)).congr_deriv (by
      have := (hY y).ne'
      field_simp
      norm_num
      ring)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t + s) (r x) := by fun_prop
    exact ((h2.inv (hY x).ne').sub (h2.log (hY x).ne')).contMDiffAt.comp x (h.contMDiff x)
  · rw [laplacian_comp_real (h.contMDiff x) (.of_forall hG) (hG' x), h.norm_sq_gradient,
      h.laplacian_eq]
    have := (hY x).ne'
    field_simp
    ring

end MetricFrame.IsCosineSq

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

/-- Green's first formula. -/
theorem integral_mul_laplacian {n : ℕ} {T : MetricFrame I M n} {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    ∫ x, u x * laplacian (MetricBundle.trivial T ℝ) v x ∂T.volume =
      -∫ x, ⟪(MetricBundle.trivial T ℝ).gradient u x, (MetricBundle.trivial T ℝ).gradient v x⟫
        ∂T.volume := by
  have h := (MetricBundle.trivial T ℝ).integral_inner_divergence
    (MetricBundle.isSmooth_trivial.2 hu)
    (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 hv))
    (.inl (.of_compactSpace _))
  simpa only [laplacian, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- Green's second formula. -/
theorem integral_mul_laplacian_comm {n : ℕ}
    {T : MetricFrame I M n} {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    ∫ x, u x * laplacian (MetricBundle.trivial T ℝ) v x ∂T.volume =
      ∫ x, v x * laplacian (MetricBundle.trivial T ℝ) u x ∂T.volume := by
  rw [integral_mul_laplacian hu hv, integral_mul_laplacian hv hu]
  simp only [real_inner_comm]

namespace MetricFrame.IsCosineSq

variable {T : MetricFrame I M 4} {p : M} {r : M → ℝ}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {G : MetricBundle T W} {w : M → W}

/-- **The inequality of Hardy**: the square of a section is integrable against the potential. -/
theorem integral_norm_sq_div_le (h : T.IsCosineSq p r) (hw : G.IsSmooth w) {s : ℝ} (hs : 0 < s) :
    ∫ x, ‖w x‖ ^ 2 / (1 - r x + s) ∂T.volume ≤
      ∫ x, (4 * ‖w x‖ ^ 2 + ‖G.gradient w x‖ ^ 2) ∂T.volume := by
  have hY := h.sub_add_pos hs
  obtain ⟨hψ, hΔ, hψ'⟩ := h.log_sub_add hs
  set F := MetricBundle.trivial T ℝ
  set ψ : M → ℝ := fun x => -Real.log (1 - r x + s)
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f T.volume := fun hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖w x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hw.contMDiff_inner hw
  have hg : Continuous fun x => ‖G.gradient w x‖ ^ 2 := by
    have h1 := MetricBundle.isSmooth_gradient hw
    simpa only [real_inner_self_eq_norm_sq] using (h1.contMDiff_inner h1).continuous
  have hr := h.contMDiff.continuous
  have hc : Continuous fun x => ‖w x‖ ^ 2 / (1 - r x + s) :=
    hu.continuous.div (by fun_prop) fun x => (hY x).ne'
  have hu' := MetricBundle.isSmooth_gradient (F := F) (MetricBundle.isSmooth_trivial.2 hu)
  have hψs := MetricBundle.isSmooth_gradient (F := F) (MetricBundle.isSmooth_trivial.2 hψ)
  have hΔc : Continuous fun x => ‖w x‖ ^ 2 * laplacian F ψ x := by
    simp only [hΔ]
    refine hu.continuous.mul (.add (.div (by fun_prop) (by fun_prop) fun x => ?_)
      (.div (by fun_prop) (by fun_prop) fun x => (hY x).ne'))
    exact (pow_pos (hY x) 2).ne'
  have h1 := integral_mul_laplacian (T := T) hu hψ
  have h2 : ∀ x, ‖w x‖ ^ 2 * laplacian F ψ x + ⟪F.gradient (fun x => ‖w x‖ ^ 2) x, F.gradient ψ x⟫ ≤
      2 * (4 * ‖w x‖ ^ 2 + ‖G.gradient w x‖ ^ 2) - 2 * (‖w x‖ ^ 2 / (1 - r x + s)) := fun x => by
    have h4 := (real_inner_le_norm (F.gradient (fun x => ‖w x‖ ^ 2) x) (F.gradient ψ x)).trans
      (mul_le_mul_of_nonneg_right (norm_gradient_norm_sq_le (T := T) (hw.isDiffAt x))
        (norm_nonneg _))
    have h5 : laplacian F ψ x ≤ 8 - 4 / (1 - r x + s) := by
      have hx := h.mem_Icc x
      have h6 : 4 * r x * (1 - r x) / (1 - r x + s) ^ 2 ≤ 4 * r x / (1 - r x + s) := by
        rw [div_le_div_iff₀ (pow_pos (hY x) 2) (hY x), sq, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hY x).le
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hx.1])
      have h7 : (4 * r x + (4 - 12 * r x) + 4) / (1 - r x + s) ≤ 8 := by
        rw [div_le_iff₀ (hY x)]
        linarith
      rw [add_div, add_div] at h7
      linarith [hΔ x]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖w x‖)
    have h7 := mul_le_mul_of_nonneg_left (hψ' x) (sq_nonneg ‖w x‖)
    have h8 : ‖w x‖ ^ 2 * (4 / (1 - r x + s)) = 4 * (‖w x‖ ^ 2 / (1 - r x + s)) := by ring
    nlinarith [sq_nonneg (‖w x‖ * ‖F.gradient ψ x‖ - 2 * ‖G.gradient w x‖)]
  have hn : Integrable (fun x => 4 * ‖w x‖ ^ 2 + ‖G.gradient w x‖ ^ 2) T.volume :=
    ((hint hu.continuous).const_mul 4).add (hint hg)
  have h3 : ∫ x, (‖w x‖ ^ 2 * laplacian F ψ x +
      ⟪F.gradient (fun x => ‖w x‖ ^ 2) x, F.gradient ψ x⟫) ∂T.volume ≤
        ∫ x, (2 * (4 * ‖w x‖ ^ 2 + ‖G.gradient w x‖ ^ 2) - 2 * (‖w x‖ ^ 2 / (1 - r x + s)))
          ∂T.volume :=
    integral_mono ((hint hΔc).add (hint (hu'.contMDiff_inner hψs).continuous))
      ((hn.const_mul 2).sub ((hint hc).const_mul 2)) h2
  rw [integral_add (hint hΔc) (hint (hu'.contMDiff_inner hψs).continuous), h1, neg_add_cancel,
    integral_sub (hn.const_mul 2) ((hint hc).const_mul 2), integral_const_mul,
    integral_const_mul] at h3
  linarith

/-- **The formula of Green** for the value of a function at a point. -/
theorem abs_sub_average_le (h : T.IsCosineSq p r) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {K : ℝ}
    (hK : ∀ s > 0, ∫ x, |laplacian (MetricBundle.trivial T ℝ) u x| / (1 - r x + s) ∂T.volume ≤ K) :
    |u p - ⨍ x, u x ∂T.volume| ≤ K / (4 * T.volume.real univ) := by
  have : IsFiniteMeasure T.volume := by infer_instance
  have hvol : 0 < T.volume.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ ⟨p, ⟨⟩⟩).ne' (measure_ne_top _ _)
  set F := MetricBundle.trivial T ℝ
  set V := T.volume.real univ
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f T.volume := fun hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr := h.contMDiff.continuous
  let P : ℝ → M → ℝ := fun s x => 8 * s * (1 + s) / (1 - r x + s) ^ 3 +
    4 * s ^ 2 / (1 - r x + s) ^ 2 + 4 * s / (1 - r x + s)
  have hPc : ∀ s > 0, Continuous (P s) := fun s hs => by
    have hY := h.sub_add_pos hs
    refine ((Continuous.div (by fun_prop) (by fun_prop) fun x => (pow_pos (hY x) 3).ne').add
      (.div (by fun_prop) (by fun_prop) fun x => (pow_pos (hY x) 2).ne')).add
      (.div (by fun_prop) (by fun_prop) fun x => (hY x).ne')
  have hP0 : ∀ s > 0, ∀ x, 0 ≤ P s x := fun s hs x => by
    have := h.sub_add_pos hs x
    positivity
  have huP : ∀ s > 0, Integrable (fun x => u x * P s x) T.volume := fun s hs =>
    hint (hu.continuous.mul (hPc s hs))
  have hPV : ∀ s > 0, ∫ x, P s x ∂T.volume = 8 * V := fun s hs => by
    obtain ⟨hφ, hφ'⟩ := h.inv_sub_log hs
    have h1 := (MetricBundle.integral_divergence_trivial (MetricBundle.isSmooth_gradient
      (MetricBundle.isSmooth_trivial (T := T).2 hφ)) (.of_compactSpace _)).2
    have h2 : ∫ x, (8 - P s x) ∂T.volume = 0 := (integral_congr_ae (.of_forall hφ')).symm.trans h1
    rw [integral_sub (integrable_const 8) (hint (hPc s hs)), integral_const, smul_eq_mul] at h2
    linarith
  have hΔu : Continuous (laplacian F u) := continuous_iff_continuousAt.2 fun x =>
    (MetricBundle.isSmoothAt_trivial.1 (MonopoleKnot.isSmoothAt_laplacian
      (MetricBundle.isSmoothAt_trivial.2 (hu x)))).continuousAt
  have h1 : ∀ s > 0, s ≤ 1 → |8 * ∫ x, u x ∂T.volume - ∫ x, u x * P s x ∂T.volume| ≤ 2 * K :=
    fun s hs hs1 => by
    obtain ⟨hφ, hφ'⟩ := h.inv_sub_log hs
    have hY := h.sub_add_pos hs
    have h2 := integral_mul_laplacian_comm (T := T) hu hφ
    have h3 : ∫ x, u x * laplacian F (fun x => (1 - r x + s)⁻¹ - Real.log (1 - r x + s)) x
        ∂T.volume = 8 * ∫ x, u x ∂T.volume - ∫ x, u x * P s x ∂T.volume := by
      rw [← integral_const_mul, ← integral_sub ((hint hu.continuous).const_mul 8)
        (huP s hs)]
      exact integral_congr_ae (.of_forall fun x => by
        simp only [hφ', F, P]
        ring)
    rw [← h3, h2]
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono (hint ?_) (hint ?_) fun x => ?_).trans <|
        (integral_const_mul 2 _).trans_le (mul_le_mul_of_nonneg_left (hK s hs) zero_le_two)
    · exact (hφ.continuous.mul hΔu).abs
    · exact (hΔu.abs.div (by fun_prop) fun x => (hY x).ne').const_mul 2
    · have hx := h.mem_Icc x
      have h4 := Real.log_le_sub_one_of_pos (hY x)
      have h5 := Real.log_le_sub_one_of_pos (inv_pos.2 (hY x))
      rw [Real.log_inv] at h5
      have h6 : 1 / 2 ≤ (1 - r x + s)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (hY x) (by linarith [hx.1])
      have h7 : |(1 - r x + s)⁻¹ - Real.log (1 - r x + s)| ≤ 2 * (1 - r x + s)⁻¹ :=
        abs_le.2 ⟨by linarith [hx.1], by linarith⟩
      change |((1 - r x + s)⁻¹ - Real.log (1 - r x + s)) * laplacian F u x| ≤
        2 * (|laplacian F u x| / (1 - r x + s))
      rw [abs_mul, div_eq_inv_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h7 (abs_nonneg _)
  have h2 : ∀ ε > 0, ∃ s > 0, s ≤ 1 ∧ |∫ x, u x * P s x ∂T.volume - 8 * V * u p| ≤ ε := by
    intro ε hε
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p ⟨⟩)
    have hδ : 0 < ε / (16 * V) := by positivity
    have hO : IsClosed {x | ε / (16 * V) ≤ |u x - u p|} :=
      isClosed_le continuous_const (hu.continuous.sub continuous_const).abs
    obtain ⟨d, hd, hdr⟩ := hO.isCompact.exists_forall_le' (f := fun x => 1 - r x) (a := 0)
      (by fun_prop) fun x hx => sub_pos.2 <| h.lt_one x <| by
        rintro rfl
        exact hδ.not_ge (by simpa using hx)
    set C := 16 / d ^ 3 + 4 / d ^ 2 + 4 / d
    have hC : 0 < C := by positivity
    obtain ⟨s, hs, hs1, hsε⟩ : ∃ s > 0, s ≤ 1 ∧ s * (4 * (B * C * V) + 1) ≤ ε := by
      have h3 : 0 < 4 * (B * C * V) + 1 := by positivity
      exact ⟨min 1 (ε / (4 * (B * C * V) + 1)), by positivity, min_le_left _ _,
        (le_div_iff₀ h3).1 (min_le_right _ _)⟩
    refine ⟨s, hs, hs1, ?_⟩
    have h3 : ∀ x, |(u x - u p) * P s x| ≤ ε / (16 * V) * P s x + 2 * B * (s * C) := fun x => by
      rw [abs_mul, abs_of_nonneg (hP0 s hs x)]
      by_cases hx : ε / (16 * V) ≤ |u x - u p|
      · have h4 : |u x - u p| ≤ 2 * B := by
          have := abs_sub (u x) (u p)
          linarith [hB x ⟨⟩, hB p ⟨⟩, Real.norm_eq_abs (u x), Real.norm_eq_abs (u p)]
        have h5 : P s x ≤ s * C := by
          have hY : d ≤ 1 - r x + s := (hdr x hx).trans (le_add_of_nonneg_right hs.le)
          have e : s * C = 16 * s / d ^ 3 + 4 * s / d ^ 2 + 4 * s / d := by ring
          rw [e]
          exact add_le_add_three
            (div_le_div₀ (by positivity) (by nlinarith) (by positivity)
              (pow_le_pow_left₀ hd.le hY 3))
            (div_le_div₀ (by positivity) (by nlinarith) (by positivity)
              (pow_le_pow_left₀ hd.le hY 2))
            (div_le_div₀ (by positivity) le_rfl hd hY)
        have := mul_le_mul h4 h5 (hP0 s hs x) (by positivity)
        nlinarith [mul_nonneg hδ.le (hP0 s hs x)]
      · have := mul_le_mul_of_nonneg_right (le_of_not_ge hx) (hP0 s hs x)
        nlinarith [mul_nonneg hB0 (mul_pos hs hC).le]
    have h4 : ∫ x, u x * P s x ∂T.volume - 8 * V * u p = ∫ x, (u x - u p) * P s x ∂T.volume := by
      simp only [sub_mul]
      rw [integral_sub (huP s hs) ((hint (hPc s hs)).const_mul _), integral_const_mul, hPV s hs]
      ring
    rw [h4]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hint ?_)
      (((hint (hPc s hs)).const_mul _).add (integrable_const _)) h3).trans ?_)
    · exact ((hu.continuous.sub continuous_const).mul (hPc s hs)).abs
    · have h5 : ∫ x, (ε / (16 * V) * P s x + 2 * B * (s * C)) ∂T.volume =
          ε / 2 + V * (2 * B * (s * C)) := by
        rw [integral_add ((hint (hPc s hs)).const_mul _) (integrable_const _), integral_const_mul,
          hPV s hs, integral_const, smul_eq_mul]
        congr 1
        field_simp
        norm_num
      refine h5.trans_le ?_
      nlinarith
  have h3 : |8 * V * u p - 8 * ∫ x, u x ∂T.volume| ≤ 2 * K := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨s, hs, hs1, hsε⟩ := h2 ε hε
    rw [abs_le] at hsε ⊢
    have := abs_le.1 (h1 s hs hs1)
    constructor <;> linarith [hsε.1, hsε.2, this.1, this.2]
  have h4 : 8 * V * u p - 8 * ∫ x, u x ∂T.volume = 8 * V * (u p - ⨍ x, u x ∂T.volume) := by
    rw [average_eq, smul_eq_mul]
    change _ = 8 * V * (u p - V⁻¹ * ∫ x, u x ∂T.volume)
    field_simp
  rw [h4, abs_mul, abs_of_pos (by positivity)] at h3
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The value of a function at a point** if its Laplacian is bounded by sections. -/
theorem abs_sub_average_le_of_le (h : T.IsCosineSq p r) {W' : Type*} [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] {G' : MetricBundle T W'} {g : M → W'}
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hw : G.IsSmooth w) (hg : G'.IsSmooth g)
    (hle : ∀ x, |laplacian (MetricBundle.trivial T ℝ) u x| ≤ ‖w x‖ ^ 2 + ‖g x‖) :
    |u p - ⨍ x, u x ∂T.volume| ≤ (∫ x, (4 * ‖w x‖ ^ 2 + ‖G.gradient w x‖ ^ 2) ∂T.volume +
      2 * √(T.volume.real univ) * √(∫ x, (4 * ‖g x‖ ^ 2 + ‖G'.gradient g x‖ ^ 2) ∂T.volume)) /
        (4 * T.volume.real univ) := by
  refine h.abs_sub_average_le hu fun s hs => ?_
  have hY := h.sub_add_pos hs
  have hr := h.contMDiff.continuous
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f T.volume := fun hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hΔu : Continuous (laplacian (MetricBundle.trivial T ℝ) u) :=
    continuous_iff_continuousAt.2 fun x =>
      (MetricBundle.isSmoothAt_trivial.1 (MonopoleKnot.isSmoothAt_laplacian
        (MetricBundle.isSmoothAt_trivial.2 (hu x)))).continuousAt
  have hw' : Continuous fun x => ‖w x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (hw.contMDiff_inner hw).continuous
  have hg' : Continuous fun x => ‖g x‖ := by
    have h1 : Continuous fun x => ‖g x‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using (hg.contMDiff_inner hg).continuous
    simpa using h1.sqrt
  have hYc : Continuous fun x => 1 - r x + s := by fun_prop
  have hYs : ∀ x, √(1 - r x + s) ≠ 0 := fun x => (Real.sqrt_pos.2 (hY x)).ne'
  have h1 : ∫ x, ‖g x‖ / √(1 - r x + s) * (√(1 - r x + s))⁻¹ ∂T.volume ≤
      √(∫ x, (‖g x‖ / √(1 - r x + s)) ^ 2 ∂T.volume) * √(∫ x, (√(1 - r x + s))⁻¹ ^ 2 ∂T.volume) :=
    PropertyP.integral_mul_le_sqrt_mul_sqrt (fun x => by positivity) (fun x => by positivity)
      ((hg'.div hYc.sqrt hYs).memLp_of_hasCompactSupport (.of_compactSpace _))
      ((hYc.sqrt.inv₀ hYs).memLp_of_hasCompactSupport (.of_compactSpace _))
  have h2 := h.integral_norm_sq_div_le hg hs
  have h3 := h.integral_norm_sq_div_le (G := MetricBundle.trivial T ℝ) (w := fun _ => (1 : ℝ))
    (MetricBundle.isSmooth_trivial.2 contMDiff_const) hs
  have h4 : ∀ x, (MetricBundle.trivial T ℝ).gradient (fun _ => (1 : ℝ)) x = 0 := fun x => by
    ext i
    simp [MetricBundle.deriv_trivial, frameDeriv]
    rfl
  have e1 : ∀ x, ‖g x‖ / √(1 - r x + s) * (√(1 - r x + s))⁻¹ = ‖g x‖ / (1 - r x + s) := fun x => by
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt (hY x).le, ← div_eq_mul_inv]
  have e2 : ∀ x, (‖g x‖ / √(1 - r x + s)) ^ 2 = ‖g x‖ ^ 2 / (1 - r x + s) := fun x => by
    rw [div_pow, Real.sq_sqrt (hY x).le]
  have e3 : ∀ x, (√(1 - r x + s))⁻¹ ^ 2 = ‖(1 : ℝ)‖ ^ 2 / (1 - r x + s) := fun x => by
    rw [inv_pow, Real.sq_sqrt (hY x).le, norm_one, one_pow, one_div]
  simp only [e1, e2, e3] at h1
  simp only [h4, norm_zero, norm_one, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, integral_const, smul_eq_mul] at h1 h3
  have hwc : Continuous fun x => ‖w x‖ ^ 2 / (1 - r x + s) := hw'.div hYc fun x => (hY x).ne'
  have hgc : Continuous fun x => ‖g x‖ / (1 - r x + s) := hg'.div hYc fun x => (hY x).ne'
  have h5 : ∫ x, |laplacian (MetricBundle.trivial T ℝ) u x| / (1 - r x + s) ∂T.volume ≤
      ∫ x, (‖w x‖ ^ 2 / (1 - r x + s) + ‖g x‖ / (1 - r x + s)) ∂T.volume :=
    integral_mono (hint (hΔu.abs.div hYc fun x => (hY x).ne')) ((hint hwc).add (hint hgc))
      fun x => (div_le_div_of_nonneg_right (hle x) (hY x).le).trans_eq (add_div _ _ _)
  rw [integral_add (hint hwc) (hint hgc)] at h5
  refine h5.trans (add_le_add (h.integral_norm_sq_div_le hw hs) (h1.trans ?_))
  rw [mul_comm]
  refine mul_le_mul (Real.sqrt_le_iff.2 ⟨by positivity, h3.trans_eq ?_⟩) (Real.sqrt_le_sqrt h2)
    (Real.sqrt_nonneg _) (by positivity)
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  ring

end MetricFrame.IsCosineSq

end FurtherProofs.InstantonKnot
