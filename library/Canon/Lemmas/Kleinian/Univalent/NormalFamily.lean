/-
Normal families of holomorphic injections of the disc and the kernel of their images.
-/
import Canon.Lemmas.Kleinian.Univalent.Growth
import Canon.Lemmas.MeasurableRiemannMapping.Subsequence

/-!
# Limits of univalent maps

Holomorphic injections of the unit disc whose values and derivatives at the centre are bounded, the
latter away from zero as well, have a subsequence converging locally uniformly to an injection.
Every compact set in the image of such a limit lies in the images of almost all of the maps.

## Main results

* `Kleinian.Univalent.exists_subseq_tendstoLocallyUniformlyOn`: the normal family.
* `Kleinian.Univalent.eventually_subset_image`: compact sets in the limit image.
-/

open Complex Metric Set Filter Topology Function

namespace Kleinian.Univalent

/-- The radial compression of the plane to the unit disc is Lipschitz. -/
private theorem norm_compress_sub_le (z w : ℂ) :
    ‖(1 + ‖z‖)⁻¹ • z - (1 + ‖w‖)⁻¹ • w‖ ≤ 2 * ‖z - w‖ := by
  have hz : (0 : ℝ) < 1 + ‖z‖ := by positivity
  have hw : (0 : ℝ) < 1 + ‖w‖ := by positivity
  have e : (1 + ‖z‖)⁻¹ • z - (1 + ‖w‖)⁻¹ • w =
      (1 + ‖z‖)⁻¹ • (z - w) + ((1 + ‖z‖)⁻¹ * (1 + ‖w‖)⁻¹ * (‖w‖ - ‖z‖)) • w := by
    rw [smul_sub, sub_add, sub_right_inj, ← sub_smul]
    congr 1
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (inv_pos.2 hz), abs_of_pos (inv_pos.2 hw)]
  have h1 : (1 + ‖z‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg z])
  have h2 : (1 + ‖w‖)⁻¹ * ‖w‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hw]; linarith
  have h3 : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
    rw [norm_sub_rev]; exact abs_norm_sub_norm_le w z
  have h4 : (1 + ‖z‖)⁻¹ * (1 + ‖w‖)⁻¹ * |‖w‖ - ‖z‖| * ‖w‖ ≤ 1 * 1 * ‖z - w‖ := by
    calc _ = (1 + ‖z‖)⁻¹ * ((1 + ‖w‖)⁻¹ * ‖w‖) * |‖w‖ - ‖z‖| := by ring
      _ ≤ _ := by gcongr
  nlinarith [norm_nonneg (z - w)]

/-- **Normal family.** Holomorphic injections of the unit disc with bounded values at the centre
and derivatives there bounded and bounded away from zero have a subsequence converging locally
uniformly to an injection. -/
theorem exists_subseq_tendstoLocallyUniformlyOn {f : ℕ → ℂ → ℂ} {M a b : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1)) (hinj : ∀ n, InjOn (f n) (ball 0 1))
    (hM : ∀ n, ‖f n 0‖ ≤ M) (ha : 0 < a) (hlo : ∀ n, a ≤ ‖deriv (f n) 0‖)
    (hhi : ∀ n, ‖deriv (f n) 0‖ ≤ b) :
    ∃ (F : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ F (ball 0 1) ∧
      InjOn F (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) F atTop (ball 0 1) := by
  set σ : ℂ → ℂ := fun z => (1 + ‖z‖)⁻¹ • z with hσ
  have hσn : ∀ z, ‖σ z‖ = ‖z‖ / (1 + ‖z‖) := fun z => by
    rw [hσ, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hσR : ∀ {z : ℂ} {R : ℝ}, ‖z‖ ≤ R → σ z ∈ closedBall (0 : ℂ) (R / (1 + R)) := fun {z R} hz => by
    have hR : (0 : ℝ) ≤ R := (norm_nonneg z).trans hz
    rw [mem_closedBall_zero_iff, hσn, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlt : ∀ R : ℝ, max R 0 / (1 + max R 0) < 1 := fun R => by
    rw [div_lt_one (by positivity)]; linarith
  have hbd : ∀ R : ℝ, ∃ B : ℝ, ∀ n z, ‖z‖ ≤ R → ‖f n (σ z)‖ ≤ B := fun R => by
    obtain ⟨C, hC, h⟩ := exists_forall_le (hlt R)
    refine ⟨M + C * b, fun n z hz => ?_⟩
    have h3 := (h (f n) (hf n) (hinj n) _ (hσR (hz.trans (le_max_left R 0)))).2.2
    have h4 : C * ‖deriv (f n) 0‖ * ‖σ z‖ ≤ C * b * 1 := by
      have hb : 0 ≤ b := ha.le.trans ((hlo n).trans (hhi n))
      gcongr
      · exact hhi n
      · rw [hσn, div_le_one (by positivity)]; linarith
    linarith [norm_le_norm_add_norm_sub' (f n (σ z)) (f n 0), hM n]
  have heq : ∀ R : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ n z w, ‖z‖ ≤ R → ‖z - w‖ ≤ δ →
      ‖f n (σ z) - f n (σ w)‖ ≤ ε := fun R ε hε => by
    obtain ⟨C, hC, h⟩ := exists_forall_le (hlt (R + 1))
    have hb : 0 ≤ b := ha.le.trans ((hlo 0).trans (hhi 0))
    refine ⟨min 1 (ε / (2 * C * b + 1)), by positivity, fun n z w hz hzw => ?_⟩
    have hz' : ‖z‖ ≤ max (R + 1) 0 := le_max_of_le_left (by linarith)
    have hw' : ‖w‖ ≤ max (R + 1) 0 := le_max_of_le_left (by
      linarith [norm_le_norm_add_norm_sub' w z, norm_sub_rev w z, min_le_left 1 (ε / (2 * C * b + 1))])
    have hsub := closedBall_subset_ball (x := (0 : ℂ)) (hlt (R + 1))
    have hl := (convex_closedBall (0 : ℂ) _).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (hf n).differentiableAt (isOpen_ball.mem_nhds (hsub hy)))
      (fun y hy => ((h (f n) (hf n) (hinj n) y hy).1).trans
        (mul_le_mul_of_nonneg_left (hhi n) hC.le)) (hσR hw') (hσR hz')
    have hδ : ‖z - w‖ * (2 * C * b + 1) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]
      exact hzw.trans (min_le_right _ _)
    nlinarith [norm_compress_sub_le z w, mul_nonneg hC.le hb, norm_nonneg (z - w)]
  obtain ⟨G, φ, -, hφ, hG⟩ :=
    MeasurableRiemann.exists_subseq_tendstoUniformlyOn (G := fun n z => f n (σ z)) hbd heq
  set τ : ℂ → ℂ := fun y => (1 - ‖y‖)⁻¹ • y with hτ
  have hστ : ∀ y ∈ ball (0 : ℂ) 1, σ (τ y) = y := fun y hy => by
    have hy1 : 0 < 1 - ‖y‖ := sub_pos.2 (mem_ball_zero_iff.1 hy)
    simp only [hσ, hτ, norm_smul, norm_inv, Real.norm_of_nonneg hy1.le, smul_smul]
    conv_rhs => rw [← one_smul ℝ y]
    congr 1
    field_simp
    ring
  have hu : TendstoLocallyUniformlyOn (fun n => f (φ n)) (fun y => G (τ y)) atTop (ball 0 1) := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK1 hK => ?_
    obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hK.isClosed hK1
    have hmaps : K ⊆ τ ⁻¹' closedBall 0 (r / (1 - r)) := fun y hy => by
      have hy1 : ‖y‖ < r := mem_ball_zero_iff.1 (hKr hy)
      have hy2 : 0 < 1 - ‖y‖ := by linarith
      rw [mem_preimage, mem_closedBall_zero_iff, hτ, norm_smul, norm_inv,
        Real.norm_of_nonneg hy2.le, inv_mul_eq_div, div_le_div_iff₀ hy2 (by linarith)]
      nlinarith
    exact (((hG _).comp τ).mono hmaps).congr
      (.of_forall fun n y hy => congrArg (f (φ n)) (hστ y (hK1 hy)))
  have hFd := hu.differentiableOn (.of_forall fun n => hf (φ n)) isOpen_ball
  have hd : Tendsto (fun n => deriv (f (φ n)) 0) atTop (𝓝 (deriv (fun y => G (τ y)) 0)) :=
    (hu.deriv (.of_forall fun n => hf (φ n)) isOpen_ball).tendsto_at (mem_ball_self one_pos)
  refine ⟨_, φ, hφ, hFd, ?_, hu⟩
  refine Port.injOn_of_tendstoLocallyUniformlyOn isOpen_ball (convex_ball 0 1).isPreconnected
    (fun n => hf (φ n)) (fun n => hinj (φ n)) hu (mem_ball_self one_pos) fun h0 => ?_
  exact ha.not_ge (ge_of_tendsto (by simpa [h0] using hd.norm) (.of_forall fun n => hlo (φ n)))

/-- A compact set inside the image of a locally uniform injective limit of holomorphic injections
of the unit disc is inside almost all of their images. -/
theorem eventually_subset_image {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℂ → ℂ} {F : ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1)) (hinj : ∀ n, InjOn (f n) (ball 0 1))
    (hu : TendstoLocallyUniformlyOn f F l (ball 0 1)) (hF : InjOn F (ball 0 1)) {K : Set ℂ}
    (hK : IsCompact K) (hKF : K ⊆ F '' ball 0 1) : ∀ᶠ n in l, K ⊆ f n '' ball 0 1 := by
  have hFd := hu.differentiableOn (.of_forall hf) isOpen_ball
  have hP : IsCompact (invFunOn F (ball 0 1) '' K) := hK.image_of_continuousOn
    ((Uniformisation.differentiableOn_invFunOn isOpen_ball hFd hF).continuousOn.mono hKF)
  obtain ⟨r, hr, hPr⟩ := exists_lt_subset_ball hP.isClosed
    (by rintro _ ⟨v, hv, rfl⟩; exact invFunOn_mem (hKF hv))
  obtain ⟨C, hC, hCle⟩ := exists_forall_le hr
  have hne : 0 < ‖deriv F 0‖ := norm_pos_iff.2
    (StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hFd hF (mem_ball_self one_pos))
  set δ := (1 - r) * (‖deriv F 0‖ / 2 / C) / 320 with hδ
  have hδpos : 0 < δ := by
    have : 0 < 1 - r := sub_pos.2 hr
    positivity
  have h1 : ∀ᶠ n in l, ‖deriv F 0‖ / 2 < ‖deriv (f n) 0‖ :=
    ((hu.deriv (.of_forall hf) isOpen_ball).tendsto_at (mem_ball_self one_pos)).norm.eventually
      (eventually_gt_nhds (half_lt_self hne))
  have h2 := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hu _
      (closedBall_subset_ball hr) (isCompact_closedBall (0 : ℂ) r)) δ hδpos
  filter_upwards [h1, h2] with n hn1 hn2 v hv
  set z := invFunOn F (ball 0 1) v
  have hz : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall (hPr (mem_image_of_mem _ hv))
  have hFz : F z = v := invFunOn_eq (hKF hv)
  have hz1 : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 hz
  have hsub : ball z (1 - ‖z‖) ⊆ ball (0 : ℂ) 1 := ball_subset_ball' (by simp)
  refine image_mono hsub (ball_subset_image ((hf n).mono hsub) ((hinj n).mono hsub) ?_)
  have hd : ‖deriv F 0‖ / 2 / C ≤ ‖deriv (f n) z‖ := by
    rw [div_le_iff₀ hC]
    linarith [((hCle (f n) (hf n) (hinj n) z hz).2.1)]
  calc dist v (f n z) < δ := hFz ▸ hn2 z hz
    _ ≤ (1 - ‖z‖) * ‖deriv (f n) z‖ / 320 := by
      rw [hδ]
      gcongr
      · linarith

end Kleinian.Univalent
