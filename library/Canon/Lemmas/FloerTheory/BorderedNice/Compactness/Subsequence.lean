/-
Limits of almost holomorphic models on the disc.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Oscillation
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Limits of disc models

A disc model is an almost holomorphic map of the disc to the strip, continuous up to the circle
off a closed set of corners, with prescribed real part on the circle.  Models whose dilatations
tend to zero and whose heights at the centre are bounded have a subsequence converging locally
uniformly off the corners, and the limit is holomorphic inside.

## Main definitions

* `FloerTheory.BorderedNice.IsDiscModel`: the models.

## Main results

* `FloerTheory.BorderedNice.exists_subseq_tendsto_model`: the subsequence with its limit.
-/

open Set MeasureTheory Filter Topology Metric
open scoped Real ENNReal Interval

noncomputable section

namespace FloerTheory.BorderedNice

/-- A disc model with corners in `F`, real part `g` on the circle off them, and dilatation at most
`k`. -/
structure IsDiscModel (F : Set ℂ) (g : ℂ → ℝ) (k : ℝ) (f : ℂ → ℂ) : Prop where
  /-- It is twice differentiable inside. -/
  contDiffOn : ContDiffOn ℝ 2 f (ball 0 1)
  /-- It is continuous up to the circle off the corners. -/
  continuousOn : ContinuousOn f (closedBall 0 1 \ F)
  /-- It is almost holomorphic. -/
  almost : ∀ z ∈ ball (0 : ℂ) 1,
    ‖fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1‖ ≤ k * ‖fderiv ℝ f z 1‖
  /-- It maps to the strip. -/
  re_mem : ∀ z ∈ ball (0 : ℂ) 1, (f z).re ∈ Icc (0 : ℝ) 1
  /-- Its real part on the circle. -/
  re_edge : ∀ z ∈ sphere (0 : ℂ) 1 \ F, (f z).re = g z

variable {F : Set ℂ} {g : ℂ → ℝ}

/-- A point off the corners has a disc about it that avoids them and on whose part of the circle
the prescribed real part is one of `0` and `1` throughout. -/
theorem exists_edge_radius_off (hF : IsClosed F) (hg : ContinuousOn g (sphere 0 1 \ F))
    (hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, g z = 0 ∨ g z = 1) {p : ℂ}
    (hp : p ∈ closedBall (0 : ℂ) 1 \ F) :
    ∃ ρ c : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ closedBall p (2 * ρ) ⊆ Fᶜ ∧ (c = 0 ∨ c = 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1 ∩ closedBall p (2 * ρ), g z = c := by
  suffices h : ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ᶠ z in 𝓝 p, z ∈ sphere (0 : ℂ) 1 → g z = c by
    obtain ⟨c, hc, hev⟩ := h
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((eventually_mem_set.2 (hF.isOpen_compl.mem_nhds hp.2)).and hev)
    have h2 : 2 * min (1 / 2) (R / 2) ≤ R := by linarith [min_le_right (1 / 2) (R / 2)]
    exact ⟨min (1 / 2) (R / 2), c, lt_min one_half_pos (half_pos hR), min_le_left _ _,
      fun z hz => (hsub (closedBall_subset_closedBall h2 hz)).1, hc,
      fun z hz => (hsub (closedBall_subset_closedBall h2 hz.2)).2 hz.1⟩
  rcases (mem_closedBall_zero_iff.1 hp.1).lt_or_eq with h | h
  · refine ⟨0, .inl rfl, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with z hz hz1
    exact absurd (mem_sphere_zero_iff_norm.1 hz1) (mem_ball_zero_iff.1 hz).ne
  · have hp' : p ∈ sphere (0 : ℂ) 1 \ F := ⟨mem_sphere_zero_iff_norm.2 h, hp.2⟩
    refine ⟨g p, hg01 p hp', ?_⟩
    have hev := eventually_nhdsWithin_iff.1 ((hg p hp').eventually
      (ball_mem_nhds (g p) one_half_pos))
    filter_upwards [hev, hF.isOpen_compl.mem_nhds hp.2] with z hz hzF hz1
    have h2 := hz ⟨hz1, hzF⟩
    rw [Real.dist_eq, abs_lt] at h2
    rcases hg01 z ⟨hz1, hzF⟩ with a | a <;> rcases hg01 p hp' with b | b <;>
      rw [a, b] at h2 ⊢ <;> linarith [h2.1, h2.2]

/-- The models with dilatation at most `1 / 4` have one modulus of continuity at every point off
the corners. -/
theorem exists_modulus_model (hF : IsClosed F) (hg : ContinuousOn g (sphere 0 1 \ F))
    (hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, g z = 0 ∨ g z = 1) {p : ℂ}
    (hp : p ∈ closedBall (0 : ℂ) 1 \ F) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ f : ℂ → ℂ, IsDiscModel F g (1 / 4) f →
      ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball p δ, ‖f z - f p‖ ≤ η := by
  obtain ⟨ρ, c, hρ, hρ1, hsub, hc, hedge⟩ := exists_edge_radius_off hF hg hg01 hp
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus hρ hρ1 hη p (mem_closedBall_zero_iff.1 hp.1)
  have hδ' : 0 < min δ (2 * ρ) := lt_min hδ (by linarith)
  refine ⟨min δ (2 * ρ), hδ', fun f hf z hz => ?_⟩
  have hball : ball p (min δ (2 * ρ)) ⊆ Fᶜ :=
    ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall).trans hsub
  have hin : ball (0 : ℂ) 1 ∩ ball p (min δ (2 * ρ)) ⊆ closedBall 0 1 \ F := fun w hw =>
    ⟨ball_subset_closedBall hw.1, hball hw.2⟩
  have key := hmod f c hf.contDiffOn hf.almost (fun y hy => hf.re_mem y hy.1) hc fun y hy => by
    have hy' : y ∈ closedBall (0 : ℂ) 1 \ F := ⟨sphere_subset_closedBall hy.1, hsub hy.2⟩
    have h := ((Complex.continuous_re.comp_continuousOn hf.continuousOn) y hy').tendsto
    rw [Function.comp_apply, hf.re_edge y ⟨hy.1, hy'.2⟩, hedge y hy] at h
    refine h.mono_left (nhdsWithin_le_of_mem ?_)
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (hF.isOpen_compl.mem_nhds hy'.2)] with w hw hwF
    exact ⟨ball_subset_closedBall hw, hwF⟩
  have hcl : ∀ y ∈ closedBall (0 : ℂ) 1 ∩ ball p (min δ (2 * ρ)),
      (𝓝[ball 0 1 ∩ ball p (min δ (2 * ρ))] y).NeBot ∧
        Tendsto f (𝓝[ball 0 1 ∩ ball p (min δ (2 * ρ))] y) (𝓝 (f y)) := fun y hy =>
    ⟨mem_closure_iff_nhdsWithin_neBot.1 (isOpen_ball.closure_inter
        ⟨(closure_ball (0 : ℂ) one_ne_zero).symm ▸ hy.1, hy.2⟩),
      ((hf.continuousOn y ⟨hy.1, hball hy.2⟩).mono hin).tendsto⟩
  obtain ⟨_, hz'⟩ := hcl z hz
  obtain ⟨_, hp'⟩ := hcl p ⟨hp.1, mem_ball_self hδ'⟩
  refine le_of_tendsto ((hz'.sub tendsto_const_nhds).norm)
    (eventually_mem_nhdsWithin.mono fun w hw => ?_)
  refine le_of_tendsto ((tendsto_const_nhds.sub hp').norm)
    (eventually_mem_nhdsWithin.mono fun w' hw' => ?_)
  exact key w ⟨hw.1, ball_subset_ball (min_le_left _ _) hw.2⟩ w'
    ⟨hw'.1, ball_subset_ball (min_le_left _ _) hw'.2⟩

/-- The energy of the models is bounded on every smaller disc. -/
theorem exists_lintegral_model_le {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, ∀ f : ℂ → ℂ, IsDiscModel F g (1 / 4) f →
      ∫⁻ z in closedBall (0 : ℂ) r, ENNReal.ofReal (‖fderiv ℝ f z 1‖ ^ 2) ≤ ENNReal.ofReal C := by
  let φ : ContDiffBump (0 : ℂ) := ⟨r, (1 + r) / 2, hr, by linarith⟩
  have hts : tsupport (φ : ℂ → ℝ) ⊆ ball 0 1 := φ.tsupport_eq.trans_subset
    (closedBall_subset_ball (show (1 + r) / 2 < 1 by linarith))
  refine ⟨256 * ∫ z, ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2, fun f hf => ?_⟩
  refine le_trans ?_ (lintegral_sq_mul_energy_le hf.contDiffOn hf.almost φ.contDiff
    φ.hasCompactSupport (fun z hz => hf.re_mem z hz.1) (.inl rfl)
    fun z hz => absurd (mem_sphere_zero_iff_norm.1 hz.1) (mem_ball_zero_iff.1 (hts hz.2)).ne)
  refine (setLIntegral_mono' isClosed_closedBall.measurableSet fun z hz => ?_).trans
    (lintegral_mono_set (closedBall_subset_ball hr1))
  rw [φ.one_of_mem_closedBall hz, one_pow, one_mul]

/-- A model with smaller dilatation is a model. -/
theorem IsDiscModel.mono {k k' : ℝ} {f : ℂ → ℂ} (h : IsDiscModel F g k f) (hk : k ≤ k') :
    IsDiscModel F g k' f :=
  ⟨h.contDiffOn, h.continuousOn,
    fun z hz => (h.almost z hz).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)),
    h.re_mem, h.re_edge⟩

/-- The norm of an integral over an interval, in extended reals. -/
theorem enorm_intervalIntegral_le (h : ℝ → ℂ) (a b : ℝ) :
    ‖∫ x in a..b, h x‖ₑ ≤ ∫⁻ x in Ι a b, ‖h x‖ₑ := by
  rw [← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
  exact enorm_integral_le_lintegral_enorm _

/-- **The subsequence.**  Models with dilatations tending to zero and bounded heights at the centre
subconverge, locally uniformly off the corners, to a model without dilatation, holomorphic
inside. -/
theorem exists_subseq_tendsto_model (hF : IsClosed F) (hF1 : F ⊆ sphere 0 1)
    (hg : ContinuousOn g (sphere 0 1 \ F))
    (hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, g z = 0 ∨ g z = 1)
    {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 0)) (hk4 : ∀ n, k n ≤ 1 / 4)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, IsDiscModel F g (k n) (f n)) {B : ℝ}
    (h0 : ∀ n, |(f n 0).im| ≤ B) :
    ∃ (φ : ℕ → ℕ) (f₀ : ℂ → ℂ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) f₀ atTop (closedBall 0 1 \ F) ∧
      ContinuousOn f₀ (closedBall 0 1 \ F) ∧ DifferentiableOn ℂ f₀ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, (f₀ z).re ∈ Icc (0 : ℝ) 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1 \ F, (f₀ z).re = g z := by
  set S : Set ℂ := closedBall 0 1 \ F
  have hballS : ball (0 : ℂ) 1 ⊆ S := fun z hz => ⟨ball_subset_closedBall hz,
    fun h => (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 (hF1 h))⟩
  have hf4 : ∀ n, IsDiscModel F g (1 / 4) (f n) := fun n => (hf n).mono (hk4 n)
  choose δ hδ hmod using fun (p : S) (η : {η : ℝ // 0 < η}) =>
    exists_modulus_model hF hg hg01 p.2 η.2
  have : PreconnectedSpace S := Subtype.preconnectedSpace
    ((convex_ball (0 : ℂ) 1).isPreconnected.subset_closure hballS
      (sdiff_subset.trans (closure_ball (0 : ℂ) one_ne_zero).ge))
  have : LocallyCompactSpace S :=
    ((isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).isLocallyClosed.inter
      hF.isOpen_compl.isLocallyClosed).locallyCompactSpace
  -- the heights are bounded at every point
  set T : Set S := {p | ∃ M, ∀ n, ‖f n p‖ ≤ M}
  have hT : IsClopen T := by
    have hnear : ∀ (p : S), ∀ q : S, dist (q : ℂ) p < δ p ⟨1, one_pos⟩ → ∀ n,
        |‖f n q‖ - ‖f n p‖| ≤ 1 := fun p q hq n =>
      (abs_norm_sub_norm_le _ _).trans
        (hmod p ⟨1, one_pos⟩ (f n) (hf4 n) q ⟨q.2.1, mem_ball.2 hq⟩)
    refine ⟨⟨Metric.isOpen_iff.2 fun p hp => ⟨δ p ⟨1, one_pos⟩, hδ _ _, fun q hq hqT => hp ?_⟩⟩,
      Metric.isOpen_iff.2 fun p ⟨M, hM⟩ => ⟨δ p ⟨1, one_pos⟩, hδ _ _, fun q hq =>
        ⟨M + 1, fun n => by linarith [(abs_le.1 (hnear p q hq n)).2, hM n]⟩⟩⟩
    obtain ⟨M, hM⟩ := hqT
    exact ⟨M + 1, fun n => by linarith [(abs_le.1 (hnear p q hq n)).1, hM n]⟩
  have hT0 : T.Nonempty := by
    refine ⟨⟨0, hballS (mem_ball_self one_pos)⟩, 1 + B, fun n => ?_⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (h0 n))
    obtain ⟨h1, h2⟩ := (hf n).re_mem 0 (mem_ball_self one_pos)
    exact abs_le.2 ⟨by linarith, h2⟩
  have hbdd : ∀ p : S, p ∈ T := fun p => (hT.eq_univ hT0).symm ▸ mem_univ p
  choose M hM using hbdd
  -- the compact family
  set A : Set C(S, ℂ) := {w | (∀ p : S, ‖w p‖ ≤ M p) ∧
    ∀ (p : S) η, ∀ q : S, dist (q : ℂ) p < δ p η → ‖w q - w p‖ ≤ η.1} with hA
  have heq : Equicontinuous ((↑) : A → S → ℂ) := fun p => by
    refine Metric.equicontinuousAt_iff.2 fun ε hε => ⟨δ p ⟨ε / 2, half_pos hε⟩, hδ _ _,
      fun q hq w => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (w.2.2 p ⟨ε / 2, half_pos hε⟩ q hq).trans_lt (half_lt_self hε)
  have hAc : IsCompact A := by
    refine ArzelaAscoli.isCompact_of_equicontinuous A ?_ heq
    have himg : ContinuousMap.toFun '' A = {w : S → ℂ | (∀ p : S, ‖w p‖ ≤ M p) ∧
        ∀ (p : S) η, ∀ q : S, dist (q : ℂ) p < δ p η → ‖w q - w p‖ ≤ η.1} := by
      ext w
      refine ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hw => ⟨⟨w, ?_⟩, hw, rfl⟩⟩
      refine continuous_iff_continuousAt.2 fun p => Metric.continuousAt_iff.2 fun ε hε =>
        ⟨δ p ⟨ε / 2, half_pos hε⟩, hδ _ _, fun {q} hq => ?_⟩
      rw [dist_eq_norm]
      exact (hw.2 p ⟨ε / 2, half_pos hε⟩ q hq).trans_lt (half_lt_self hε)
    rw [himg]
    refine (isCompact_univ_pi fun p => isCompact_closedBall (0 : ℂ) (M p)).of_isClosed_subset ?_
      fun w hw p _ => mem_closedBall_zero_iff.2 (hw.1 p)
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun p => isClosed_le (continuous_apply p).norm continuous_const).inter
      (isClosed_iInter fun p => isClosed_iInter fun η => isClosed_iInter fun q =>
        isClosed_iInter fun _ => isClosed_le ((continuous_apply q).sub (continuous_apply p)).norm
          continuous_const)
  let G : ℕ → C(S, ℂ) := fun n => ⟨fun p => f n p, (hf n).continuousOn.domRestrict⟩
  have hG : ∀ n, G n ∈ A := fun n => ⟨fun p => hM p n, fun p η q hq =>
    hmod p η (f n) (hf4 n) q ⟨q.2.1, mem_ball.2 hq⟩⟩
  obtain ⟨w₀, -, φ, hφ, hlim⟩ := hAc.tendsto_subseq hG
  classical
  set f₀ : ℂ → ℂ := fun z => if h : z ∈ S then w₀ ⟨z, h⟩ else 0
  have hf₀ : S.domRestrict f₀ = w₀ := funext fun p => dif_pos p.2
  have hu : TendstoLocallyUniformlyOn (fun n => f (φ n)) f₀ atTop S := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,
      show f₀ ∘ ((↑) : S → ℂ) = w₀ from hf₀]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hlim
  have hc : ContinuousOn f₀ S := hu.continuousOn
    (Frequently.of_forall fun n => (hf _).continuousOn)
  have hre : ∀ z ∈ S, Tendsto (fun n => (f (φ n) z).re) atTop (𝓝 (f₀ z).re) := fun z hz =>
    (Complex.continuous_re.tendsto _).comp (hu.tendsto_at hz)
  refine ⟨φ, f₀, hφ, hu, hc, ?_, fun z hz => isClosed_Icc.mem_of_tendsto (hre z (hballS hz))
    (Eventually.of_forall fun n => (hf _).re_mem z hz), fun z hz => tendsto_nhds_unique
    ((hre z ⟨sphere_subset_closedBall hz.1, hz.2⟩).congr fun n => (hf _).re_edge z hz)
    tendsto_const_nhds⟩
  -- no circulation in the limit
  refine (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).1
    ⟨fun a b hab => ?_, hc.mono hballS⟩
  set R : Set ℂ := [[a.re, b.re]] ×ℂ [[a.im, b.im]]
  have hR : IsCompact R := (isCompact_uIcc.reProdIm isCompact_uIcc)
  obtain ⟨r, hr, hRr⟩ : ∃ r, (0 < r ∧ r < 1) ∧ R ⊆ closedBall 0 r := by
    obtain ⟨r, hr1, hRr⟩ := exists_lt_subset_ball hR.isClosed hab
    exact ⟨max r (1 / 2), ⟨lt_max_of_lt_right one_half_pos, max_lt hr1 one_half_lt_one⟩,
      hRr.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))⟩
  obtain ⟨C, hC⟩ := exists_lintegral_model_le (F := F) (g := g) hr.1 hr.2
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  -- the same for the maps
  set W : (ℂ → ℂ) → ℂ := fun h => (∫ x : ℝ in a.re..b.re, h (x + a.im * Complex.I)) -
    (∫ x : ℝ in a.re..b.re, h (x + b.im * Complex.I)) +
    Complex.I • (∫ y : ℝ in a.im..b.im, h (b.re + y * Complex.I)) -
    Complex.I • (∫ y : ℝ in a.im..b.im, h (a.re + y * Complex.I))
  show W f₀ = 0
  have hbound : ∀ n, ‖W (f n)‖ₑ ≤
      ENNReal.ofReal (k n) * (volume (closedBall (0 : ℂ) r) + ENNReal.ofReal C) := by
    intro n
    set D : ℂ → ℂ →L[ℝ] ℂ := fderiv ℝ (f n)
    have hRb : R ⊆ ball 0 1 := hab
    have hDc : ∀ v, ContinuousOn (fun z => D z v) R := fun v =>
      (((hf n).contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball one_le_two).clm_apply
        continuousOn_const).mono hRb
    have hW : W (f n) = ∫ x : ℝ in a.re..b.re, ∫ y : ℝ in a.im..b.im,
        Complex.I • D (x + y * Complex.I) 1 - D (x + y * Complex.I) Complex.I := by
      refine Complex.integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real (f n) D a b
        ((hf n).contDiffOn.continuousOn.mono hRb) (fun x hx => ?_)
        ((((hDc 1).const_smul Complex.I).sub (hDc Complex.I)).integrableOn_compact hR)
      exact (((hf n).contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hRb
        ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩))).differentiableAt
          two_ne_zero).hasFDerivAt
    set P : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) r).indicator fun z => ENNReal.ofReal ‖D z 1‖
    have hPm : Measurable P := (measurable_fderiv_apply_const ℝ (f n) 1).norm.ennreal_ofReal
      |>.indicator isClosed_closedBall.measurableSet
    calc ‖W (f n)‖ₑ ≤ ∫⁻ x in Ι a.re b.re, ∫⁻ y in Ι a.im b.im,
          ‖Complex.I • D (x + y * Complex.I) 1 - D (x + y * Complex.I) Complex.I‖ₑ := by
          rw [hW]
          exact (enorm_intervalIntegral_le _ _ _).trans
            (lintegral_mono fun x => enorm_intervalIntegral_le _ _ _)
      _ ≤ ∫⁻ x in Ι a.re b.re, ∫⁻ y in Ι a.im b.im,
          ENNReal.ofReal (k n) * P (x + y * Complex.I) := by
          refine setLIntegral_mono' measurableSet_uIoc fun x hx =>
            setLIntegral_mono' measurableSet_uIoc fun y hy => ?_
          have hz : (x : ℂ) + y * Complex.I ∈ R := by
            constructor <;> simp [uIoc_subset_uIcc hx, uIoc_subset_uIcc hy]
          rw [show P _ = _ from indicator_of_mem (hRr hz) _,
            ← ENNReal.ofReal_mul' (norm_nonneg _), ← ofReal_norm, norm_sub_rev]
          exact ENNReal.ofReal_le_ofReal (by simpa using (hf n).almost _ (hRb hz))
      _ ≤ ENNReal.ofReal (k n) * ∫⁻ x : ℝ, ∫⁻ y : ℝ, P (x + y * Complex.I) := by
          simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine mul_le_mul le_rfl ?_ zero_le zero_le
          exact (lintegral_mono fun x => setLIntegral_le_lintegral _ _).trans
            (setLIntegral_le_lintegral _ _)
      _ ≤ ENNReal.ofReal (k n) * (volume (closedBall (0 : ℂ) r) + ENNReal.ofReal C) := by
          gcongr
          have hprod : ∫⁻ z, P z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, P (x + y * Complex.I) := by
            rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp hPm,
              Measure.volume_eq_prod, lintegral_prod
                (fun z => P (Complex.measurableEquivRealProd.symm z))
                (hPm.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
            refine lintegral_congr fun x => lintegral_congr fun y => ?_
            congr 1
            apply Complex.ext <;> simp
          rw [← hprod, lintegral_indicator isClosed_closedBall.measurableSet]
          refine (setLIntegral_mono' isClosed_closedBall.measurableSet fun z _ => ?_).trans
            ((lintegral_add_left measurable_const _).trans_le
              (add_le_add (setLIntegral_one _).le (hC _ (hf4 n))))
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖D z 1‖ - 1)])
  have hline : ∀ (γ : ℝ → ℂ) (p q : ℝ), Continuous γ → MapsTo γ [[p, q]] R →
      Tendsto (fun n => ∫ t in p..q, f (φ n) (γ t)) atTop (𝓝 (∫ t in p..q, f₀ (γ t))) := by
    intro γ p q hγ hγR
    have hu' : TendstoUniformlyOn (fun n => f (φ n) ∘ γ) (f₀ ∘ γ) atTop [[p, q]] :=
      (((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hR).1
        (hu.mono fun z hz => hballS (hab hz))).comp γ).mono hγR
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have hpos : 0 < ε / (|q - p| + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu' _ hpos)
    refine ⟨N, fun n hn => ?_⟩
    have hi : ∀ h : ℂ → ℂ, ContinuousOn h S → IntervalIntegrable (fun t => h (γ t)) volume p q :=
      fun h hh => ((hh.mono fun z hz => hballS (hab hz)).comp hγ.continuousOn
        hγR).intervalIntegrable
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hi _ (hf _).continuousOn) (hi _ hc)]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε / (|q - p| + 1)) fun t ht => ?_) ?_
    · rw [← dist_eq_norm, dist_comm]
      exact (hN n hn t (uIoc_subset_uIcc ht)).le
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg (q - p)]
  have hWlim : Tendsto (fun n => W (f (φ n))) atTop (𝓝 (W f₀)) := by
    refine (((hline (fun x => x + a.im * Complex.I) _ _ (by fun_prop) fun x hx => ?_).sub
      (hline (fun x => x + b.im * Complex.I) _ _ (by fun_prop) fun x hx => ?_)).add
      ((hline (fun y => b.re + y * Complex.I) _ _ (by fun_prop) fun y hy => ?_).const_smul
        Complex.I)).sub
      ((hline (fun y => a.re + y * Complex.I) _ _ (by fun_prop) fun y hy => ?_).const_smul
        Complex.I) <;> constructor <;>
      simp [*, left_mem_uIcc, right_mem_uIcc]
  have hfin : volume (closedBall (0 : ℂ) r) + ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨measure_closedBall_lt_top.ne, ENNReal.ofReal_ne_top⟩
  have hz : Tendsto (fun n => W (f (φ n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (hk.comp hφ.tendsto_atTop)) (.inr hfin)
    rw [ENNReal.ofReal_zero, zero_mul] at h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        fun n => hbound (φ n))
    simpa [Function.comp_def] using this
  exact tendsto_nhds_unique hWlim hz

end FloerTheory.BorderedNice
