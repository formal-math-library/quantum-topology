/-
Collars in which given graphs over the depth are straight lines.
-/
import Canon.Lemmas.Surface.EndCollars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straightened collars

Finitely many graphs over the depth that start at different angles become lines of constant
angle in shallower collars: near depth zero the angle is moved by less than a turn of the circle,
by cut-off multiples of how far each graph has moved.

## Main results

* `FarFloer.Sutured.exists_straight_endCollars`.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace FarFloer.Sutured

/-- Among finitely many angles with different points of the circle, a periodic cut-off is one at
one of them and zero at the others. -/
theorem exists_angleBump {e : Finset ℝ} (he : InjOn Circle.exp (e : Set ℝ)) {a : ℝ}
    (ha : a ∈ e) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β (2 * π) ∧ (∀ θ, β θ ∈ Icc (0 : ℝ) 1) ∧ β a = 1 ∧
      ∀ b ∈ e, b ≠ a → β b = 0 := by
  classical
  obtain ⟨c, hc1, hc⟩ : ∃ c < 1, ∀ b ∈ e, b ≠ a → cos (b - a) ≤ c := by
    have hlt : ∀ b ∈ e.erase a, cos (b - a) < 1 := fun b hb => by
      refine lt_of_le_of_ne (cos_le_one _) fun h => ?_
      obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h
      exact Finset.ne_of_mem_erase hb (he (Finset.mem_of_mem_erase hb) ha
        (Circle.exp_eq_exp.2 ⟨k, by linarith⟩))
    rcases (e.erase a).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun b hb hne => by
        simpa [h] using Finset.mem_erase.2 ⟨hne, hb⟩⟩
    · obtain ⟨m, hm, hmax⟩ := (e.erase a).exists_max_image (fun b => cos (b - a)) h
      exact ⟨cos (m - a), hlt m hm, fun b hb hne => hmax b (Finset.mem_erase.2 ⟨hne, hb⟩)⟩
  refine ⟨fun θ => smoothTransition ((cos (θ - a) - c) / (1 - c)),
    smoothTransition.contDiff.comp (((contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const).div_const _), fun θ => ?_, fun θ => ⟨smoothTransition.nonneg _,
      smoothTransition.le_one _⟩, ?_, fun b hb hne => ?_⟩
  · show smoothTransition ((cos (θ + 2 * π - a) - c) / (1 - c)) = _
    rw [show θ + 2 * π - a = θ - a + 2 * π by ring, cos_add_two_pi]
  · show smoothTransition ((cos (a - a) - c) / (1 - c)) = 1
    rw [sub_self, cos_zero, div_self (sub_pos.2 hc1).ne', smoothTransition.one]
  · exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (hc b hb hne)) (sub_nonneg.2 hc1.le))

/-- **Straightened collars.**  Collars shallower than given ones, off a given compact set, in which
given graphs over the depth with different starting points are lines of constant angle.  Near depth
zero the new coordinates are the old ones. -/
theorem exists_straight_endCollars {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {ι : Type*} [Finite ι] (K : Surface.EndCollars S ι) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (e : ι → Finset ℝ) (he : ∀ i, InjOn Circle.exp (e i : Set ℝ))
    (g : ι → ℝ → ℝ → ℝ)
    (hg : ∀ i, ∀ a ∈ e i, g i a 0 = a ∧ ContinuousOn (g i a) (Icc 0 ε) ∧
      ∀ r ∈ Ioo 0 ε, ContDiffAt ℝ ∞ (g i a) r)
    {L : Set S} (hL : IsCompact L) :
    ∃ (K' : Surface.EndCollars S ι) (T : ι → ℂ → ℂ), Disjoint (K'.below 1) L ∧
      (∀ i (θ : ℝ), Tendsto (T i) (𝓝[Surface.collarStrip] (θ * Complex.I))
        (𝓝 (θ * Complex.I))) ∧
      ∀ i, ∀ z ∈ Surface.collarStrip, (T i z).re ∈ Ioo 0 ε ∧ K'.map i z = K.map i (T i z) ∧
        ∀ a ∈ e i, Circle.exp (T i z).im = Circle.exp (g i a (T i z).re) ↔
          Circle.exp z.im = Circle.exp a := by
  classical
  have := Fintype.ofFinite ι
  choose! β hβ hβp hβI hβ1 hβ0 using fun i a (ha : a ∈ e i) => exists_angleBump (he i) ha
  -- the derivatives of the cut-offs are bounded
  have hB : ∀ i, ∀ a ∈ e i, ∃ B : ℝ, ∀ θ, |deriv (β i a) θ| ≤ B := by
    intro i a ha
    have hc : Continuous (deriv (β i a)) := (hβ i a ha).continuous_deriv (by simp)
    have hp : Periodic (deriv (β i a)) (2 * π) := fun θ => by
      rw [← deriv_comp_add_const, show (fun x => β i a (x + 2 * π)) = β i a from
        funext (hβp i a ha)]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 (2 * π)) hc.continuousOn
    refine ⟨B, fun θ => ?_⟩
    obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico₀ two_pi_pos θ
    rw [he]
    exact hB y (Ico_subset_Icc_self hy)
  choose! B hB using hB
  -- depths at which the graphs have moved little
  obtain ⟨δ, hδ, hδε, hδ1, hδL, hsmall⟩ : ∃ δ > 0, δ < ε ∧ δ ≤ 1 ∧ Disjoint (K.below δ) L ∧
      ∀ r ∈ Ioo 0 δ, ∀ i, (∑ a ∈ e i, |g i a r - a| * (|B i a| + 1)) < 1 / 2 := by
    obtain ⟨b, hb, hbL⟩ := K.exists_disjoint L hL
    have hev : ∀ᶠ r in 𝓝[Icc 0 ε] (0 : ℝ), ∀ i,
        (∑ a ∈ e i, |g i a r - a| * (|B i a| + 1)) < 1 / 2 := by
      refine eventually_all.2 fun i => ?_
      have hc : ContinuousWithinAt (fun r => ∑ a ∈ e i, |g i a r - a| * (|B i a| + 1))
          (Icc 0 ε) 0 :=
        ((continuousOn_finsetSum _ fun a ha =>
          (((hg i a ha).2.1.sub continuousOn_const).abs.mul continuousOn_const))) 0
          ⟨le_rfl, hε.1.le⟩
      refine hc.eventually (Iio_mem_nhds ?_)
      refine (le_of_eq (Finset.sum_eq_zero fun a ha => ?_)).trans_lt (by norm_num)
      rw [(hg i a ha).1, sub_self, abs_zero, zero_mul]
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min (min η ε / 2) b, lt_min (half_pos (lt_min hη hε.1)) hb.1,
      (min_le_left _ _).trans_lt (by linarith [min_le_right η ε, hε.1]),
      (min_le_right _ _).trans hb.2.le,
      hbL.mono_left (iUnion_mono fun i => image_mono fun z hz => ?_), fun r hr => hsub ⟨?_, ?_⟩⟩
    · exact (⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩ : z.re ∈ Ioo 0 b)
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
      linarith [hr.2, min_le_left (min η ε / 2) b, min_le_left η ε]
    · exact ⟨hr.1.le, by linarith [hr.2, min_le_left (min η ε / 2) b, min_le_right η ε, hε.1]⟩
  -- the new angle
  set φ : ι → ℝ → ℝ → ℝ := fun i r θ => θ + ∑ a ∈ e i, β i a θ * (g i a r - a) with hφ
  have hφd : ∀ i r θ, HasDerivAt (φ i r) (1 + ∑ a ∈ e i, deriv (β i a) θ * (g i a r - a)) θ :=
    fun i r θ => (hasDerivAt_id θ).add (HasDerivAt.fun_sum fun a ha =>
      (((hβ i a ha).differentiable (by simp)) θ).hasDerivAt.mul_const _)
  have hφpos : ∀ i, ∀ r ∈ Ioo 0 δ, ∀ θ,
      1 / 2 ≤ 1 + ∑ a ∈ e i, deriv (β i a) θ * (g i a r - a) := by
    intro i r hr θ
    have h1 : |∑ a ∈ e i, deriv (β i a) θ * (g i a r - a)| ≤
        ∑ a ∈ e i, |g i a r - a| * (|B i a| + 1) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((hB i a ha θ).trans (by linarith [le_abs_self (B i a)]))
          (abs_nonneg _))
    linarith [neg_abs_le (∑ a ∈ e i, deriv (β i a) θ * (g i a r - a)), hsmall r hr i]
  have hφmono : ∀ i, ∀ r ∈ Ioo 0 δ, StrictMono (φ i r) := fun i r hr =>
    strictMono_of_hasDerivAt_pos (hφd i r) fun θ => by linarith [hφpos i r hr θ]
  have hφper : ∀ i r θ (k : ℤ), φ i r (θ + k * (2 * π)) = φ i r θ + k * (2 * π) := fun i r θ k => by
    have : ∀ a ∈ e i, β i a (θ + k * (2 * π)) = β i a θ := fun a ha =>
      (hβp i a ha).int_mul k θ
    show θ + k * (2 * π) + ∑ a ∈ e i, β i a (θ + k * (2 * π)) * (g i a r - a) = _
    rw [Finset.sum_congr rfl fun a (ha : a ∈ e i) => congrArg (· * (g i a r - a)) (this a ha)]
    simp only [hφ]
    ring
  have hφa : ∀ i r, ∀ a ∈ e i, φ i r a = g i a r := fun i r a ha => by
    simp only [hφ]
    rw [Finset.sum_eq_single_of_mem a ha fun b hb hne => by rw [hβ0 i b hb a ha (Ne.symm hne),
      zero_mul], hβ1 i a ha]
    ring
  have hφexp : ∀ i, ∀ r ∈ Ioo 0 δ, ∀ θ θ', Circle.exp (φ i r θ) = Circle.exp (φ i r θ') ↔
      Circle.exp θ = Circle.exp θ' := by
    intro i r hr θ θ'
    simp only [Circle.exp_eq_exp]
    exact exists_congr fun k => by rw [← hφper, (hφmono i r hr).injective.eq_iff]
  have hφsurj : ∀ i, ∀ r ∈ Ioo 0 δ, Surjective (φ i r) := by
    intro i r hr y
    have hb : ∀ θ, |φ i r θ - θ| ≤ 1 / 2 := fun θ => by
      simp only [hφ, add_sub_cancel_left]
      refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_))
        (hsmall r hr i).le
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by
        rw [abs_of_nonneg (hβI i a ha θ).1]
        linarith [(hβI i a ha θ).2, abs_nonneg (B i a)]) (abs_nonneg _)
    have hc : Continuous (φ i r) :=
      continuous_iff_continuousAt.2 fun θ => (hφd i r θ).continuousAt
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (show y - 1 ≤ y + 1 by linarith) hc.continuousOn
      (show y ∈ Icc (φ i r (y - 1)) (φ i r (y + 1)) from
        ⟨by linarith [(abs_le.1 (hb (y - 1))).2], by linarith [(abs_le.1 (hb (y + 1))).1]⟩)
    exact ⟨θ, hθ⟩
  -- the coordinates
  set T : ι → ℂ → ℂ := fun i z =>
    ((δ * z.re : ℝ) : ℂ) + (φ i (δ * z.re) z.im : ℂ) * Complex.I
  have hTre : ∀ i z, (T i z).re = δ * z.re := fun i z => by simp [T]
  have hTim : ∀ i z, (T i z).im = φ i (δ * z.re) z.im := fun i z => by simp [T]
  have hdep : ∀ {z : ℂ}, z ∈ Surface.collarStrip → δ * z.re ∈ Ioo 0 δ := fun hz =>
    ⟨mul_pos hδ hz.1, mul_lt_of_lt_one_right hδ hz.2⟩
  have hTs : ∀ i, ∀ z ∈ Surface.collarStrip, T i z ∈ Surface.collarStrip := fun i z hz =>
    ⟨by rw [hTre]; exact (hdep hz).1, by rw [hTre]; exact (hdep hz).2.trans_le hδ1⟩
  have hTlim : ∀ i (θ : ℝ), Tendsto (T i) (𝓝[Surface.collarStrip] (θ * Complex.I))
      (𝓝 (θ * Complex.I)) := by
    intro i θ
    have h0 : T i (θ * Complex.I) = θ * Complex.I := by
      refine Complex.ext (by simp [hTre]) ?_
      rw [hTim]
      simp only [hφ]
      rw [Finset.sum_eq_zero fun a ha => by
        rw [show δ * (θ * Complex.I : ℂ).re = 0 by simp, (hg i a ha).1, sub_self, mul_zero],
        add_zero]
    have hg' : ∀ a ∈ e i, ContinuousWithinAt (fun z : ℂ => g i a (δ * z.re)) Surface.collarStrip
        (θ * Complex.I) := fun a ha =>
      ((hg i a ha).2.1 0 ⟨le_rfl, hε.1.le⟩).comp_of_eq
        (continuous_const.mul Complex.continuous_re).continuousWithinAt
        (fun z hz => ⟨(hdep hz).1.le, ((hdep hz).2.trans hδε).le⟩) (by simp)
    have h1 : ContinuousWithinAt (fun z : ℂ => φ i (δ * z.re) z.im) Surface.collarStrip
        (θ * Complex.I) :=
      Complex.continuous_im.continuousWithinAt.add (tendsto_finsetSum _ fun a ha =>
        ((hβ i a ha).continuous.comp Complex.continuous_im).continuousWithinAt.mul
          ((hg' a ha).sub continuousWithinAt_const))
    have h2 : ContinuousWithinAt (T i) Surface.collarStrip (θ * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (continuous_const.mul Complex.continuous_re)).continuousWithinAt.add
        ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h1).mul
          continuousWithinAt_const)
    rwa [ContinuousWithinAt, h0] at h2
  have hTc : ∀ i, ∀ z ∈ Surface.collarStrip, ContDiffAt ℝ ∞ (T i) z := by
    intro i z hz
    have hr : ContDiffAt ℝ ∞ (fun w : ℂ => δ * w.re) z :=
      (contDiff_const.mul Complex.reCLM.contDiff).contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => φ i (δ * w.re) w.im) z :=
      Complex.imCLM.contDiff.contDiffAt.add (ContDiffAt.sum fun a ha =>
        (((hβ i a ha).comp Complex.imCLM.contDiff).contDiffAt).mul
          ((((hg i a ha).2.2 _ ⟨(hdep hz).1, (hdep hz).2.trans hδε⟩).comp z hr).sub
            contDiffAt_const))
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z h1).mul contDiffAt_const)
  have hTdet : ∀ i, ∀ z ∈ Surface.collarStrip, 0 < (fderiv ℝ (T i) z).det := by
    intro i z hz
    have hd := ((hTc i z hz).differentiableAt (by simp)).hasFDerivAt
    set A := fderiv ℝ (T i) z
    have hre : Complex.reCLM.comp A = δ • Complex.reCLM :=
      (Complex.reCLM.hasFDerivAt.comp z hd).unique ((Complex.reCLM.hasFDerivAt.const_smul δ)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun w => hTre i w))
    have hI : (A Complex.I).im =
        1 + ∑ a ∈ e i, deriv (β i a) z.im * (g i a (δ * z.re) - a) := by
      have hl : HasDerivAt (fun θ : ℝ => (z.re : ℂ) + (θ : ℂ) * Complex.I) Complex.I z.im := by
        simpa using (((hasDerivAt_id z.im).ofReal_comp).mul_const Complex.I).const_add (z.re : ℂ)
      exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.im
        (hd.comp_hasDerivAt_of_eq z.im hl (Complex.re_add_im z).symm)).congr_of_eventuallyEq
          (Eventually.of_forall fun θ => by simp [hTim])).unique (hφd i _ _)
    show 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    have h1 : (A 1).re = δ := by
      have := congrArg (fun A : ℂ →L[ℝ] ℝ => A 1) hre; simpa using this
    have h2 : (A Complex.I).re = 0 := by
      have := congrArg (fun A : ℂ →L[ℝ] ℝ => A Complex.I) hre; simpa using this
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, h1, h2, hI]
    exact mul_pos hδ (by linarith [hφpos i _ (hdep hz) z.im])
  have himage : ∀ a ∈ Ioc (0 : ℝ) 1,
      (⋃ i, (K.map i ∘ T i) '' {z | z.re ∈ Ioo 0 a}) = K.below (δ * a) := by
    intro a ha
    refine iUnion_congr fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine mem_image_of_mem _ (?_ : (T i z).re ∈ Ioo 0 (δ * a))
      rw [hTre]
      exact ⟨mul_pos hδ hz.1, mul_lt_mul_of_pos_left hz.2 hδ⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : w.re ∈ Ioo 0 δ := ⟨hw.1, hw.2.trans_le (mul_le_of_le_one_right hδ.le ha.2)⟩
      obtain ⟨θ, hθ⟩ := hφsurj i w.re hw' w.im
      refine ⟨((w.re / δ : ℝ) : ℂ) + (θ : ℂ) * Complex.I, ⟨?_, ?_⟩, congrArg (K.map i)
        (Complex.ext ?_ ?_)⟩
      · simpa using div_pos hw.1 hδ
      · simpa [div_lt_iff₀ hδ, mul_comm a] using hw.2
      · simp [hTre, mul_div_cancel₀ _ hδ.ne']
      · simp [hTim, mul_div_cancel₀ _ hδ.ne', hθ]
  refine ⟨{
    map := fun i => K.map i ∘ T i
    eq_iff := fun i j z hz w hw => ?_
    contMDiffOn := fun i => fun z hz => (((K.contMDiffOn i).contMDiffAt
      (Surface.isOpen_collarStrip.mem_nhds (hTs i z hz))).comp z
        (hTc i z hz).contMDiffAt).contMDiffWithinAt
    det_pos := fun i z hz => ?_
    isCompact_compl := fun a ha => by
      rw [himage a ha]
      exact K.isCompact_compl _ ⟨mul_pos hδ ha.1, (mul_le_of_le_one_right hδ.le ha.2).trans hδ1⟩
    exists_disjoint := fun Q hQ => ?_ }, T, ?_, hTlim, fun i z hz => ?_⟩
  · refine (K.eq_iff i j _ (hTs i z hz) _ (hTs j w hw)).trans ?_
    rw [hTre, hTre, hTim, hTim, mul_right_inj' hδ.ne']
    refine and_congr_right fun hij => and_congr_right fun hr => ?_
    subst hij
    rw [hr]
    exact hφexp i _ (hdep hw) _ _
  · rw [FloerAnalysis.det_mfderiv_comp
      (((K.contMDiffOn i).contMDiffAt (Surface.isOpen_collarStrip.mem_nhds
        (hTs i z hz))).mdifferentiableAt (by simp))
      ((hTc i z hz).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact mul_pos (K.det_pos i _ (hTs i z hz)) (hTdet i z hz)
  · obtain ⟨b, hb, hbQ⟩ := K.exists_disjoint Q hQ
    refine ⟨min b (1 / 2), ⟨lt_min hb.1 (by norm_num), (min_le_left _ _).trans_lt hb.2⟩, ?_⟩
    rw [himage _ ⟨lt_min hb.1 (by norm_num), (min_le_left _ _).trans hb.2.le⟩]
    refine hbQ.mono_left (iUnion_mono fun i => image_mono fun z hz => ?_)
    exact (⟨hz.1, hz.2.trans_le ((mul_le_of_le_one_left (le_min hb.1.le (by norm_num)) hδ1).trans
      (min_le_left _ _))⟩ : z.re ∈ Ioo 0 b)
  · show Disjoint (⋃ i, _) L
    rw [himage 1 ⟨one_pos, le_rfl⟩, mul_one]
    exact hδL
  · refine ⟨?_, rfl, fun a ha => ?_⟩
    · rw [hTre]
      exact ⟨(hdep hz).1, (hdep hz).2.trans hδε⟩
    · rw [hTre, hTim, ← hφa i (δ * z.re) a ha]
      exact hφexp i _ (hdep hz) _ _

end FarFloer.Sutured

end
