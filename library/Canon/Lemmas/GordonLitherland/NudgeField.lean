/-
Fields along a loop of a crossed pair that nudge it into one colour.
-/
import Canon.Lemmas.GordonLitherland.ColouringNormal
import Canon.Lemmas.GordonLitherland.CrossingSign
import Canon.Knot.Complement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nudging a loop into a colour

Let `nC` be the unit normal of the first surface of a crossed pair that points into the colour `C`
and `x` a loop of that surface that crosses the circles transversally.  There is a smooth normal
field along `x` which is a nonnegative multiple of `nC`, equal to it at the times at which `x` is
in a given closed set off the circles and zero at the crossings, such that the loop moved a short
way along it is in `C` except at the crossings.

## Main results

* `Knot.GordonLitherland.IsCrossingChart.exists_normal_sides`.
* `Knot.GordonLitherland.IsCrossedPair.exists_nudge`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Metric

noncomputable section

namespace Knot.GordonLitherland

variable {F S X B C : Set E3} {φ : OpenPartialHomeomorph E3 E3} {n m : ℕ}
  {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m}

/-- Near a simple zero a function has the sign and the size of its linear part. -/
theorem eventually_near_simple_zero {u : ℝ → ℝ} {a τ : ℝ} (hu : HasDerivAt u a τ) (h0 : u τ = 0)
    (ha : a ≠ 0) : ∀ᶠ t in 𝓝 τ, t ≠ τ →
      0 < a * (t - τ) * u t ∧ |a| / 2 * |t - τ| ≤ |u t| ∧ |u t| ≤ 2 * |a| * |t - τ| := by
  filter_upwards [(hasDerivAt_iff_isLittleO.1 hu).def (half_pos (abs_pos.2 ha))] with t ht hne
  simp only [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at ht
  have hd : (t - τ) * a ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne) ha
  have hlin : |(t - τ) * a| = |t - τ| * |a| := abs_mul _ _
  have h1 : |(t - τ) * a| - |u t| ≤ |u t - (t - τ) * a| := by
    rw [abs_sub_comm (u t)]; exact abs_sub_abs_le_abs_sub _ _
  have h2 : |u t| - |(t - τ) * a| ≤ |u t - (t - τ) * a| := abs_sub_abs_le_abs_sub _ _
  refine ⟨?_, by nlinarith, by nlinarith [abs_nonneg (t - τ), abs_nonneg a]⟩
  by_contra hle
  push Not at hle
  nlinarith [sq_abs (u t - (t - τ) * a), abs_nonneg (u t - (t - τ) * a), sq_abs ((t - τ) * a),
    mul_self_pos.2 hd, mul_le_mul ht ht (abs_nonneg _) (by positivity), sq_nonneg (u t)]

/-- Near a point of a crossing chart there is a smooth unit field that is normal to `F`, along
which the first coordinate grows from `F` while the second one changes at most linearly. -/
theorem IsCrossingChart.exists_normal_sides (h : IsCrossingChart F S X B C φ) {p : E3}
    (hp : p ∈ φ.source) : ∃ (g : E3 → E3) (M δ : ℝ), 0 < δ ∧ 0 ≤ M ∧
      ContDiffOn ℝ ∞ g φ.source ∧ ∀ᶠ q in 𝓝 p, q ∈ φ.source ∧ ‖g q‖ = 1 ∧
        (q ∈ F → ∀ v : E3, (∀ w ∈ tangentConeAt ℝ F q, ⟪v, w⟫ = 0) ↔ ∃ a : ℝ, v = a • g q) ∧
        ∀ r : ℝ, |r| < δ → q + r • g q ∈ φ.source ∧
          |φ (q + r • g q) 1 - φ q 1| ≤ M * |r| ∧
          (q ∈ F → r ≠ 0 → 0 < r * φ (q + r • g q) 0) := by
  have hφ := h.mem_maximalAtlas
  have hsm : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  set G : E3 → E3 := fun x => gradient (fun y => φ y 0) x with hG
  have hGs : ContDiffOn ℝ ∞ G φ.source :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hsm
        ).fderiv_of_isOpen φ.open_source (by simp))
  have hG0 : ∀ x ∈ φ.source, ‖G x‖ ≠ 0 := fun x hx =>
    norm_ne_zero_iff.2 (gradient_chart_zero_ne_zero hφ hx)
  set g : E3 → E3 := fun x => ‖G x‖⁻¹ • G x with hg
  have hgs : ContDiffOn ℝ ∞ g φ.source :=
    ((hGs.norm ℝ fun x hx => norm_ne_zero_iff.1 (hG0 x hx)).inv hG0).smul hGs
  have hg1 : ∀ x ∈ φ.source, ‖g x‖ = 1 := fun x hx => by
    rw [hg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hG0 x hx)]
  have hgi : ∀ x ∈ φ.source, ∀ w, ⟪g x, w⟫ = ‖G x‖⁻¹ * fderiv ℝ φ x w 0 := fun x hx w => by
    rw [hg, real_inner_smul_left, inner_gradient_chart_zero hφ hx]
  -- the speed of the first coordinate along the field, and a Lipschitz bound
  set z : E3 × ℝ → E3 := fun y => y.1 + y.2 • g y.1 with hz
  have hgc : ContinuousAt (fun y : E3 × ℝ => g y.1) (p, 0) :=
    (hgs.continuousOn.continuousAt (φ.open_source.mem_nhds hp)).comp_of_eq
      continuous_fst.continuousAt rfl
  have hzc : ContinuousAt z (p, 0) := continuousAt_fst.add (continuousAt_snd.smul hgc)
  have hz0 : z (p, 0) = p := by simp [hz]
  set d : E3 × ℝ → ℝ := fun y => fderiv ℝ φ (z y) (g y.1) 0 with hd
  have hdc : ContinuousAt d (p, 0) := by
    have h1 : ContinuousAt (fun y => fderiv ℝ φ (z y)) (p, 0) :=
      ((continuousOn_fderiv_chart hφ).continuousAt (φ.open_source.mem_nhds hp)).comp_of_eq hzc hz0
    exact (PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp (h1.clm_apply hgc)
  have hd0 : 0 < d (p, 0) := by
    have h1 := hgi p hp (g p)
    rw [real_inner_self_eq_norm_sq, hg1 p hp, one_pow] at h1
    rw [hd]
    dsimp only
    rw [hz0]
    by_contra hle
    nlinarith [mul_nonneg (inv_nonneg.2 (norm_nonneg (G p))) (neg_nonneg.2 (not_lt.1 hle))]
  obtain ⟨K, V, hV, hLip⟩ := ((hsm.contDiffAt (φ.open_source.mem_nhds hp)).of_le
    (m := 1) (by simp)).exists_lipschitzOnWith
  have hev : ∀ᶠ y in 𝓝 (p, (0 : ℝ)), 0 < d y ∧ z y ∈ φ.source ∧ z y ∈ V ∧ y.1 ∈ V :=
    (hdc.eventually (eventually_gt_nhds hd0)).and
      ((hzc.eventually_mem (φ.open_source.mem_nhds (by rw [hz0]; exact hp))).and
        ((hzc.eventually_mem (by rw [hz0]; exact hV)).and (continuousAt_fst.eventually_mem hV)))
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨g, K, δ, hδ, K.2, hgs, ?_⟩
  filter_upwards [hpa, φ.open_source.mem_nhds hp] with q hq hqs
  have habs : ∀ r : ℝ, |r| < δ → 0 < d (q, r) ∧ z (q, r) ∈ φ.source ∧ z (q, r) ∈ V ∧ q ∈ V :=
    fun r hr => hab hq (hδb (by rw [Real.dist_eq, sub_zero]; exact hr))
  refine ⟨hqs, hg1 q hqs, fun hqF v => ?_, fun r hr => ⟨(habs r hr).2.1, ?_, fun hqF hr0 => ?_⟩⟩
  · have hcone : ∀ w, w ∈ tangentConeAt ℝ F q ↔ ⟪g q, w⟫ = 0 := fun w => by
      rw [mem_tangentConeAt_iff_of_surfaceChart hφ (image_eq_of_mem_iff h.mem_left_iff) hqs hqF,
        hgi q hqs]
      simp [hG0 q hqs]
    constructor
    · intro hv
      refine ⟨⟪g q, v⟫, ?_⟩
      have hperp : ⟪g q, v - ⟪g q, v⟫ • g q⟫ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hg1 q hqs]
        ring
      have h1 := hv _ ((hcone _).2 hperp)
      refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      rw [inner_sub_left, h1, real_inner_smul_left, hperp]
      ring
    · rintro ⟨a, rfl⟩ w hw
      rw [real_inner_smul_left, (hcone w).1 hw, mul_zero]
  · obtain ⟨-, -, h1, h2⟩ := habs r hr
    have h3 := hLip.dist_le_mul _ h1 _ h2
    rw [dist_eq_norm, dist_eq_norm, hz, add_sub_cancel_left, norm_smul, hg1 q hqs, mul_one,
      Real.norm_eq_abs] at h3
    refine le_trans ?_ h3
    simpa using PiLp.norm_apply_le (φ (q + r • g q) - φ q) (1 : Fin 3)
  · set u : ℝ → ℝ := fun s => φ (z (q, s)) 0 with hu
    have hder : ∀ s ∈ Ioo (-δ) δ, HasDerivAt u (d (q, s)) s := fun s hs => by
      have h1 : HasDerivAt (fun s' => z (q, s')) (g q) s := by
        simpa [hz] using ((hasDerivAt_id s).smul_const (g q)).const_add q
      exact (hasFDerivAt_chart_zero hφ (habs s (abs_lt.2 hs)).2.1).comp_hasDerivAt s h1
    have hmono : StrictMonoOn u (Ioo (-δ) δ) :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt) fun s hs => by
          rw [interior_Ioo] at hs
          rw [(hder s hs).deriv]
          exact (habs s (abs_lt.2 hs)).1
    have hu0 : u 0 = 0 := by simpa [hu, hz] using (h.mem_left_iff q hqs).1 hqF
    show 0 < r * u r
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · exact mul_pos_of_neg_of_neg hneg (hu0 ▸ hmono (abs_lt.1 hr) ⟨by linarith, hδ⟩ hneg)
    · exact mul_pos hpos (hu0 ▸ hmono ⟨by linarith, hδ⟩ (abs_lt.1 hr) hpos)

/-- A transversal crossing of a circle by a loop of the first surface: the second coordinate of
the loop has a simple zero there. -/
theorem IsCrossingChart.deriv_coord_ne_zero (h : IsCrossingChart F S X B C φ) {x : ℝ → E3} {τ : ℝ}
    (hx : DifferentiableAt ℝ x τ) (hxX : x τ ∈ X) (hq : x τ ∈ φ.source)
    (htr : deriv x τ ∉ tangentConeAt ℝ S (x τ)) :
    fderiv ℝ φ (x τ) (deriv x τ) 1 ≠ 0 ∧
      HasDerivAt (fun t => φ (x t) 1) (fderiv ℝ φ (x τ) (deriv x τ) 1) τ := by
  refine ⟨fun h1 => htr ?_, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_chart_comp h.mem_maximalAtlas hx hq)⟩
  have := tangentConeAt_mono_field (𝕜' := ℝ) (fderiv_chart_symm_mem_posTangentConeAt
    h.mem_maximalAtlas (image_eq_of_mem_iff (M := {y : E3 | y 1 = 0}) h.mem_right_iff) hq
    (v := fderiv ℝ φ (x τ) (deriv x τ))
    (Eventually.of_forall fun s => by simp [((h.mem_circles_iff _ hq).1 hxX).2, h1]))
  rwa [(fderiv_chart_apply_symm h.mem_maximalAtlas hq _).2] at this

/-- A short step along the field from `F` to the side on which the second coordinate has the
sign of the step is in the second colour. -/
theorem IsCrossingChart.add_smul_mem (h : IsCrossingChart F S X B C φ) {q v : E3} {r M : ℝ}
    (hs : q + r • v ∈ φ.source) (hl : |φ (q + r • v) 1 - φ q 1| ≤ M * |r|)
    (hr : 0 < r * φ (q + r • v) 0) (hsign : 0 < r * φ q 1) (hsmall : M * |r| < |φ q 1|) :
    q + r • v ∈ C := by
  refine (h.mem_colour_iff _ hs).2 ?_
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsign with ⟨hr0, h1⟩ | ⟨hr0, h1⟩
  · rw [abs_of_pos h1] at hsmall
    exact mul_pos (pos_of_mul_pos_right hr hr0.le) (by linarith [(abs_le.1 hl).1])
  · rw [abs_of_neg h1] at hsmall
    exact mul_pos_of_neg_of_neg (by nlinarith) (by linarith [(abs_le.1 hl).2])

/-- The unit normal into the second colour is the field of the chart with the sign of the second
coordinate. -/
theorem IsCrossingChart.normal_eq_sign_smul (h : IsCrossingChart F S X B C φ)
    (hBC : Disjoint B C) {q v w : E3} {δ M : ℝ} (hδ : 0 < δ) (hv : ‖v‖ = 1)
    (hw : ∃ b : ℝ, w = b • v) (hw1 : ‖w‖ = 1)
    (hside : ∀ r : ℝ, |r| < δ → q + r • v ∈ φ.source ∧ |φ (q + r • v) 1 - φ q 1| ≤ M * |r| ∧
      (r ≠ 0 → 0 < r * φ (q + r • v) 0))
    (hq1 : φ q 1 ≠ 0) (hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q + ε • w ∈ C ∧ q - ε • w ∈ B) :
    w = Real.sign (φ q 1) • v := by
  obtain ⟨b, rfl⟩ := hw
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs] at hw1
  suffices 0 < b * φ q 1 by
    congr 1
    rcases lt_or_gt_of_ne hq1 with h1 | h1
    · rw [Real.sign_of_neg h1]
      rcases eq_or_eq_neg_of_abs_eq hw1 with rfl | rfl <;> linarith
    · rw [Real.sign_of_pos h1]
      rcases eq_or_eq_neg_of_abs_eq hw1 with rfl | rfl <;> linarith
  by_contra hle
  have hb : b ≠ 0 := fun h0 => by simp [h0] at hw1
  have hneg : b * φ q 1 < 0 := lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero hb hq1)
  obtain ⟨ε, ⟨⟨-, hB⟩, hεδ, hεM⟩, hε⟩ := ((hC.and (nhdsWithin_le_nhds ((gt_mem_nhds hδ).and
    ((continuous_const_mul M).tendsto' 0 0 (mul_zero M) |>.eventually
      (gt_mem_nhds (abs_pos.2 hq1)))))).and self_mem_nhdsWithin).exists
  have hε0 : (0 : ℝ) < ε := hε
  have habs : |-(ε * b)| = ε := by rw [abs_neg, abs_mul, abs_of_pos hε0, hw1, mul_one]
  obtain ⟨hs, hl, hr⟩ := hside (-(ε * b)) (by rw [habs]; exact hεδ)
  have hne : -(ε * b) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hε0.ne' hb)
  have hin := h.add_smul_mem hs hl (hr hne) (by nlinarith [mul_neg_of_pos_of_neg hε0 hneg])
    (by rw [habs]; exact hεM)
  rw [sub_eq_add_neg, smul_smul, ← neg_smul] at hB
  exact disjoint_left.1 hBC hB hin

/-- A periodic set of times that is finite in a period is the zero set of a smooth function with
simple zeros whose absolute value is periodic. -/
theorem exists_simple_zero_function {H : Set ℝ} (hH : ∀ t, t + 2 * Real.pi ∈ H ↔ t ∈ H)
    (hfin : (H ∩ Ico 0 (2 * Real.pi)).Finite) : ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧
      Function.Periodic (fun t => |P t|) (2 * Real.pi) ∧ (∀ t, P t = 0 ↔ t ∈ H) ∧
      ∀ τ ∈ H, ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt P a τ := by
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set T := hfin.toFinset with hTdef
  have hper : Function.Periodic (fun t => t ∈ H) (2 * Real.pi) := fun t => propext (hH t)
  have hmod : ∀ t, t ∈ H ↔ toIcoMod h2π 0 t ∈ H := fun t => by
    rw [← self_sub_toIcoDiv_zsmul h2π 0 t]
    exact Iff.of_eq (hper.sub_zsmul_eq _).symm
  have hT : ∀ τ, τ ∈ T ↔ τ ∈ H ∧ τ ∈ Ico 0 (2 * Real.pi) := fun τ => by simp [hTdef]
  have hmem : ∀ t ∈ H, toIcoMod h2π 0 t ∈ T :=
    fun t ht => (hT _).2 ⟨(hmod t).1 ht, by simpa using toIcoMod_mem_Ico h2π 0 t⟩
  have hsin : ∀ t, Real.sin ((t - toIcoMod h2π 0 t) / 2) = 0 := fun t =>
    Real.sin_eq_zero_iff.2 ⟨toIcoDiv h2π 0 t, by rw [self_sub_toIcoMod, zsmul_eq_mul]; ring⟩
  have hfac : ∀ s : Finset ℝ, ContDiff ℝ ∞ fun t => ∏ σ ∈ s, Real.sin ((t - σ) / 2) := fun s =>
    contDiff_prod fun σ _ =>
      Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)
  refine ⟨fun t => ∏ τ ∈ T, Real.sin ((t - τ) / 2), hfac T, fun t => ?_, fun t => ?_,
    fun τ hτ => ?_⟩
  · simp only [Finset.abs_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [show (t + 2 * Real.pi - τ) / 2 = (t - τ) / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]
  · rw [Finset.prod_eq_zero_iff]
    refine ⟨?_, fun ht => ⟨_, hmem t ht, hsin t⟩⟩
    rintro ⟨τ, hτ, h0⟩
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    rw [show t = τ + k * (2 * Real.pi) by linarith]
    exact (Iff.of_eq (hper.int_mul k τ)).2 ((hT τ).1 hτ).1
  · set τ' := toIcoMod h2π 0 τ
    have hs : Real.sin ((τ - τ') / 2) = 0 := hsin τ
    have hc0 : Real.cos ((τ - τ') / 2) ≠ 0 := fun h0 => by
      have := Real.sin_sq_add_cos_sq ((τ - τ') / 2)
      rw [hs, h0] at this
      norm_num at this
    have hR0 : ∏ σ ∈ T.erase τ', Real.sin ((τ - σ) / 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro σ hσ h0
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
      refine (Finset.mem_erase.1 hσ).1 (((toIcoMod_eq_iff h2π).2
        ⟨by simpa using ((hT σ).1 (Finset.mem_erase.1 hσ).2).2, k, ?_⟩).symm)
      rw [zsmul_eq_mul]
      linarith
    have hd := ((((hasDerivAt_id τ).sub_const τ').div_const 2).sin).mul
      ((hfac (T.erase τ')).differentiable (by simp) τ).hasDerivAt
    refine ⟨_, ?_, hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
    · simp only [id]
      rw [hs, zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero hc0 (by norm_num)) hR0
    · simp only [id, Pi.mul_apply]
      exact (Finset.mul_prod_erase T (fun σ => Real.sin ((t - σ) / 2)) (hmem τ hτ)).symm

/-- A smooth profile that is the identity near zero and one from one on. -/
theorem exists_profile : ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ r, r ≤ 1 / 2 → G r = r) ∧
    (∀ r, 1 ≤ r → G r = 1) ∧ ∀ r, 0 < r → 0 < G r ∧ G r ≤ 1 := by
  have hs : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * r - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun r => r * (1 - Real.smoothTransition (2 * r - 1)) + Real.smoothTransition (2 * r - 1),
    (contDiff_id.mul (contDiff_const.sub hs)).add hs, fun r hr => ?_, fun r hr => ?_,
    fun r hr => ?_⟩
  · simp [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * r - 1 ≤ 0)]
  · simp [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * r - 1)]
  · rcases le_or_gt 1 r with h1 | h1
    · simp [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * r - 1)]
    · have hχ := Real.smoothTransition.nonneg (2 * r - 1)
      have hχ' := Real.smoothTransition.le_one (2 * r - 1)
      constructor
      · nlinarith
      · nlinarith

/-- At a crossing the nudge is a smooth multiple of the field of the chart and moves the loop into
the second colour. -/
theorem IsCrossingChart.exists_nudge_near (h : IsCrossingChart F S X B C φ) (hBC : Disjoint B C)
    {nC : E3 → E3} (hn1 : ∀ q ∈ F \ S, ‖nC q‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, ⟪nC q, w⟫ = 0)
    (hn3 : ∀ K ⊆ F \ S, IsCompact K → ∃ δ > (0 : ℝ), ∀ q ∈ K, ∀ ε ∈ Ioo 0 δ,
      q + ε • nC q ∈ C ∧ q - ε • nC q ∈ B)
    {x : ℝ → E3} (hx : IsLoopIn F x) (hoff : ∀ t, x t ∉ X → x t ∈ F \ S) {τ : ℝ}
    (hτ : x τ ∈ X) (hq : x τ ∈ φ.source) (htr : deriv x τ ∉ tangentConeAt ℝ S (x τ))
    {P μ : ℝ → ℝ} {a c₀ : ℝ} (hP0 : P τ = 0) (ha : a ≠ 0) (hPd : HasDerivAt P a τ) (hc₀ : 0 < c₀)
    (hμ : ∀ᶠ t in 𝓝 τ, μ t = |P t| / c₀) :
    ∃ (g : E3 → E3) (s : ℝ), ContDiffOn ℝ ∞ g φ.source ∧
      (∀ᶠ t in 𝓝 τ, t ≠ τ → x t ∉ X ∧ μ t • nC (x t) = (s * P t) • g (x t)) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), τ), 0 < z.1 → x z.2 ∉ X → x z.2 + z.1 • (μ z.2 • nC (x z.2)) ∈ C := by
  obtain ⟨hne, hd⟩ := h.deriv_coord_ne_zero (hx.contDiff.differentiable (by simp) τ) hτ hq htr
  obtain ⟨g, M, δ, hδ, hM, hgs, hgev⟩ := h.exists_normal_sides hq
  set v := fderiv ℝ φ (x τ) (deriv x τ) 1
  have hall : ∀ᶠ t in 𝓝 τ, t ≠ τ → x t ∉ X ∧ φ (x t) 1 ≠ 0 ∧
      |v| / 2 * |t - τ| ≤ |φ (x t) 1| ∧ μ t = |P t| / c₀ ∧ |P t| ≤ 2 * |a| * |t - τ| ∧
      0 < a * v * (P t * φ (x t) 1) ∧ nC (x t) = Real.sign (φ (x t) 1) • g (x t) ∧
      ∀ r : ℝ, |r| < δ → x t + r • g (x t) ∈ φ.source ∧
        |φ (x t + r • g (x t)) 1 - φ (x t) 1| ≤ M * |r| ∧
        (r ≠ 0 → 0 < r * φ (x t + r • g (x t)) 0) := by
    filter_upwards [eventually_near_simple_zero hd ((h.mem_circles_iff _ hq).1 hτ).2 hne,
      eventually_near_simple_zero hPd hP0 ha, hμ,
      (hx.contDiff.continuous.continuousAt (x := τ)).eventually hgev]
      with t hv hP hμt ⟨hts, hg1, hgn, hside⟩ hne'
    obtain ⟨hv1, hv2, -⟩ := hv hne'
    obtain ⟨hP1', -, hP3⟩ := hP hne'
    have hφ1 : φ (x t) 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hv1; exact lt_irrefl _ hv1
    have htc : x t ∉ X := fun hmem => hφ1 ((h.mem_circles_iff _ hts).1 hmem).2
    have hside' : ∀ r : ℝ, |r| < δ → x t + r • g (x t) ∈ φ.source ∧
        |φ (x t + r • g (x t)) 1 - φ (x t) 1| ≤ M * |r| ∧
        (r ≠ 0 → 0 < r * φ (x t + r • g (x t)) 0) := fun r hr =>
      ⟨(hside r hr).1, (hside r hr).2.1, (hside r hr).2.2 (hx.mem t)⟩
    refine ⟨htc, hφ1, hv2, hμt, hP3, ?_, ?_, hside'⟩
    · refine pos_of_mul_pos_left (b := (t - τ) * (t - τ)) ?_ (mul_self_nonneg _)
      have := mul_pos hP1' hv1
      linarith
    · obtain ⟨δ', hδ', hC⟩ := hn3 {x t} (singleton_subset_iff.2 (hoff t htc)) isCompact_singleton
      refine h.normal_eq_sign_smul hBC hδ hg1 ((hgn (hx.mem t) _).1 (hn1 _ (hoff t htc)).2)
        (hn1 _ (hoff t htc)).1 hside' hφ1 ?_
      filter_upwards [Ioo_mem_nhdsGT hδ'] with ε hε
      exact hC _ rfl ε hε
  refine ⟨g, Real.sign (a * v) / c₀, hgs, ?_, ?_⟩
  · filter_upwards [hall] with t ht hne'
    obtain ⟨htc, hφ1, -, hμt, -, hprod, hnC, -⟩ := ht hne'
    refine ⟨htc, ?_⟩
    rw [hμt, hnC, smul_smul]
    congr 1
    have key : Real.sign (φ (x t) 1) * |P t| = Real.sign (a * v) * P t := by
      have hP0' : P t ≠ 0 := fun h0 => by rw [h0, zero_mul, mul_zero] at hprod; exact hprod.false
      rcases lt_or_gt_of_ne hφ1 with h1 | h1 <;> rcases lt_or_gt_of_ne hP0' with h2 | h2
      · rw [Real.sign_of_neg h1, abs_of_neg h2,
          Real.sign_of_pos (pos_of_mul_pos_left hprod (mul_pos_of_neg_of_neg h2 h1).le)]
        ring
      · rw [Real.sign_of_neg h1, abs_of_pos h2,
          Real.sign_of_neg (by nlinarith [mul_neg_of_pos_of_neg h2 h1])]
      · rw [Real.sign_of_pos h1, abs_of_neg h2,
          Real.sign_of_neg (by nlinarith [mul_neg_of_neg_of_pos h2 h1])]
        ring
      · rw [Real.sign_of_pos h1, abs_of_pos h2,
          Real.sign_of_pos (pos_of_mul_pos_left hprod (mul_pos h2 h1).le)]
    field_simp
    linarith
  · have hδev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * (2 * |a|) / c₀ * 1 < δ ∧
        M * (ε * (2 * |a|) / c₀) < |v| / 2 :=
      ((((continuous_id.mul continuous_const).div_const c₀).mul continuous_const).tendsto' 0 0
        (by simp) |>.eventually (gt_mem_nhds hδ)).and
        ((continuous_const.mul ((continuous_id.mul continuous_const).div_const c₀)).tendsto' 0 0
          (by simp) |>.eventually (gt_mem_nhds (by positivity)))
    filter_upwards [(continuousAt_fst (p := ((0 : ℝ), τ))).eventually hδev,
      (continuousAt_snd (p := ((0 : ℝ), τ))).eventually hall,
      (continuousAt_snd (p := ((0 : ℝ), τ))).eventually (Metric.ball_mem_nhds τ one_pos)]
      with ⟨ε, t⟩ ⟨hεδ, hεM⟩ ht hdist hε htc
    dsimp only at *
    have hne' : t ≠ τ := fun e => htc (e ▸ hτ)
    obtain ⟨-, hφ1, hv2, hμt, hP3, hprod, hnC, hside⟩ := ht hne'
    have hd1 : |t - τ| ≤ 1 := le_of_lt hdist
    have hP0' : P t ≠ 0 := fun h0 => by rw [h0, zero_mul, mul_zero] at hprod; exact hprod.false
    have hμ0 : 0 < μ t := hμt ▸ div_pos (abs_pos.2 hP0') hc₀
    set r := ε * μ t * Real.sign (φ (x t) 1) with hr
    have hsr : 0 < r * φ (x t) 1 ∧ |r| = ε * μ t := by
      rcases lt_or_gt_of_ne hφ1 with h1 | h1
      · rw [hr, Real.sign_of_neg h1, mul_neg_one, abs_neg, abs_of_pos (mul_pos hε hμ0)]
        exact ⟨mul_pos_of_neg_of_neg (by linarith [mul_pos hε hμ0]) h1, rfl⟩
      · rw [hr, Real.sign_of_pos h1, mul_one, abs_of_pos (mul_pos hε hμ0)]
        exact ⟨mul_pos (mul_pos hε hμ0) h1, rfl⟩
    have hb : |r| ≤ ε * (2 * |a|) / c₀ * |t - τ| := by
      rw [hsr.2, hμt, mul_div_assoc', div_mul_eq_mul_div,
        show ε * (2 * |a|) * |t - τ| = ε * (2 * |a| * |t - τ|) by ring]
      gcongr
    obtain ⟨hs, hl, hr'⟩ := hside r (lt_of_le_of_lt (hb.trans (by gcongr)) hεδ)
    rw [hnC, smul_smul, smul_smul, ← hr]
    refine h.add_smul_mem hs hl (hr' fun h0 => ?_) hsr.1 ?_
    · rw [h0, zero_mul] at hsr
      exact hsr.1.false
    · calc M * |r| ≤ M * (ε * (2 * |a|) / c₀) * |t - τ| := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hM
        _ < |v| / 2 * |t - τ| := mul_lt_mul_of_pos_right hεM (abs_pos.2 (sub_ne_zero.2 hne'))
        _ ≤ |φ (x t) 1| := hv2

/-- The times at which a transversal loop is on the circles are finitely many in a period. -/
theorem IsCrossedPair.finite_hits (h : IsCrossedPair L c F S) (hc : IsColouring F S B C)
    {x : ℝ → E3} (hx : IsLoopIn F x)
    (htr : ∀ t, x t ∈ c.carrier → deriv x t ∉ tangentConeAt ℝ S (x t)) (a b : ℝ) :
    {t ∈ Icc a b | x t ∈ c.carrier}.Finite := by
  have hK : IsCompact {t ∈ Icc a b | x t ∈ c.carrier} :=
    isCompact_Icc.inter_right (c.isClosed_carrier.preimage hx.contDiff.continuous)
  refine hK.finite (isDiscrete_iff_discreteTopology.2 ?_)
  refine discreteTopology_subtype_iff.2 fun τ hτ => ?_
  obtain ⟨φ, hφ, hq, -⟩ := h.exists_isCrossingChart hc hτ.2 univ_mem
  obtain ⟨hne, hd⟩ := hφ.deriv_coord_ne_zero (hx.contDiff.differentiable (by simp) τ) hτ.2
    hq (htr τ hτ.2)
  rw [inf_principal_eq_bot]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_near_simple_zero hd
    ((hφ.mem_circles_iff _ hq).1 hτ.2).2 hne), nhdsWithin_le_nhds
      (hx.contDiff.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq))]
    with t ht hs hts hmem
  have h1 := (hs ht).1
  rw [((hφ.mem_circles_iff _ hts).1 hmem.2).2, mul_zero] at h1
  exact lt_irrefl _ h1

/-- **Nudging into a colour.** -/
theorem IsCrossedPair.exists_nudge (h : IsCrossedPair L c F S) (hc : IsColouring F S B C)
    {nC : E3 → E3} (hn1 : ∀ q ∈ F \ S, ‖nC q‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, ⟪nC q, w⟫ = 0)
    (hn2 : ∀ p ∈ F \ S, ∃ (U : Set E3) (g : E3 → E3), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ q ∈ U ∩ (F \ S), nC q = g q)
    (hn3 : ∀ K ⊆ F \ S, IsCompact K → ∃ δ > (0 : ℝ), ∀ q ∈ K, ∀ ε ∈ Ioo 0 δ,
      q + ε • nC q ∈ C ∧ q - ε • nC q ∈ B)
    {x : ℝ → E3} (hx : IsLoopIn F x) (hxL : ∀ t, x t ∉ L.carrier)
    (htr : ∀ t, x t ∈ c.carrier → deriv x t ∉ tangentConeAt ℝ S (x t))
    {Q : Set E3} (hQ : IsClosed Q) (hQc : ∀ t, x t ∈ Q → x t ∉ c.carrier) :
    ∃ N : ℝ → E3, ContDiff ℝ ∞ N ∧ Function.Periodic N (2 * Real.pi) ∧
      (∀ t, ∀ w ∈ tangentConeAt ℝ F (x t), ⟪N t, w⟫ = 0) ∧
      (∀ t, x t ∈ c.carrier → N t = 0) ∧ (∀ t, x t ∈ Q → N t = nC (x t)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, x t ∉ c.carrier → x t + ε • N t ∈ C := by
  classical
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hxc := hx.contDiff.continuous
  have hoff : ∀ t, x t ∉ c.carrier → x t ∈ F \ S := fun t ht =>
    ⟨hx.mem t, fun hS => ((h.inter_eq ▸ (⟨hx.mem t, hS⟩ : x t ∈ F ∩ S) :
      x t ∈ L.carrier ∪ c.carrier)).elim (hxL t) ht⟩
  obtain ⟨P, hPs, hPp, hP0, hP1⟩ := exists_simple_zero_function
    (H := {t | x t ∈ c.carrier}) (fun t => by simp [hx.periodic t])
    ((h.finite_hits hc hx htr 0 (2 * Real.pi)).subset
      fun t ht => ⟨Ico_subset_Icc_self ht.2, ht.1⟩)
  obtain ⟨G, hGs, hGhalf, hGone, hGmem⟩ := exists_profile
  obtain ⟨c₀, hc₀, hc₀Q⟩ := (isCompact_Icc.inter_right (hQ.preimage hxc) :
      IsCompact (Icc 0 (2 * Real.pi) ∩ x ⁻¹' Q)).exists_forall_le' hPs.continuous.abs.continuousOn
    (a := 0) fun t ht => abs_pos.2 fun h0 => hQc t ht.2 ((hP0 t).1 h0)
  set μ : ℝ → ℝ := fun t => G (|P t| / c₀) with hμ
  set N : ℝ → E3 := fun t => if x t ∈ c.carrier then 0 else μ t • nC (x t) with hN
  have hμp : Function.Periodic μ (2 * Real.pi) := fun t => by
    simp only [hμ]; rw [show |P (t + 2 * Real.pi)| = |P t| from hPp t]
  have hNp : Function.Periodic N (2 * Real.pi) := fun t => by
    simp only [hN, hx.periodic t, hμp t]
  have hμmem : ∀ t, x t ∉ c.carrier → 0 < μ t ∧ μ t ≤ 1 := fun t ht =>
    hGmem _ (div_pos (abs_pos.2 fun h0 => ht ((hP0 t).1 h0)) hc₀)
  have hnear : ∀ τ, x τ ∈ c.carrier → ∃ (g : E3 → E3) (U : Set E3) (s : ℝ), IsOpen U ∧ x τ ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ (∀ᶠ t in 𝓝 τ, N t = (s * P t) • g (x t)) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), τ), 0 < z.1 → x z.2 ∉ c.carrier → x z.2 + z.1 • N z.2 ∈ C := by
    intro τ hτ
    obtain ⟨φ, hφ, hq, -⟩ := h.exists_isCrossingChart hc hτ univ_mem
    obtain ⟨a, ha, hPd⟩ := hP1 τ hτ
    have hμ' : ∀ᶠ t in 𝓝 τ, μ t = |P t| / c₀ :=
      ((hPs.continuous.abs.continuousAt (x := τ)).eventually (gt_mem_nhds
        (by rw [(hP0 τ).2 hτ, abs_zero]; positivity : |P τ| < c₀ / 2))).mono
          fun t ht => hGhalf _ (by rw [div_le_iff₀ hc₀]; linarith)
    obtain ⟨g, s, hgs, he, hC⟩ := hφ.exists_nudge_near hc.disjoint hn1 hn3 hx hoff hτ hq
      (htr τ hτ) ((hP0 τ).2 hτ) ha hPd hc₀ hμ'
    refine ⟨g, φ.source, s, φ.open_source, hq, hgs, ?_, ?_⟩
    · filter_upwards [he] with t ht
      rcases eq_or_ne t τ with rfl | hne
      · simp [hN, hτ, (hP0 t).2 hτ]
      · simp only [hN, if_neg (ht hne).1, (ht hne).2]
    · filter_upwards [hC] with z hz hε htc
      simpa only [hN, if_neg htc] using hz hε htc
  refine ⟨N, contDiff_iff_contDiffAt.2 fun τ => ?_, hNp, fun t w hw => ?_,
    fun t ht => by simp [hN, ht], fun t ht => ?_, ?_⟩
  · by_cases hτ : x τ ∈ c.carrier
    · obtain ⟨g, U, s, hU, hτU, hg, he, -⟩ := hnear τ hτ
      exact ((contDiffAt_const.mul hPs.contDiffAt).smul
        ((hg.contDiffAt (hU.mem_nhds hτU)).comp τ hx.contDiff.contDiffAt)).congr_of_eventuallyEq he
    · obtain ⟨U, g, hU, hτU, hg, he⟩ := hn2 _ (hoff τ hτ)
      refine ((hGs.contDiffAt.comp τ
        (((contDiffAt_abs fun h0 => hτ ((hP0 τ).1 h0)).comp τ hPs.contDiffAt).div_const c₀)).smul
          ((hg.contDiffAt (hU.mem_nhds hτU)).comp τ hx.contDiff.contDiffAt)).congr_of_eventuallyEq
            ?_
      filter_upwards [hxc.continuousAt.preimage_mem_nhds (hU.mem_nhds hτU),
        hxc.continuousAt.preimage_mem_nhds (c.isClosed_carrier.isOpen_compl.mem_nhds hτ)]
        with t ht htc
      simp only [hN, if_neg (show x t ∉ c.carrier from htc), Pi.smul_apply', Function.comp_apply,
        hμ,
        he (x t) ⟨ht, hoff t htc⟩]
  · by_cases ht : x t ∈ c.carrier
    · simp [hN, ht]
    · simp only [hN, if_neg ht, real_inner_smul_left, (hn1 _ (hoff t ht)).2 w hw, mul_zero]
  · simp only [hN, if_neg (hQc t ht)]
    suffices μ t = 1 by rw [this, one_smul]
    obtain ⟨s, hs, he⟩ := (show Function.Periodic (fun t => (x t, |P t|)) (2 * Real.pi) from
      fun t => Prod.ext (hx.periodic t) (hPp t)).exists_mem_Ico₀ h2π t
    simp only [Prod.mk.injEq] at he
    refine hGone _ ((one_le_div₀ hc₀).2 ?_)
    rw [he.2]
    exact hc₀Q s ⟨Ico_subset_Icc_self hs, show x s ∈ Q from he.1 ▸ ht⟩
  · have hK : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (2 * Real.pi),
        0 < ε → x t ∉ c.carrier → x t + ε • N t ∈ C := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
      by_cases hτ : x τ ∈ c.carrier
      · obtain ⟨g, U, s, -, -, -, -, he⟩ := hnear τ hτ
        exact he
      · obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
          (hxc.continuousAt.preimage_mem_nhds (c.isClosed_carrier.isOpen_compl.mem_nhds hτ))
        obtain ⟨δ, hδ, hC⟩ := hn3 (x '' closedBall τ r)
          (image_subset_iff.2 fun t ht => hoff t (hball ht)) ((isCompact_closedBall _ _).image hxc)
        filter_upwards [(continuousAt_fst (p := ((0 : ℝ), τ))).eventually (gt_mem_nhds hδ),
          (continuousAt_snd (p := ((0 : ℝ), τ))).eventually (closedBall_mem_nhds τ hr)]
          with ⟨ε, t⟩ hεδ ht hε htc
        obtain ⟨hμ0, hμ1⟩ := hμmem t htc
        simp only [hN, if_neg htc, smul_smul]
        exact (hC _ ⟨t, ht, rfl⟩ _ ⟨mul_pos hε hμ0, lt_of_le_of_lt (by nlinarith) hεδ⟩).1
    filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with ε hε hε0 t
    obtain ⟨s, hs, he⟩ := (show Function.Periodic (fun t => (x t, N t)) (2 * Real.pi) from
      fun t => by simp only [hx.periodic t, hNp t]).exists_mem_Ico₀ h2π t
    simp only [Prod.mk.injEq] at he
    rw [he.1, he.2]
    exact hε s (Ico_subset_Icc_self hs) hε0

end Knot.GordonLitherland
