import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EndCoordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Tangency
/-
Holomorphic discs near their positive puncture at infinity: points with the same unit covector.
-/

/-!
# Discs near the cylinder at infinity

Near infinity the coordinate of the cylinder over the chord is a coordinate on the disc. If there
all points of a strip have the unit covector of some other point, these other points are near
infinity too and have a coordinate that differs by a constant. Going on in this way one comes to
infinity, so the unit covectors of all points of the strip are on the line of the chord.

## Main definitions

* `KnotContact.LinkDisc.coordinate`: the coordinate of the cylinder.
* `KnotContact.LinkDisc.IsNearCylinder`: estimates near infinity.

## Main results

* `KnotContact.LinkDisc.exists_isNearCylinder`: every disc satisfies such estimates.
* `KnotContact.LinkDisc.IsNearCylinder.exists_eq_reebFlow`: strips over other points.
-/

open Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

namespace LinkDisc

/-- The coordinate of the cylinder over the chord at infinity, on the strip. -/
def coordinate (D : LinkDisc K p J) (w : ℂ) : ℂ :=
  cylinderCoordinate D.top.start D.top.length (D.toFun (Complex.exp w))

/-- From `R` on the disc is near the cylinder over its chord at infinity. -/
structure IsNearCylinder (D : LinkDisc K p J) (b C δ R : ℝ) : Prop where
  pos : 0 < δ
  norm_coordinate : ∀ w ∈ endStrip, R ≤ w.re →
    ‖D.coordinate w - w - b‖ ≤ C * Real.exp (-δ * w.re)
  norm_fst : ∀ w ∈ endStrip, R ≤ w.re → ‖(unitCovector (D.toFun (Complex.exp w))).1 -
    (D.top.start.1 + (w.im / Real.pi * D.top.length) • D.top.start.2)‖ ≤ C * Real.exp (-δ * w.re)
  norm_snd : ∀ w ∈ endStrip, R ≤ w.re → ‖(unitCovector (D.toFun (Complex.exp w))).2 -
    D.top.start.2‖ ≤ C * Real.exp (-δ * w.re)
  norm_sub : ∀ w ∈ endStrip, R ≤ w.re → ∀ w' ∈ endStrip, R ≤ w'.re →
    ‖D.coordinate w - D.coordinate w' - (w - w')‖ ≤ 1 / 2 * ‖w - w'‖

theorem exists_isNearCylinder (D : LinkDisc K p J) : ∃ b C δ R : ℝ, D.IsNearCylinder b C δ R := by
  have hu : ContDiffOn ℝ ∞ D.toFun {z | 0 ≤ z.im ∧ 1 + ∑ i, |D.puncture i| ≤ ‖z‖} :=
    D.contDiffOn.mono fun z hz => ⟨hz.1, fun i hi => by
      have h1 := hz.2
      rw [hi, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [Finset.single_le_sum (f := fun i => |D.puncture i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)]⟩
  obtain ⟨b, C, δ, R, hδ, h⟩ := exists_cylinderCoordinate D.top.norm_start D.top.length_pos hu
    D.asymptotic_top
  exact ⟨b, C, δ, R, hδ, fun w hw hR => (h w hw hR).2.1, fun w hw hR => (h w hw hR).2.2.1,
    fun w hw hR => (h w hw hR).2.2.2.1, fun w hw hR => (h w hw hR).2.2.2.2⟩

namespace IsNearCylinder

variable {D : LinkDisc K p J} {b C δ R : ℝ} (h : D.IsNearCylinder b C δ R)

include h

theorem tendsto_bound {l : Filter ℂ} (hl : Tendsto Complex.re l atTop) :
    Tendsto (fun w : ℂ => C * Real.exp (-δ * w.re)) l (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (hl.const_mul_atTop_of_neg (neg_lt_zero.2 h.pos))).const_mul C

/-- Towards infinity the unit covectors tend to points of the chord. -/
theorem tendsto_unitCovector {l : Filter ℂ} (hl : Tendsto Complex.re l atTop)
    (hs : ∀ᶠ w in l, w ∈ endStrip) {t : ℝ} (ht : Tendsto Complex.im l (𝓝 t)) :
    Tendsto (fun w => unitCovector (D.toFun (Complex.exp w))) l
      (𝓝 (reebFlow (t / Real.pi * D.top.length) D.top.start)) := by
  have hR := hs.and (hl.eventually_ge_atTop R)
  have h1 := squeeze_zero_norm' (hR.mono fun w hw => h.norm_fst w hw.1 hw.2) (h.tendsto_bound hl)
  have h2 := squeeze_zero_norm' (hR.mono fun w hw => h.norm_snd w hw.1 hw.2) (h.tendsto_bound hl)
  have h3 := h1.add (((ht.div_const Real.pi).mul_const D.top.length).smul_const
    D.top.start.2 |>.const_add D.top.start.1)
  have h4 := h2.add_const D.top.start.2
  simp only [sub_add_cancel, zero_add] at h3 h4
  exact h3.prodMk_nhds h4

/-- Towards infinity the covectors grow. -/
theorem tendsto_norm {l : Filter ℂ} (hl : Tendsto Complex.re l atTop)
    (hs : ∀ᶠ w in l, w ∈ endStrip) :
    Tendsto (fun w => ‖(D.toFun (Complex.exp w)).2‖) l atTop := by
  have hR := hs.and (hl.eventually_ge_atTop R)
  have h1 := squeeze_zero_norm' (hR.mono fun w hw => h.norm_coordinate w hw.1 hw.2)
    (h.tendsto_bound hl)
  have h2 := ((Complex.continuous_re.tendsto _).comp h1).add_atTop
    (tendsto_atTop_add_const_right l b hl)
  have hT : 0 < D.top.length / Real.pi := div_pos D.top.length_pos Real.pi_pos
  refine tendsto_atTop_mono (fun w => ?_) (h2.const_mul_atTop hT)
  have h3 : (D.coordinate w).re =
      Real.pi / D.top.length * Real.log ‖(D.toFun (Complex.exp w)).2‖ := by
    simp [coordinate, cylinderCoordinate]
  have h4 : D.top.length / Real.pi * (Real.pi / D.top.length) = 1 := by
    have := D.top.length_pos.ne'
    have := Real.pi_ne_zero
    field_simp
  have h5 : (D.coordinate w - w - b).re + (w.re + b) = (D.coordinate w).re := by simp
  rw [Function.comp_apply, h5, h3, ← mul_assoc, h4, one_mul]
  exact Real.log_le_self (norm_nonneg _)

/-- Far out a point of the disc over another one is near infinity. -/
theorem tendsto_partner (hD : D.IsDifferentialShape ∨ D.IsProductShape) {l : Ultrafilter ℂ}
    (hl : Tendsto Complex.re l atTop) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi)
    (ht' : Tendsto Complex.im l (𝓝 t)) {c : ℝ} (hc : 0 < c) {φ : ℂ → ℂ}
    (hφ : ∀ᶠ w in l, φ w ∈ puncturedHalf D.puncture ∧
      D.toFun (φ w) = scaleFibre c (D.toFun (Complex.exp w))) :
    Tendsto φ l (cobounded ℂ) := by
  have hs : ∀ᶠ w in l, w ∈ endStrip :=
    (ht'.eventually (Ioo_mem_nhds ht.1 ht.2)).mono fun w hw => ⟨hw.1.le, hw.2.le⟩
  have h1 : Tendsto (fun w => ‖(D.toFun (φ w)).2‖) l atTop :=
    ((h.tendsto_norm hl hs).const_mul_atTop hc).congr' (hφ.mono fun w hw => by
      beta_reduce
      rw [hw.2, scaleFibre, norm_smul, Real.norm_of_nonneg hc.le])
  have h2 : Tendsto (fun w => unitCovector (D.toFun (φ w))) l
      (𝓝 (reebFlow (t / Real.pi * D.top.length) D.top.start)) :=
    (h.tendsto_unitCovector hl hs ht').congr' (hφ.mono fun w hw => by
      beta_reduce
      rw [hw.2, unitCovector_scaleFibre hc])
  rcases D.exists_limit (l.map φ) (hφ.mono fun w hw => hw.1) with
    ⟨z, -, -, h3⟩ | ⟨i, ⟨y, hy, h3⟩, h4⟩ | ⟨h3, -⟩
  · exact absurd h1 (not_tendsto_atTop_of_tendsto_nhds (((continuous_snd.tendsto _).comp h3).norm))
  · exfalso
    have hi : D.isPositive i = true := by
      by_contra hi
      rw [if_neg hi] at h4
      exact not_tendsto_atTop_of_tendsto_nhds h4 h1
    rcases hD with hD | ⟨hD1, h0, -, hD2, hD3⟩
    · simp [hD i] at hi
    have hi' : i = ⟨D.arity - 1, by omega⟩ := by
      by_contra hne
      have := hD3 i (by
        have := i.2
        have : (i : ℕ) ≠ D.arity - 1 := fun h => hne (Fin.ext h)
        omega)
      simp [this] at hi
    rw [← hi'] at hD2
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨h5, h6⟩ : (D.chord i).start.1 + s • (D.chord i).start.2 =
      D.top.start.1 + (t / Real.pi * D.top.length) • D.top.start.2 ∧
      (D.chord i).start.2 = D.top.start.2 := Prod.ext_iff.1 (tendsto_nhds_unique h3 h2)
    have h7 : (D.chord i).start.1 + (D.chord i).length • (D.chord i).start.2 = p := hD2.2.1
    have h8 : D.top.start.1 = p := hD1.1.1
    have h9 := D.top.norm_start
    have h10 := congrArg (fun v => ⟪v, D.top.start.2⟫) h5
    have h11 := congrArg (fun v => ⟪v, D.top.start.2⟫) h7
    simp only [h6, h8, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h9]
      at h10 h11
    have h12 : 0 < t / Real.pi * D.top.length :=
      mul_pos (div_pos ht.1 Real.pi_pos) D.top.length_pos
    linarith [hs.2]
  · exact h3

/-- Far out every point over another one is far out. -/
theorem exists_partner (hD : D.IsDifferentialShape ∨ D.IsProductShape) {h₀ r : ℝ} (h1 : r < h₀)
    (h2 : h₀ + r < Real.pi) {c : ℝ} (hc : 0 < c)
    (hp : ∀ w : ℂ, |w.im - h₀| < r → R < w.re → ∃ z' : ℂ, 0 < z'.im ∧ z' ≠ Complex.exp w ∧
      D.toFun z' = scaleFibre c (D.toFun (Complex.exp w))) :
    ∃ R₁, ∀ w : ℂ, |w.im - h₀| < r → R₁ < w.re → ∃ w' ∈ endStrip, R ≤ w'.re ∧ w' ≠ w ∧
      D.toFun (Complex.exp w') = scaleFibre c (D.toFun (Complex.exp w)) := by
  by_contra! hcon
  choose! φ hφ1 hφ2 hφ3 using hp
  set A : Set ℂ := {w | |w.im - h₀| < r ∧ ∀ w' ∈ endStrip, R ≤ w'.re → w' ≠ w →
    D.toFun (Complex.exp w') ≠ scaleFibre c (D.toFun (Complex.exp w))} with hA
  have hbot : (comap Complex.re atTop ⊓ 𝓟 A).NeBot := inf_principal_neBot_iff.2 fun U hU => by
    obtain ⟨a, -, ha⟩ := (atTop_basis.comap Complex.re).mem_iff.1 hU
    obtain ⟨w, hw1, hw2, hw3⟩ := hcon a
    exact ⟨w, ha hw2.le, hw1, hw3⟩
  set l := @Ultrafilter.of _ _ hbot
  have hl := @Ultrafilter.of_le _ _ hbot
  have hre : Tendsto Complex.re l atTop := tendsto_iff_comap.2 (hl.trans inf_le_left)
  have hlA : ∀ᶠ w in l, w ∈ A := le_principal_iff.1 (hl.trans inf_le_right)
  obtain ⟨t, ht, hlim⟩ := (isCompact_Icc (a := h₀ - r) (b := h₀ + r)).ultrafilter_le_nhds
    (l.map Complex.im) (le_principal_iff.2 (mem_map.2 (mem_of_superset hlA fun w hw => by
      have := abs_lt.1 hw.1
      constructor <;> linarith)))
  have hφ : ∀ᶠ w in l, 0 < (φ w).im ∧ φ w ≠ Complex.exp w ∧
      D.toFun (φ w) = scaleFibre c (D.toFun (Complex.exp w)) := by
    filter_upwards [hlA, hre.eventually_gt_atTop R] with w hw hw'
    exact ⟨hφ1 w hw.1 hw', hφ2 w hw.1 hw', hφ3 w hw.1 hw'⟩
  have hinf := h.tendsto_partner hD hre ⟨by linarith [ht.1], by linarith [ht.2]⟩ hlim hc
    (hφ.mono fun w hw => ⟨D.mem_puncturedHalf hw.1, hw.2.2⟩)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp hinf)
  obtain ⟨w, hw, hwA, hwR⟩ := (hφ.and (hlA.and (hlog.eventually_ge_atTop R))).exists
  have h0 : φ w ≠ 0 := fun h0 => by simp [h0] at hw
  have hexp := Complex.exp_log h0
  refine hwA.2 (Complex.log (φ w)) ⟨?_, Complex.log_im_le_pi _⟩ (by rwa [Complex.log_re]) ?_ ?_
  · rw [Complex.log_im, Complex.arg_nonneg_iff]
    exact hw.1.le
  · rintro h3
    exact hw.2.1 (by rw [← hexp, h3])
  · rw [hexp, hw.2.2]

omit h in
theorem coordinate_eq_add {w w' : ℂ} {c : ℝ} (hc : 0 < c) (hw : (D.toFun (Complex.exp w)).2 ≠ 0)
    (hww : D.toFun (Complex.exp w') = scaleFibre c (D.toFun (Complex.exp w))) :
    D.coordinate w' = D.coordinate w + (Real.pi / D.top.length * Real.log c : ℝ) := by
  rw [coordinate, hww, coordinate, cylinderCoordinate, cylinderCoordinate, scaleFibre, norm_smul,
    Real.norm_of_nonneg hc.le, Real.log_mul hc.ne' (norm_ne_zero_iff.2 hw)]
  push_cast
  ring

theorem exists_bound {ε : ℝ} (hε : 0 < ε) : ∃ R₂ ≥ R, ∀ x > R₂, C * Real.exp (-δ * x) < ε := by
  have h1 : Tendsto (fun x : ℝ => C * Real.exp (-δ * x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 h.pos))).const_mul C
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  exact ⟨max R a, le_max_left _ _, fun x hx => ha x ((le_max_right _ _).trans hx.le)⟩

/-- Far out points with larger coordinates are farther. -/
theorem re_add_le {w w' : ℂ} (hw : w ∈ endStrip) (hR : R ≤ w.re) (hw' : w' ∈ endStrip)
    (hR' : R ≤ w'.re) {κ : ℝ} (hκ : 0 < κ) (hww : D.coordinate w' = D.coordinate w + κ) :
    w.re + κ / 2 ≤ w'.re := by
  have h1 := h.norm_sub w' hw' hR' w hw hR
  rw [hww, add_sub_cancel_left] at h1
  have h2 : ‖(κ : ℂ) - (w' - w)‖ ^ 2 ≤ (1 / 2 * ‖w' - w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h2
  nlinarith [sq_nonneg (w'.re - w.re), sq_nonneg (w'.im - w.im)]

/-- Far out every coordinate is taken. -/
theorem exists_coordinate_eq {h₀ r : ℝ} (hr : 0 < r) (h1 : r < h₀) (h2 : h₀ + r < Real.pi) {κ : ℝ}
    (hκ : 0 < κ) (R₁ : ℝ) : ∃ R₂, ∀ w : ℂ, |w.im - h₀| < r / 2 → R₂ < w.re →
      ∃ w' : ℂ, |w'.im - h₀| < r ∧ max R R₁ < w'.re ∧ D.coordinate w' = D.coordinate w + κ := by
  obtain ⟨R₃, hR₃, hb⟩ := h.exists_bound (ε := r / 16) (by positivity)
  refine ⟨max R₃ (max R R₁ + r / 4), fun w hw hwR => ?_⟩
  have hw3 : R₃ < w.re := (le_max_left _ _).trans_lt hwR
  have hw4 : max R R₁ + r / 4 < w.re := (le_max_right _ _).trans_lt hwR
  have hws := abs_lt.1 hw
  have hball : ∀ z ∈ Metric.closedBall (w + κ) (r / 4), |z.im - h₀| < r ∧ max R R₁ < z.re := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h3 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz)
    have h4 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re] at h3 h4
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hstrip : ∀ z : ℂ, |z.im - h₀| < r → z ∈ endStrip := fun z hz => by
    have := abs_lt.1 hz
    constructor <;> linarith
  have happrox : ApproximatesLinearOn D.coordinate (ContinuousLinearMap.id ℝ ℂ)
      (Metric.closedBall (w + κ) (r / 4)) (1 / 2) := fun x hx y hy => by
    simpa using h.norm_sub x (hstrip x (hball x hx).1) ((le_max_left _ _).trans (hball x hx).2.le)
      y (hstrip y (hball y hy).1) ((le_max_left _ _).trans (hball y hy).2.le)
  have hval : D.coordinate w + κ ∈ Metric.closedBall (D.coordinate (w + κ))
      ((((1 : NNReal) : ℝ)⁻¹ - ((1 / 2 : NNReal) : ℝ)) * (r / 4)) := by
    have hc := hball (w + κ) (Metric.mem_closedBall_self (by positivity))
    have h3 := h.norm_coordinate w (hstrip w (by linarith)) (hR₃.le.trans hw3.le)
    have h4 := h.norm_coordinate (w + κ) (hstrip _ hc.1) ((le_max_left _ _).trans hc.2.le)
    have h5 := hb w.re hw3
    have h6 := hb (w + κ : ℂ).re (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h7 : D.coordinate w + κ - D.coordinate (w + κ) =
        (D.coordinate w - w - b) - (D.coordinate (w + κ) - (w + κ) - b) := by ring
    rw [h7]
    refine (norm_sub_le _ _).trans ?_
    norm_num
    linarith
  obtain ⟨w', hw', hww⟩ := happrox.surjOn_closedBall_of_nonlinearRightInverse
    ⟨id, 1, by simp, by simp⟩ (by positivity : (0 : ℝ) ≤ r / 4) subset_rfl hval
  exact ⟨w', (hball w' hw').1, (hball w' hw').2, hww⟩

theorem eq_of_coordinate_eq {w w' : ℂ} (hw : w ∈ endStrip) (hR : R ≤ w.re) (hw' : w' ∈ endStrip)
    (hR' : R ≤ w'.re) (hww : D.coordinate w' = D.coordinate w) : w' = w := by
  have h1 := h.norm_sub w' hw' hR' w hw hR
  rw [hww, sub_self, zero_sub, norm_neg] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (w' - w)]))

/-- Far out the unit covector of a point is also that of a point that is farther. -/
theorem exists_next (hD : D.IsDifferentialShape ∨ D.IsProductShape) {h₀ r : ℝ} (hr : 0 < r)
    (h1 : r < h₀) (h2 : h₀ + r < Real.pi) {c : ℝ} (hc : 0 < c)
    (hp : ∀ w : ℂ, |w.im - h₀| < r → R < w.re → ∃ z' : ℂ, 0 < z'.im ∧ z' ≠ Complex.exp w ∧
      D.toFun z' = scaleFibre c (D.toFun (Complex.exp w))) :
    ∃ κ > (0 : ℝ), ∃ R₂ ≥ R, ∀ w : ℂ, |w.im - h₀| < r / 2 → R₂ < w.re → ∃ w' ∈ endStrip,
      w.re + κ / 2 ≤ w'.re ∧ D.coordinate w' = D.coordinate w + κ ∧
        unitCovector (D.toFun (Complex.exp w')) = unitCovector (D.toFun (Complex.exp w)) := by
  obtain ⟨R₁, hR₁⟩ := h.exists_partner hD h1 h2 hc hp
  have hstrip : ∀ w : ℂ, |w.im - h₀| < r → w ∈ endStrip := fun w hw => by
    have := abs_lt.1 hw
    constructor <;> linarith
  have h0 : ∀ w : ℂ, |w.im - h₀| < r → (D.toFun (Complex.exp w)).2 ≠ 0 := fun w hw =>
    D.fibre_ne_zero _ (D.mem_puncturedHalf (by
      have := abs_lt.1 hw
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))))
  have hT : 0 < Real.pi / D.top.length := div_pos Real.pi_pos D.top.length_pos
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · have hκ : 0 < -(Real.pi / D.top.length * Real.log c) :=
      neg_pos.2 (mul_neg_of_pos_of_neg hT (Real.log_neg hc hc1))
    obtain ⟨R₂, hR₂⟩ := h.exists_coordinate_eq hr h1 h2 hκ R₁
    refine ⟨_, hκ, max R R₂, le_max_left _ _, fun w hw hwR => ?_⟩
    obtain ⟨w₁, h3, h4, h5⟩ := hR₂ w hw ((le_max_right _ _).trans_lt hwR)
    obtain ⟨w', h6, h7, -, h8⟩ := hR₁ w₁ h3 ((le_max_right _ _).trans_lt h4)
    have hwr := (le_max_left _ _).trans hwR.le
    have hw1 := (le_max_left _ _).trans h4.le
    have h9 := coordinate_eq_add hc (h0 w₁ h3) h8
    rw [h5, Complex.ofReal_neg, neg_add_cancel_right] at h9
    obtain rfl := h.eq_of_coordinate_eq (hstrip w (by linarith)) hwr h6 h7 h9
    exact ⟨w₁, hstrip w₁ h3, h.re_add_le h6 h7 (hstrip w₁ h3) hw1 hκ h5, h5, by
      rw [h8, unitCovector_scaleFibre hc]⟩
  · exfalso
    obtain ⟨w', h3, h4, h5, h6⟩ := hR₁ ⟨max R R₁ + 1, h₀⟩ (by simpa using hr)
      (by simpa using (le_max_right R R₁).trans_lt (lt_add_one _))
    have h7 := coordinate_eq_add hc (h0 _ (by simpa using hr)) h6
    rw [Real.log_one, mul_zero, Complex.ofReal_zero, add_zero] at h7
    exact h5 (h.eq_of_coordinate_eq (hstrip _ (by simpa using hr))
      ((le_max_left R R₁).trans (le_add_of_nonneg_right zero_le_one)) h3 h4 h7)
  · have hκ : 0 < Real.pi / D.top.length * Real.log c := mul_pos hT (Real.log_pos hc1)
    refine ⟨_, hκ, max R R₁, le_max_left _ _, fun w hw hwR => ?_⟩
    have hw' : |w.im - h₀| < r := by linarith
    have hwr := (le_max_left _ _).trans hwR.le
    obtain ⟨w', h3, h4, -, h5⟩ := hR₁ w hw' ((le_max_right _ _).trans_lt hwR)
    have h6 := coordinate_eq_add hc (h0 w hw') h5
    exact ⟨w', h3, h.re_add_le (hstrip w hw') hwr h3 h4 hκ h6, h6, by
      rw [h5, unitCovector_scaleFibre hc]⟩

omit h in
theorem mono {R' : ℝ} (h : D.IsNearCylinder b C δ R) (hR : R ≤ R') : D.IsNearCylinder b C δ R' :=
  ⟨h.pos, fun w hw hw' => h.norm_coordinate w hw (hR.trans hw'),
    fun w hw hw' => h.norm_fst w hw (hR.trans hw'), fun w hw hw' => h.norm_snd w hw (hR.trans hw'),
    fun w hw hw' v hv hv' => h.norm_sub w hw (hR.trans hw') v hv (hR.trans hv')⟩

/-- Far out a disc is immersed. -/
theorem fderiv_ne_zero {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) (hR : R < w.re) :
    fderiv ℝ D.toFun (Complex.exp w) ≠ 0 := by
  intro h0
  have him : 0 < (Complex.exp w).im := by
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)
  have h1 := D.fibre_ne_zero _ (D.mem_puncturedHalf him)
  have h2 : HasFDerivAt D.toFun 0 (Complex.exp w) := h0 ▸ ((D.isHolomorphicOn.1.contDiffAt
    (isOpen_upper.mem_nhds him)).differentiableAt (by simp)).hasFDerivAt
  have h3 : DifferentiableAt ℝ (cylinderCoordinate D.top.start D.top.length)
      (D.toFun (Complex.exp w)) := by
    have e1 : DifferentiableAt ℝ (fun y : Phase => Real.log ‖y.2‖) (D.toFun (Complex.exp w)) :=
      (differentiableAt_snd.norm ℝ h1).log (norm_ne_zero_iff.2 h1)
    have e2 : DifferentiableAt ℝ (fun y : Phase => ⟪y.1 - D.top.start.1, D.top.start.2⟫)
        (D.toFun (Complex.exp w)) :=
      (differentiableAt_fst.sub_const _).inner ℝ (differentiableAt_const _)
    have e3 : DifferentiableAt ℝ (fun y : Phase => (Real.log ‖y.2‖ : ℂ))
        (D.toFun (Complex.exp w)) := Complex.ofRealCLM.differentiableAt.comp _ e1
    have e4 : DifferentiableAt ℝ (fun y : Phase => (⟪y.1 - D.top.start.1, D.top.start.2⟫ : ℂ))
        (D.toFun (Complex.exp w)) := Complex.ofRealCLM.differentiableAt.comp _ e2
    exact (e3.add (e4.mul_const Complex.I)).const_mul _
  have h4 : HasFDerivAt D.coordinate (0 : ℂ →L[ℝ] ℂ) w :=
    (h3.hasFDerivAt.comp w (h2.comp w
      ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ))).congr_fderiv (by simp)
  have h5 : ∀ᶠ v in 𝓝[≠] w, v ≠ w ∧ ‖D.coordinate v - D.coordinate w‖ ≤ 1 / 4 * ‖v - w‖ ∧
      v ∈ endStrip ∧ R ≤ v.re := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (h4.isLittleO.def (c := 1 / 4) (by simp)),
      nhdsWithin_le_nhds (Complex.continuous_im.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds hw.1 hw.2)),
      nhdsWithin_le_nhds (Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hR))]
      with v e1 e2 e3 e4
    exact ⟨e1, by simpa using e2, ⟨e3.1.le, e3.2.le⟩, e4.le⟩
  obtain ⟨v, e1, e2, e3, e4⟩ := h5.exists
  have h6 := h.norm_sub v e3 e4 w ⟨hw.1.le, hw.2.le⟩ hR.le
  have h7 := norm_sub_norm_le (v - w) (D.coordinate v - D.coordinate w)
  rw [norm_sub_rev] at h6
  linarith [norm_pos_iff.2 (sub_ne_zero.2 e1)]

/-- If far out every point is over another one, the disc is over the line of its chord there. -/
theorem exists_eq_reebFlow (hD : D.IsDifferentialShape ∨ D.IsProductShape) {h₀ r : ℝ} (hr : 0 < r)
    (h1 : r < h₀) (h2 : h₀ + r < Real.pi) {c : ℝ} (hc : 0 < c)
    (hp : ∀ w : ℂ, |w.im - h₀| < r → R < w.re → ∃ z' : ℂ, 0 < z'.im ∧ z' ≠ Complex.exp w ∧
      D.toFun z' = scaleFibre c (D.toFun (Complex.exp w))) :
    ∃ R₃, ∀ w : ℂ, |w.im - h₀| < r / 4 → R₃ < w.re →
      ∃ t, unitCovector (D.toFun (Complex.exp w)) = reebFlow t D.top.start := by
  obtain ⟨κ, hκ, R₂, hR₂, hnext⟩ := h.exists_next hD hr h1 h2 hc hp
  obtain ⟨R₄, hR₄, hb⟩ := h.exists_bound (ε := r / 8) (by positivity)
  refine ⟨max R₂ R₄, fun w₀ hw₀ hwR => ?_⟩
  have hwR₂ : R₂ < w₀.re := (le_max_left _ _).trans_lt hwR
  have hwR₄ : R₄ < w₀.re := (le_max_right _ _).trans_lt hwR
  have hws : w₀ ∈ endStrip := by
    have := abs_lt.1 hw₀
    constructor <;> linarith
  have key : ∀ n : ℕ, ∃ w ∈ endStrip, w₀.re + n * (κ / 2) ≤ w.re ∧
      D.coordinate w = D.coordinate w₀ + (n * κ : ℝ) ∧
      unitCovector (D.toFun (Complex.exp w)) = unitCovector (D.toFun (Complex.exp w₀)) := by
    intro n
    induction n with
    | zero => exact ⟨w₀, hws, by simp, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨w, h3, h4, h5, h6⟩ := ih
      have h7 : w₀.re ≤ w.re := (le_add_of_nonneg_right (by positivity)).trans h4
      have h8 : |w.im - w₀.im| < r / 4 := by
        have e1 := (Complex.abs_im_le_norm _).trans_lt ((h.norm_coordinate w h3
          (hR₂.le.trans (hwR₂.le.trans h7))).trans_lt (hb w.re (hwR₄.trans_le h7)))
        have e2 := (Complex.abs_im_le_norm _).trans_lt ((h.norm_coordinate w₀ hws
          (hR₂.le.trans hwR₂.le)).trans_lt (hb w₀.re hwR₄))
        rw [h5] at e1
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero, sub_zero] at e1 e2
        rw [abs_lt] at e1 e2 ⊢
        constructor <;> linarith
      have h9 : |w.im - h₀| < r / 2 := by
        rw [abs_lt] at h8 hw₀ ⊢
        constructor <;> linarith
      obtain ⟨w', e1, e2, e3, e4⟩ := hnext w h9 (hwR₂.trans_le h7)
      refine ⟨w', e1, ?_, ?_, e4.trans h6⟩
      · push_cast
        linarith
      · rw [e3, h5]
        push_cast
        ring
  choose w hw1 hw2 hw3 hw4 using key
  set l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : Tendsto (fun n => (w n).re) l atTop := by
    refine tendsto_atTop_mono hw2 (tendsto_atTop_add_const_left _ _ ?_)
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hκ)).mono_left
      Nat.hyperfilter_le_atTop
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).ultrafilter_le_nhds
    (l.map fun n => (w n).im) (le_principal_iff.2 (mem_map.2 (univ_mem' fun n => hw1 n)))
  have h3 := h.tendsto_unitCovector (l := map w l) (tendsto_map'_iff.2 hl)
    (eventually_map.2 (Eventually.of_forall hw1)) (tendsto_map'_iff.2 ht)
  exact ⟨_, tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hw4 n).symm)
    (tendsto_map'_iff.1 h3)⟩

end IsNearCylinder

end LinkDisc

end KnotContact
