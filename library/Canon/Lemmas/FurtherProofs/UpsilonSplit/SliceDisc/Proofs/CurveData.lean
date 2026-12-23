/-
The curves on the pushed Seifert surface from which chains of movies start.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Linking
import Canon.Lemmas.Knot.AlexanderOne.FramedDisc
import Canon.Lemmas.Knot.AlexanderOne.OffsetFraming
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.Assembly

/-!
# Offsets of the curves of the compression data

To the rims and ovals of compression data one small circle `none` of the surface is added, that
misses them and has the constant depth near it.  Along the normal of the surface the curves have
offsets that meet only at equal amounts, linked by the linking matrix extended by zeros, in the
order of the amounts.  With either sign of the normal each curve deforms through framed curves to
the round circle with the vertical field.

## Main definitions

* `Knot.AlexanderOne.CutData.OffsetData`: the data.
* `Knot.AlexanderOne.CutData.linkingExt`: the extended matrix.

## Main results

* `Knot.AlexanderOne.CutData.nonempty_offsetData`: they exist.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric TopManifold

noncomputable section

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)

/-- The linking matrix with a zero row and column at `none`. -/
def linkingExt (x y : Option (Fin D.genus ⊕ Fin D.genus)) : ℤ :=
  match x, y with
  | some a, some b => D.linking a b
  | _, _ => 0

/-- The curves with their offsets. -/
structure OffsetData where
  /-- The curves. -/
  curve : Option (Fin D.genus ⊕ Fin D.genus) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The width of the offsets. -/
  width : ℝ
  /-- A radius below the pushed surface. -/
  floor : ℝ
  /-- The width is positive. -/
  width_pos : 0 < width
  /-- The rims and ovals are those of the data. -/
  curve_some : ∀ x t, curve (some x) t = D.curve x (Circle.exp t)
  /-- The small circle misses them. -/
  curve_none_ne : ∀ x s t, curve none s ≠ curve (some x) t
  /-- The curves are smooth. -/
  contDiff : ∀ x, ContDiff ℝ ∞ (curve x)
  /-- They are closed. -/
  periodic : ∀ x, Periodic (curve x) (2 * π)
  /-- They are simple. -/
  injective : ∀ x s t, curve x s = curve x t → ∃ m : ℤ, s - t = m * (2 * π)
  /-- They are immersed. -/
  deriv_ne_zero : ∀ x t, deriv (curve x) t ≠ 0
  /-- They lie on the surface off the knot. -/
  mem : ∀ x t, curve x t ∈ D.surface \ D.knot.carrier
  /-- The depth on them is the constant. -/
  depth_eq : ∀ x t, D.depth (stereoInv (curve x t)) = D.level
  /-- The normal is a unit vector. -/
  norm_normal : ∀ x t, ‖D.normal (curve x t)‖ = 1
  /-- The normal is not tangent. -/
  cross_ne_zero : ∀ x t, cross (deriv (curve x) t) (D.normal (curve x t)) ≠ 0
  /-- Offsets meet only at equal amounts. -/
  offset_inj : ∀ x y t t' s s', |s| ≤ width → |s'| ≤ width →
    curve x t + s • D.normal (curve x t) = curve y t' + s' • D.normal (curve y t') →
    s = s' ∧ curve x t = curve y t'
  /-- Proper offsets are off the surface. -/
  offset_notMem : ∀ x t s, |s| ≤ width → s ≠ 0 →
    curve x t + s • D.normal (curve x t) ∉ D.surface
  /-- Offsets link as their amounts are ordered. -/
  linking_lt : ∀ x y s s', |s| ≤ width → |s'| ≤ width → s < s' →
    curveLinkingNumber (fun t => curve x t + s • D.normal (curve x t))
      (fun t => curve y t + s' • D.normal (curve y t)) = D.linkingExt x y
  /-- The opposite order transposes. -/
  linking_gt : ∀ x y s s', |s| ≤ width → |s'| ≤ width → s' < s →
    curveLinkingNumber (fun t => curve x t + s • D.normal (curve x t))
      (fun t => curve y t + s' • D.normal (curve y t)) = D.linkingExt y x
  /-- With the normal a curve deforms to the circle. -/
  homotopic : ∀ x, IsFramedHomotopic (circleCurve 1) (fun _ => vert) (curve x)
    fun t => D.normal (curve x t)
  /-- So it does against the normal. -/
  homotopic_neg : ∀ x, IsFramedHomotopic (circleCurve 1) (fun _ => vert) (curve x)
    fun t => -D.normal (curve x t)
  /-- The radius is positive. -/
  floor_pos : 0 < floor
  /-- It is at most the radius near the curves. -/
  floor_le : floor ≤ 1 - D.level
  /-- The pushed surface is above it. -/
  floor_le_norm : ∀ p ∈ D.pushed, floor ≤ ‖(p : EuclideanSpace ℝ (Fin 4))‖

/-- A point given by direction and distance is on the pushed surface when the direction is in the
surface and the distance is one less the depth there. -/
theorem depthPoint_mem_pushed_iff {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) :
    depthPoint (x, r) ∈ Subtype.val '' D.pushed ↔
      x ∈ D.surface ∧ r = 1 - D.depth (stereoInv x) := by
  constructor
  · rintro ⟨p, ⟨_, ⟨y, hy, rfl⟩, hp⟩, hpx⟩
    have h1 : 0 < 1 - D.depth (stereoInv y) := by
      linarith [D.isPushDepth.lt_one _ (mem_image_of_mem _ hy)]
    have h : (1 - D.depth (stereoInv y)) • (stereoInv y : EuclideanSpace ℝ (Fin 4)) =
        r • (stereoInv x : EuclideanSpace ℝ (Fin 4)) := hp.symm.trans hpx
    have h2 : 1 - D.depth (stereoInv y) = r := by
      have := congrArg norm h
      rwa [norm_smul_sphere h1.le, norm_smul_sphere hr.le] at this
    rw [h2] at h
    obtain rfl := stereoInv_injective (Subtype.ext (smul_right_injective _ hr.ne' h))
    exact ⟨hy, h2.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨pushMap D.isPushDepth ⟨_, mem_image_of_mem _ hx⟩,
      ⟨_, mem_image_of_mem _ hx, rfl⟩, rfl⟩

/-- Near a compact part of the surface off the knot offsets along the normal are unique and
proper ones are off the surface. -/
theorem exists_offset_width {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsCompact A)
    (hAF : A ⊆ D.surface \ D.knot.carrier) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ p ∈ A, ∀ q ∈ A, ∀ s s', |s| < δ → |s'| < δ →
      p + s • D.normal p = q + s' • D.normal q → s = s' ∧ p = q) ∧
      ∀ p ∈ A, ∀ s, |s| < δ → s ≠ 0 → p + s • D.normal p ∉ D.surface := by
  obtain ⟨-, hint, -, hν, hunit, ho⟩ := D.isOriented
  obtain ⟨w, hwc, hw, Φ, hΦ, hΦeq⟩ := exists_bicollar D.knot.isClosed_carrier hint hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) one_pos
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => hp.elim, fun p hp => hp.elim⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : Nonempty A := hne.to_subtype
  let ι : A → ↥(D.surface \ D.knot.carrier) := fun p => ⟨p, hAF p.2⟩
  obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((hwc.comp (show Continuous ι by fun_prop)).continuousOn)
  refine ⟨w (ι p₀), (hw _).1, fun p hp q hq s s' hs hs' h => ?_, fun p hp s hs hs0 hF => ?_⟩
  all_goals
    have hlt : ∀ p (hp : p ∈ A) (s : ℝ), |s| < w (ι p₀) →
        s / w ⟨p, hAF hp⟩ ∈ Ioo (-1 : ℝ) 1 ∧
          ∀ (hs : s / w ⟨p, hAF hp⟩ ∈ Ioo (-1 : ℝ) 1),
            ((Φ (⟨p, hAF hp⟩, ⟨_, hs⟩)) : EuclideanSpace ℝ (Fin 3)) = p + s • D.normal p :=
      fun p hp s hs => by
        refine ⟨?_, fun hs' => by rw [hΦeq, div_mul_cancel₀ _ (hw _).1.ne']⟩
        rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos (hw _).1, div_lt_one (hw _).1]
        exact hs.trans_le (hmin (mem_univ ⟨p, hp⟩))
  · obtain ⟨h1, e1⟩ := hlt p hp s hs
    obtain ⟨h2, e2⟩ := hlt q hq s' hs'
    have he := hΦ.injective (Subtype.ext ((e1 h1).trans (h.trans (e2 h2).symm)))
    obtain rfl : p = q := congrArg Subtype.val (congrArg Prod.fst he)
    exact ⟨(div_left_inj' (hw _).1.ne').1 (congrArg Subtype.val (congrArg Prod.snd he)), rfl⟩
  · obtain ⟨h1, e1⟩ := hlt p hp s hs
    have hk : p + s • D.normal p ∉ D.knot.carrier := e1 h1 ▸ (Φ _).2
    have h0 := hΦeq ⟨_, hF, hk⟩ ⟨0, by norm_num⟩
    simp only [zero_mul, zero_smul, add_zero] at h0
    have := congrArg Subtype.val (congrArg Prod.snd (hΦ.injective
      (Subtype.ext ((e1 h1).trans h0.symm))))
    simp [(hw _).1.ne', hs0] at this

/-- A small circle of the surface near which the depth is the constant, missing the rims and
ovals, shrinking within its disc to a point. -/
theorem exists_small_circle :
    ∃ (d : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (p₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ),
      0 < ρ ∧ (∀ x z, 2 * ρ ≤ dist (D.curve x z) p₀) ∧
      ContDiff ℝ ∞ (uncurry d) ∧ (∀ r, Periodic (d r) (2 * π)) ∧
      (∀ t, d 0 t = d 0 0) ∧ (∀ r t, dist (d r t) p₀ ≤ ρ / 2) ∧
      (∀ r t, d r t ∈ D.surface \ D.knot.carrier) ∧
      (∀ r t, D.depth (stereoInv (d r t)) = D.level) ∧
      (∀ t, deriv (d 1) t ≠ 0) ∧ ∀ s t, d 1 s = d 1 t → ∃ m : ℤ, s - t = m * (2 * π) := by
  obtain ⟨-, hint, -, -, -, -⟩ := D.isOriented
  -- the base point
  have hmem : (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      Surface.StandardCut.carrier D.genus := by
    refine ⟨?_, show (-1 : ℝ) ≤ _ by linarith [Surface.StandardCut.level_pos D.genus]⟩
    rw [Surface.mem_standard_iff]
    simp
  let x₀ : Surface.StandardCut.carrier D.genus := ⟨_, hmem⟩
  have hx₀ : x₀ ∈ Surface.cutCore D.genus :=
    show (-1 : ℝ) ≤ _ by linarith [Surface.StandardCut.nine_mul_param_sq_lt D.genus]
  obtain ⟨O, hO, hcoreO, hdO⟩ := D.depth_eq
  set p₀ : EuclideanSpace ℝ (Fin 3) := ↑(D.chart x₀)
  have hp₀O : p₀ ∈ O := hcoreO (mem_image_of_mem _ (mem_image_of_mem _ hx₀))
  have hp₀k : p₀ ∉ D.knot.carrier := fun h => by
    have h' : (-1 : ℝ) = Surface.StandardCut.level D.genus := (D.chart_mem_knot x₀).1 h
    linarith [Surface.StandardCut.level_pos D.genus]
  have hp₀c : ∀ x, p₀ ∉ range (D.curve x) := fun x h => by
    rw [D.range_curve] at h
    obtain ⟨z, hz⟩ := h
    have hz' : (Surface.standardPairs D.genus x z : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0] :=
      congrArg Subtype.val (D.chart.injective (Subtype.ext hz))
    rcases x with k | k
    · have h0 : Surface.holeCentre D.genus k + Surface.holeRadius D.genus * (z : ℂ).re = -1 :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hz'
      have h1 : -1 < Surface.holeCentre D.genus k - Surface.holeRadius D.genus :=
        Surface.StandardModel.neg_one_lt_centre_sub_radius k
      have h2 : -1 ≤ (z : ℂ).re := by
        nlinarith [Surface.circle_re_sq_add_im_sq z, sq_nonneg (z : ℂ).im]
      nlinarith [Surface.holeRadius_pos k]
    · have h1 : Surface.ovalY k (z : ℂ).re = 0 :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hz'
      have hre : -1 ≤ (z : ℂ).re := by
        nlinarith [Surface.circle_re_sq_add_im_sq z, sq_nonneg (z : ℂ).im]
      unfold Surface.ovalY at h1
      nlinarith [mul_nonneg (sub_nonneg.2 (Surface.holeRadius_lt_ovalTop k).le)
        (show (0 : ℝ) ≤ 1 + (z : ℂ).re by linarith), Surface.holeRadius_pos k]
  -- a ball around it
  obtain ⟨φ, hφ, hpφ, hφF⟩ := hint p₀ ⟨(D.chart x₀).2, hp₀k⟩
  set V := φ.source ∩ O ∩ D.knot.carrierᶜ ∩ ⋂ x, (range (D.curve x))ᶜ
  have hV : IsOpen V := ((φ.open_source.inter hO).inter D.knot.isClosed_carrier.isOpen_compl).inter
    (isOpen_iInter_of_finite fun x =>
      (isCompact_range (D.curve x).continuous).isClosed.isOpen_compl)
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ, 0 < ρ ∧ ball p₀ (2 * ρ) ⊆ V := by
    obtain ⟨e, he, heV⟩ := Metric.isOpen_iff.1 hV p₀
      ⟨⟨⟨hpφ, hp₀O⟩, hp₀k⟩, mem_iInter.2 hp₀c⟩
    exact ⟨e / 2, half_pos he, by rwa [mul_div_cancel₀ e two_ne_zero]⟩
  have hy₀ : φ p₀ 0 = 0 := (hφF ▸ mem_image_of_mem φ
    ⟨hpφ, (D.chart x₀).2⟩ : φ p₀ ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}).2
  obtain ⟨r₀, hr₀, hr₀sub⟩ : ∃ r₀, 0 < r₀ ∧ ∀ y, dist y (φ p₀) ≤ r₀ →
      y ∈ φ.target ∧ φ.symm y ∈ ball p₀ (ρ / 2) := by
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1
      (φ.symm.isOpen_inter_preimage (isOpen_ball (x := p₀) (ε := ρ / 2))) (φ p₀)
      ⟨φ.map_source hpφ, by rw [mem_preimage, φ.left_inv hpφ]; exact mem_ball_self (half_pos hρ)⟩
    exact ⟨e / 2, half_pos he, fun y hy => hsub (by rw [mem_ball]; linarith)⟩
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r t =>
    φ p₀ + (r₀ * smoothTransition r) • !₂[0, cos t, sin t]
  have hu : ∀ r t, dist (u r t) (φ p₀) ≤ r₀ := fun r t => by
    have h1 : ‖(!₂[0, cos t, sin t] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, h1, mul_one,
      Real.norm_of_nonneg (mul_nonneg hr₀.le (smoothTransition.nonneg r))]
    exact mul_le_of_le_one_right hr₀.le (smoothTransition.le_one r)
  have huc : ContDiff ℝ ∞ (uncurry u) := by
    refine contDiff_const.add ((contDiff_const.mul
      (smoothTransition.contDiff.comp contDiff_fst)).smul (contDiff_euclidean.2 fun i => ?_))
    fin_cases i
    exacts [contDiff_const, contDiff_cos.comp contDiff_snd, contDiff_sin.comp contDiff_snd]
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).contDiffOn
  let d : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r t => φ.symm (u r t)
  have hdV : ∀ r t, d r t ∈ V := fun r t =>
    hball (ball_subset_ball (by linarith) (hr₀sub _ (hu r t)).2)
  have hdF : ∀ r t, d r t ∈ D.surface := fun r t => by
    have h : u r t ∈ φ '' (φ.source ∩ D.surface) := hφF ▸
      ⟨(hr₀sub _ (hu r t)).1, by simp [u, hy₀]⟩
    obtain ⟨q, ⟨hq, hqF⟩, hqu⟩ := h
    show φ.symm (u r t) ∈ _
    rwa [← hqu, φ.left_inv hq]
  have hdc : ContDiff ℝ ∞ (uncurry d) :=
    hsymm.comp_contDiff huc fun q => (hr₀sub _ (hu q.1 q.2)).1
  have hinv : ∀ t, φ (d 1 t) = u 1 t := fun t => φ.right_inv (hr₀sub _ (hu 1 t)).1
  refine ⟨d, p₀, ρ, hρ, fun x z => ?_, hdc, fun r t => by simp [d, u],
    fun t => by simp [d, u, smoothTransition.zero],
    fun r t => (mem_ball.1 (hr₀sub _ (hu r t)).2).le,
    fun r t => ⟨hdF r t, (hdV r t).1.2⟩, fun r t => hdO _ ⟨hdF r t, (hdV r t).1.1.2⟩,
    fun t h => ?_, fun s t h => ?_⟩
  · by_contra! hlt
    exact mem_iInter.1 (hball (mem_ball.2 hlt)).2 x ⟨z, rfl⟩
  · have hd1 : HasDerivAt (d 1) 0 t :=
      h ▸ ((hdc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
    have hφd : DifferentiableAt ℝ φ (d 1 t) :=
      (((contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn).contDiffAt
        (φ.open_source.mem_nhds (hdV 1 t).1.1.1)).differentiableAt (by simp)
    have h1 : HasDerivAt (u 1) 0 t := by
      have := hφd.hasFDerivAt.comp_hasDerivAt t hd1
      rw [map_zero] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun s => (hinv s).symm)
    have h2 : ∀ i : Fin 3, HasDerivAt (fun s => u 1 s i) 0 t := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (map_zero _)
    have e1 : HasDerivAt (fun s => u 1 s 1) (r₀ * -sin t) t := by
      simpa [u] using ((Real.hasDerivAt_cos t).const_mul r₀).const_add (φ p₀ 1)
    have e2 : HasDerivAt (fun s => u 1 s 2) (r₀ * cos t) t := by
      simpa [u] using ((Real.hasDerivAt_sin t).const_mul r₀).const_add (φ p₀ 2)
    have a1 : sin t = 0 := by simpa [hr₀.ne'] using e1.unique (h2 1)
    have a2 : cos t = 0 := by simpa [hr₀.ne'] using e2.unique (h2 2)
    simpa [a1, a2] using Real.sin_sq_add_cos_sq t
  · have h' : u 1 s = u 1 t := by rw [← hinv, ← hinv, h]
    have e1 : cos s = cos t := by
      simpa [u, hr₀.ne'] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h'
    have e2 : sin s = sin t := by
      simpa [u, hr₀.ne'] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp s = Circle.exp t from
      Circle.ext (Complex.ext (by simp [e1])
        (by simp [e2])))
    exact ⟨m, by rw [hm]; ring⟩

/-- **Curves with offsets exist.** -/
theorem nonempty_offsetData : Nonempty D.OffsetData := by
  obtain ⟨-, hint, -, hν, hunit, ho⟩ := D.isOriented
  obtain ⟨d, p₀, ρ, hρ, hfar, hdc, hdp, hd0, hdball, hdF, hdd, hd', hdinj⟩ :=
    D.exists_small_circle
  let b : Option (Fin D.genus ⊕ Fin D.genus) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
    x.elim (d 1) fun a t => D.curve a (Circle.exp t)
  have hb : ∀ x, ContDiff ℝ ∞ (b x) := by
    rintro (_ | a)
    exacts [hdc.comp (contDiff_const.prodMk contDiff_id),
      (D.isPairedCurves.contMDiff a).contDiff]
  have hbp : ∀ x, Periodic (b x) (2 * π) := by
    rintro (_ | a) t
    · exact hdp 1 t
    · show D.curve a (Circle.exp (t + 2 * π)) = D.curve a (Circle.exp t)
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hbF : ∀ x t, b x t ∈ D.surface \ D.knot.carrier := by
    rintro (_ | a) t
    exacts [hdF 1 t, D.curve_mem a _]
  have hbd : ∀ x t, deriv (b x) t ≠ 0 := by
    rintro (_ | a) t
    · exact hd' t
    · have h := D.isPairedCurves.velocity_ne_zero a t
      rwa [Surface.circleVelocity_normedSpace] at h
  have hbinj : ∀ x s t, b x s = b x t → ∃ m : ℤ, s - t = m * (2 * π) := by
    rintro (_ | a) s t h
    · exact hdinj s t h
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (D.isPairedCurves.injective a h)
      exact ⟨m, by rw [hm]; ring⟩
  have hn : ∀ x, ContDiff ℝ ∞ fun t => D.normal (b x t) := fun x => hν.comp (hb x)
  have hnp : ∀ x, Periodic (fun t => D.normal (b x t)) (2 * π) := fun x => (hbp x).comp _
  have hcr : ∀ x t, cross (deriv (b x) t) (D.normal (b x t)) ≠ 0 := fun x t => by
    refine cross_ne_zero_of_inner_eq_zero (hbd x t)
      (fun h => by simpa [h] using hunit _ (hbF x t).1) ?_
    have hd : HasDerivAt (fun s => b x (t + s)) (deriv (b x) t) 0 := by
      exact HasDerivAt.comp_const_add t 0
        (by simpa using ((hb x).differentiable (by simp) t).hasDerivAt)
    rw [real_inner_comm]
    simpa using (ho _ _ (fun s _ => (hbF x _).1) hd.hasDerivWithinAt).1
  -- the width
  set A := (⋃ a, range (D.curve a)) ∪ range fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) (2 * π) =>
    d q.1 q.2
  have hA : IsCompact A := (isCompact_iUnion fun a => isCompact_range (D.curve a).continuous).union
    (isCompact_range (hdc.continuous.comp
      (show Continuous fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) (2 * π) => ((q.1 : ℝ), (q.2 : ℝ))
        by fun_prop)))
  obtain ⟨δ, hδ, hδinj, hδoff⟩ := D.exists_offset_width hA (by
    rintro _ (hq | ⟨q, rfl⟩)
    · obtain ⟨a, z, rfl⟩ := mem_iUnion.1 hq
      exact D.curve_mem a z
    · exact hdF _ _)
  have hdA : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, d r t ∈ A := fun r hr t => by
    obtain ⟨t', ht', e⟩ := (hdp r).exists_mem_Ico₀ two_pi_pos t
    exact Or.inr ⟨(⟨r, hr⟩, ⟨t', ht'.1, ht'.2.le⟩), e.symm⟩
  have hbA : ∀ x t, b x t ∈ A := by
    rintro (_ | a) t
    exacts [hdA 1 ⟨zero_le_one, le_rfl⟩ t, Or.inl (mem_iUnion.2 ⟨a, Circle.exp t, rfl⟩)]
  set η := min (δ / 2) (ρ / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos hρ)
  have hηδ : ∀ {s : ℝ}, |s| ≤ η → |s| < δ := fun h => by
    linarith [min_le_left (δ / 2) (ρ / 2)]
  have hinj : ∀ x y t t' s s', |s| ≤ η → |s'| ≤ η →
      b x t + s • D.normal (b x t) = b y t' + s' • D.normal (b y t') →
      s = s' ∧ b x t = b y t' :=
    fun x y t t' s s' hs hs' h => hδinj _ (hbA x t) _ (hbA y t') _ _ (hηδ hs) (hηδ hs') h
  -- offsets of the small circle are in a ball missed by the other offsets
  have hoff : ∀ (p : EuclideanSpace ℝ (Fin 3)), p ∈ D.surface → ∀ s, |s| ≤ η →
      dist (p + s • D.normal p) p ≤ ρ / 2 := fun p hp s hs => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hunit p hp, mul_one, Real.norm_eq_abs]
    exact hs.trans (min_le_right _ _)
  have hin : ∀ r t s, |s| ≤ η → d r t + s • D.normal (d r t) ∈ closedBall p₀ ρ :=
    fun r t s hs => mem_closedBall.2 (by
      linarith [dist_triangle (d r t + s • D.normal (d r t)) (d r t) p₀, hdball r t,
        hoff _ (hdF r t).1 s hs])
  have hout : ∀ a t s, |s| ≤ η →
      b (some a) t + s • D.normal (b (some a) t) ∉ closedBall p₀ ρ := fun a t s hs h => by
    have h1 := hfar a (Circle.exp t)
    have h2 := mem_closedBall.1 h
    have h3 := hoff _ (hbF (some a) t).1 s hs
    rw [dist_comm] at h3
    have h4 := dist_triangle (b (some a) t) (b (some a) t + s • D.normal (b (some a) t)) p₀
    change 2 * ρ ≤ dist (b (some a) t) p₀ at h1
    linarith
  have hsm : ∀ x (s : ℝ), ContDiff ℝ ∞ fun t => b x t + s • D.normal (b x t) := fun x s =>
    (hb x).add ((hn x).const_smul s)
  have hsp : ∀ x (s : ℝ), Periodic (fun t => b x t + s • D.normal (b x t)) (2 * π) :=
    fun x s t => by simp only [hbp x t]
  -- the reference amounts
  have href : ∀ x y, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber (b x) (fun t => b y t + ε • D.normal (b y t)) = D.linkingExt x y := by
    intro x y
    filter_upwards [D.linking_spec, Ioc_mem_nhdsGT hη] with ε hε hεI
    have habs : |ε| ≤ η := by rw [abs_of_pos hεI.1]; exact hεI.2
    have hzero : |(0 : ℝ)| ≤ η := by simpa using hη.le
    rcases x with _ | a <;> rcases y with _ | a'
    · -- the small circle shrinks in the surface
      let g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r => d (smoothTransition r)
      have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2 :=
        hdc.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
      have h := linkingIntegral_eq_of_contDiff_family (g₁ := g)
        (g₂ := fun _ t => b none t + ε • D.normal (b none t))
        (hg.of_le (WithTop.coe_le_coe.2 le_top))
        (((hsm none ε).comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top))
        (fun r => hdp _) (fun _ => hsp none ε) (fun r s t e => by
          refine hδoff _ (hbA none t) ε (hηδ habs) hεI.1.ne' ?_
          exact e ▸ (hdF _ s).1) 0 1
      simp only [g, smoothTransition.zero, smoothTransition.one] at h
      have hc : d 0 = fun _ => d 0 0 := funext hd0
      have hne : ∀ t, b none t + ε • D.normal (b none t) ≠ d 0 0 := fun t e =>
        hδoff _ (hbA none t) ε (hηδ habs) hεI.1.ne' (e ▸ (hdF 0 0).1)
      show round (linkingIntegral (d 1) _ / (4 * π)) = 0
      rw [← h, hc, ← linkingIntegral_symm ((hsm none ε).of_le (WithTop.coe_le_coe.2 le_top))
        contDiff_const fun t _ => hne t, linkingIntegral_const_right, zero_div, round_zero]
    · exact Chain.curveLinkingNumber_eq_zero_of_convex (convex_closedBall p₀ ρ) (hb none)
        (hsm _ ε) (hbp none) (hsp _ ε) (fun t => by simpa [b] using hin 1 t 0 hzero)
        fun t => hout a' t ε habs
    · show curveLinkingNumber (b (some a)) (fun t => b none t + ε • D.normal (b none t)) = 0
      rw [Chain.curveLinkingNumber_symm (hb _) (hsm none ε) fun s t e =>
        (by simpa using hout a s 0 hzero : b (some a) s ∉ closedBall p₀ ρ) (e ▸ hin 1 t ε habs)]
      exact Chain.curveLinkingNumber_eq_zero_of_convex (convex_closedBall p₀ ρ) (hsm none ε)
        (hb _) (hsp none ε) (hbp _) (fun t => hin 1 t ε habs)
        fun t => by simpa using hout a t 0 hzero
    · exact hε a a'
  have hdis : ∀ x y, ∀ s ∈ Icc (-η) η, ∀ s' ∈ Icc (-η) η, s ≠ s' → ∀ t t',
      b x t + s • D.normal (b x t) ≠ b y t' + s' • D.normal (b y t') :=
    fun x y s hs s' hs' hne t t' e =>
      hne (hinj x y t t' s s' (abs_le.2 hs) (abs_le.2 hs') e).1
  have hlt : ∀ x y s s', |s| ≤ η → |s'| ≤ η → s < s' →
      curveLinkingNumber (fun t => b x t + s • D.normal (b x t))
        (fun t => b y t + s' • D.normal (b y t)) = D.linkingExt x y := by
    intro x y s s' hs hs' hss
    obtain ⟨ε, hε, hεI⟩ := ((href x y).and (Ioc_mem_nhdsGT hη)).exists
    have h := Chain.curveLinkingNumber_offset_eq (hb x) (hn x) (hb y) (hn y) (hbp x) (hnp x)
      (hbp y) (hnp y) (fun a ha c hc hac => hdis x y a ha c hc hac.ne) (abs_le.1 hs) (abs_le.1 hs')
      (a' := 0) (b' := ε) ⟨by linarith, hη.le⟩ ⟨by linarith [hεI.1], hεI.2⟩ hss hεI.1
    rw [h]
    simpa using hε
  have hgt : ∀ x y s s', |s| ≤ η → |s'| ≤ η → s' < s →
      curveLinkingNumber (fun t => b x t + s • D.normal (b x t))
        (fun t => b y t + s' • D.normal (b y t)) = D.linkingExt y x := fun x y s s' hs hs' hss => by
    rw [Chain.curveLinkingNumber_symm (hsm x s) (hsm y s')
      (hdis x y s (abs_le.1 hs) s' (abs_le.1 hs') hss.ne'), hlt y x s' s hs' hs hss]
  have heven : ∀ x, Even (D.linkingExt x x) := by
    rintro (_ | k | k)
    · exact Even.zero
    · exact D.linking_even k
    · rw [show D.linkingExt (some (.inr k)) (some (.inr k)) = 0 from
        congrFun (congrFun D.linking_inr k) k]
      exact Even.zero
  have hneg : ∀ x, IsFramedHomotopic (circleCurve 1) (fun _ => vert) (b x)
      fun t => -D.normal (b x t) := fun x => by
    refine isFramedHomotopic_circle_of_offsets (hb x) (hbp x) (hbd x) (hbinj x) (hn x).neg
      (fun t => by simp only [hbp x t]) (fun t h => hcr x t ?_) (heven x) ?_
    · ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
      fin_cases i <;> simp [cross] at hi ⊢ <;> linarith
    · filter_upwards [Ioc_mem_nhdsGT hη] with ε hε
      have h := hgt x x 0 (-ε) (by simpa using hη.le)
        (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2) (by linarith [hε.1])
      simpa using h
  -- the floor
  have hG := isCompact_stereoInv_image D.isSeifert
  obtain ⟨y₀, hy₀, hmax⟩ := hG.exists_isMaxOn
    ⟨_, mem_image_of_mem _ (hbF none 0).1⟩ D.isPushDepth.continuousOn
  refine ⟨{
    curve := b
    width := η
    floor := 1 - D.depth y₀
    width_pos := hη
    curve_some := fun _ _ => rfl
    curve_none_ne := fun a s t e => by
      have h := hout a t 0 (by simpa using hη.le)
      have h' := hin 1 s 0 (by simpa using hη.le)
      simp only [zero_smul, add_zero] at h h'
      exact h (e ▸ h')
    contDiff := hb
    periodic := hbp
    injective := hbinj
    deriv_ne_zero := hbd
    mem := hbF
    depth_eq := by
      rintro (_ | a) t
      exacts [hdd 1 t, D.depth_curve a _]
    norm_normal := fun x t => hunit _ (hbF x t).1
    cross_ne_zero := hcr
    offset_inj := hinj
    offset_notMem := fun x t s hs hs0 => hδoff _ (hbA x t) s (hηδ hs) hs0
    linking_lt := hlt
    linking_gt := hgt
    homotopic := fun x => isFramedHomotopic_circle_of_offsets (hb x) (hbp x) (hbd x) (hbinj x)
      (hn x) (hnp x) (hcr x) (heven x) (href x x)
    homotopic_neg := hneg
    floor_pos := by linarith [D.isPushDepth.lt_one _ hy₀]
    floor_le := ?_
    floor_le_norm := ?_ }⟩
  · have h : D.depth (stereoInv (d 1 0)) ≤ D.depth y₀ := hmax (mem_image_of_mem _ (hdF 1 0).1)
    rw [hdd] at h
    linarith
  · rintro p ⟨y, hy, hp⟩
    have h : D.depth y ≤ D.depth y₀ := hmax hy
    rw [hp, norm_smul_sphere (by linarith [D.isPushDepth.lt_one _ hy])]
    linarith

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
