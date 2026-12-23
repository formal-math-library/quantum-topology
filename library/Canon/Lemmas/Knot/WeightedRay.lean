/-
The weighted radial projection of the complex plane `ℂ²` minus the origin onto the three-sphere.
-/
import Canon.Lemmas.Knot.OpenBook
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The weighted radial projection to the three-sphere

The three-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with the complex coordinates `z₁`, `z₂` of
`Knot.OpenBook`; put `Z₁ = √2 z₁` and `Z₂ = √2 z₂`, so that the sphere is `|Z₁|² + |Z₂|² = 2`.
The multiplicative group of positive numbers acts on `ℂ²` with the weights `(2, 3)`, by
`(X, Y) ↦ (λ² X, λ³ Y)`; this action preserves the rays on which `X³ - Y²` has a constant
direction.  Every orbit other than the origin meets the sphere exactly once, and sending a point
to the point of the sphere on its orbit is a continuous retraction of `ℂ² ∖ {0}` onto the sphere.

* `Knot.Milnor.dilate`: the weighted dilation of `ℂ²`;
* `Knot.Milnor.coords`: the scaled complex coordinates `(Z₁, Z₂)` of a point of `ℝ⁴`;
* `Knot.Milnor.rayPoint`: the point of the three-sphere on the weighted ray of a point of `ℂ²`;
* `Knot.Milnor.exists_coords_rayPoint`, `Knot.Milnor.rayPoint_eq_iff`,
  `Knot.Milnor.rayPoint_coords`, `Knot.Milnor.continuousOn_rayPoint`: its characterisation, and
  its continuity off the origin.
-/

noncomputable section

namespace Knot.Milnor

open Knot.OpenBook

/-- The weighted dilation of `ℂ²` by the factor `lam`, with the weights `(2, 3)`. -/
def dilate (lam : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := ((lam : ℂ) ^ 2 * p.1, (lam : ℂ) ^ 3 * p.2)

/-- The scaled complex coordinates `(Z₁, Z₂) = (√2 z₁, √2 z₂)` of a point of `ℝ⁴ = ℂ²`. -/
def coords (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ := (√2 * z₁ x, √2 * z₂ x)

/-- The weighted dilation by `1` is the identity. -/
theorem dilate_one (p : ℂ × ℂ) : dilate 1 p = p := by
  simp [dilate]

/-- Weighted dilations compose by multiplying the factors. -/
theorem dilate_dilate (a b : ℝ) (p : ℂ × ℂ) : dilate a (dilate b p) = dilate (a * b) p := by
  simp only [dilate, Complex.ofReal_mul]
  exact Prod.ext (by ring) (by ring)

/-- The weighted size of a point `p = (X, Y)` of `ℂ²` after the dilation by `lam`: the number
`lam⁴ |X|² + lam⁶ |Y|²`, which is `2` exactly when the dilated point has the scaled coordinates
of a point of the three-sphere. -/
def weightedSize (p : ℂ × ℂ) (lam : ℝ) : ℝ := lam ^ 4 * ‖p.1‖ ^ 2 + lam ^ 6 * ‖p.2‖ ^ 2

/-- The weighted size of a dilated point is the weighted size at the product of the factors. -/
theorem weightedSize_dilate (a : ℝ) (p : ℂ × ℂ) (lam : ℝ) :
    weightedSize (dilate a p) lam = weightedSize p (lam * a) := by
  simp only [weightedSize, dilate, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have h4 : (|a| ^ 2 * ‖p.1‖) ^ 2 = a ^ 4 * ‖p.1‖ ^ 2 := by
    rw [h2]
    ring
  have h6 : (|a| ^ 3 * ‖p.2‖) ^ 2 = a ^ 6 * ‖p.2‖ ^ 2 := by
    have : |a| ^ 3 * ‖p.2‖ = |a| ^ 2 * |a| * ‖p.2‖ := by ring
    rw [this, mul_pow, mul_pow, sq_abs]
    ring
  rw [h4, h6]
  ring

/-- A point of `ℂ²` other than the origin has a coordinate of positive norm. -/
theorem norm_sq_add_norm_sq_pos {p : ℂ × ℂ} (hp : p ≠ 0) : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hp (Prod.ext hcon.1 hcon.2)
  rcases h with h | h
  · have := norm_pos_iff.2 h
    positivity
  · have := norm_pos_iff.2 h
    positivity

/-- Off the origin the weighted size is a strictly increasing function of the factor, on the
non-negative numbers. -/
theorem strictMonoOn_weightedSize {p : ℂ × ℂ} (hp : p ≠ 0) :
    StrictMonoOn (weightedSize p) (Set.Ici 0) := by
  intro a ha b _ hab
  have ha0 : (0 : ℝ) ≤ a := ha
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha0 (by norm_num)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha0 (by norm_num)
  have hpos := norm_sq_add_norm_sq_pos hp
  have h1 : 0 ≤ ‖p.1‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖p.2‖ ^ 2 := sq_nonneg _
  simp only [weightedSize]
  rcases (lt_or_eq_of_le h1) with h | h
  · nlinarith [mul_lt_mul_of_pos_right h4 h, mul_le_mul_of_nonneg_right h6.le h2]
  · have h2' : 0 < ‖p.2‖ ^ 2 := by linarith
    nlinarith [mul_lt_mul_of_pos_right h6 h2', mul_le_mul_of_nonneg_right h4.le h1]

/-- The weighted size depends continuously on the point and on the factor. -/
theorem continuous_weightedSize : Continuous fun q : (ℂ × ℂ) × ℝ => weightedSize q.1 q.2 := by
  unfold weightedSize
  fun_prop

/-- Off the origin some positive factor gives the weighted size `2`. -/
theorem exists_weightedSize_eq {p : ℂ × ℂ} (hp : p ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ weightedSize p lam = 2 := by
  have hpos := norm_sq_add_norm_sq_pos hp
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]
    have : 0 ≤ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by positivity
    linarith
  have hLs : 2 ≤ L * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [hL, add_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  have h4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have h6 : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hbig : 2 ≤ weightedSize p L := by
    simp only [weightedSize]
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖p.1‖),
      mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖p.2‖)]
  have hzero : weightedSize p 0 = 0 := by simp [weightedSize]
  have hcont : ContinuousOn (weightedSize p) (Set.Icc 0 L) :=
    (continuous_weightedSize.comp (Continuous.prodMk_right p)).continuousOn
  obtain ⟨lam, hlam, hval⟩ := intermediate_value_Icc (zero_le_one.trans hL1) hcont
    (show (2 : ℝ) ∈ Set.Icc (weightedSize p 0) (weightedSize p L) from
      ⟨by rw [hzero]; norm_num, hbig⟩)
  refine ⟨lam, lt_of_le_of_ne hlam.1 fun h => ?_, hval⟩
  rw [← h, hzero] at hval
  norm_num at hval

/-- The factor by which a point of `ℂ²` other than the origin has to be dilated, with the
weights `(2, 3)`, to reach the scaled coordinates of a point of the three-sphere; at the origin
it is `1`. -/
def rayScale (p : ℂ × ℂ) : ℝ :=
  if h : p ≠ 0 then Classical.choose (exists_weightedSize_eq h) else 1

/-- The factor that brings a point to the three-sphere is positive. -/
theorem rayScale_pos (p : ℂ × ℂ) : 0 < rayScale p := by
  unfold rayScale
  split_ifs with h
  · exact (Classical.choose_spec (exists_weightedSize_eq h)).1
  · exact one_pos

/-- After the dilation by its factor, a point other than the origin has weighted size `2`. -/
theorem weightedSize_rayScale {p : ℂ × ℂ} (hp : p ≠ 0) : weightedSize p (rayScale p) = 2 := by
  unfold rayScale
  rw [dif_pos hp]
  exact (Classical.choose_spec (exists_weightedSize_eq hp)).2

/-- The factor that brings a point to the three-sphere is the only positive factor with weighted
size `2`. -/
theorem rayScale_eq {p : ℂ × ℂ} (hp : p ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (h : weightedSize p lam = 2) : rayScale p = lam :=
  (strictMonoOn_weightedSize hp).injOn (Set.mem_Ici.2 (rayScale_pos p).le)
    (Set.mem_Ici.2 hlam.le) ((weightedSize_rayScale hp).trans h.symm)

/-- A dilated point other than the origin is not the origin. -/
theorem dilate_ne_zero {lam : ℝ} (hlam : 0 < lam) {p : ℂ × ℂ} (hp : p ≠ 0) :
    dilate lam p ≠ 0 := by
  intro h
  have h1 : dilate lam⁻¹ (dilate lam p) = p := by
    rw [dilate_dilate, inv_mul_cancel₀ hlam.ne', dilate_one]
  rw [h] at h1
  exact hp (h1.symm.trans (by simp [dilate]))

/-- The factor of a dilated point: dilating by `lam` divides the factor by `lam`. -/
theorem rayScale_dilate {lam : ℝ} (hlam : 0 < lam) {p : ℂ × ℂ} (hp : p ≠ 0) :
    rayScale (dilate lam p) * lam = rayScale p := by
  refine (rayScale_eq hp (mul_pos (rayScale_pos _) hlam) ?_).symm
  rw [← weightedSize_dilate]
  exact weightedSize_rayScale (dilate_ne_zero hlam hp)

/-- The factor that brings a point to the three-sphere depends continuously on the point, off
the origin. -/
theorem continuousOn_rayScale : ContinuousOn rayScale {p : ℂ × ℂ | p ≠ 0} := by
  intro p hp
  have hp' : p ≠ 0 := hp
  have hmem : ∀ᶠ q in nhdsWithin p {p : ℂ × ℂ | p ≠ 0}, q ≠ 0 := eventually_mem_nhdsWithin
  have hc : ∀ a : ℝ, Continuous fun q : ℂ × ℂ => weightedSize q a := fun a =>
    continuous_weightedSize.comp (Continuous.prodMk_left a)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_cases ha0 : a ≤ 0
    · exact Filter.Eventually.of_forall fun q => ha0.trans_lt (rayScale_pos q)
    · rw [not_le] at ha0
      have h1 : weightedSize p a < 2 := by
        rw [← weightedSize_rayScale hp']
        exact strictMonoOn_weightedSize hp' (Set.mem_Ici.2 ha0.le)
          (Set.mem_Ici.2 (rayScale_pos p).le) ha
      have h2 : ∀ᶠ q in nhdsWithin p {p : ℂ × ℂ | p ≠ 0}, weightedSize q a < 2 :=
        nhdsWithin_le_nhds ((hc a).continuousAt.eventually (gt_mem_nhds h1))
      filter_upwards [hmem, h2] with q hq hq2
      by_contra hcon
      rw [not_lt] at hcon
      have := (strictMonoOn_weightedSize hq).monotoneOn (Set.mem_Ici.2 (rayScale_pos q).le)
        (Set.mem_Ici.2 ha0.le) hcon
      rw [weightedSize_rayScale hq] at this
      linarith
  · have hb0 : 0 < b := (rayScale_pos p).trans hb
    have h1 : 2 < weightedSize p b := by
      rw [← weightedSize_rayScale hp']
      exact strictMonoOn_weightedSize hp' (Set.mem_Ici.2 (rayScale_pos p).le)
        (Set.mem_Ici.2 hb0.le) hb
    have h2 : ∀ᶠ q in nhdsWithin p {p : ℂ × ℂ | p ≠ 0}, 2 < weightedSize q b :=
      nhdsWithin_le_nhds ((hc b).continuousAt.eventually (lt_mem_nhds h1))
    filter_upwards [hmem, h2] with q hq hq2
    by_contra hcon
    rw [not_lt] at hcon
    have := (strictMonoOn_weightedSize hq).monotoneOn (Set.mem_Ici.2 hb0.le)
      (Set.mem_Ici.2 (rayScale_pos q).le) hcon
    rw [weightedSize_rayScale hq] at this
    linarith

/-- The point of `ℝ⁴` whose scaled complex coordinates are those of the point `p` of `ℂ²`
dilated by its factor. -/
def rayVec (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  pt ((rayScale p : ℂ) ^ 2 * p.1 / √2) ((rayScale p : ℂ) ^ 3 * p.2 / √2)

/-- The square root of two, as a complex number, is not zero. -/
theorem sqrt_two_ne_zero : ((√2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))

/-- The scaled coordinates of the point of `ℝ⁴` on the weighted ray of `p` are those of `p`
dilated by its factor. -/
theorem coords_rayVec (p : ℂ × ℂ) : coords (rayVec p) = dilate (rayScale p) p := by
  simp only [coords, rayVec, dilate, z₁_pt, z₂_pt]
  exact Prod.ext (mul_div_cancel₀ _ sqrt_two_ne_zero) (mul_div_cancel₀ _ sqrt_two_ne_zero)

/-- Twice the square of the norm of a point of `ℝ⁴` is the weighted size of its scaled
coordinates at the factor `1`. -/
theorem weightedSize_coords (x : EuclideanSpace ℝ (Fin 4)) :
    weightedSize (coords x) 1 = 2 * ‖x‖ ^ 2 := by
  have h2 : ‖((√2 : ℝ) : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  simp only [weightedSize, coords, norm_mul, mul_pow, h2, norm_sq_eq]
  ring

/-- Off the origin, the point of `ℝ⁴` on the weighted ray of `p` lies on the unit sphere. -/
theorem norm_rayVec {p : ℂ × ℂ} (hp : p ≠ 0) : ‖rayVec p‖ = 1 := by
  have h := weightedSize_coords (rayVec p)
  rw [coords_rayVec, weightedSize_dilate, one_mul, weightedSize_rayScale hp] at h
  have h1 : ‖rayVec p‖ ^ 2 = 1 := by linarith
  nlinarith [norm_nonneg (rayVec p)]

/-- The point of the three-sphere on the weighted ray of a point `p` of `ℂ²`: the point whose
scaled complex coordinates are `(lam² X, lam³ Y)` for the positive number `lam` that makes this
a point of the sphere.  At the origin, which lies on no ray, it is the point `(1, 0, 0, 0)`. -/
def rayPoint (p : ℂ × ℂ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : p ≠ 0 then ⟨rayVec p, by simpa using norm_rayVec h⟩
  else ⟨pt 1 0, pt_mem_sphere (by simp)⟩

/-- Off the origin, the point of the three-sphere on the weighted ray of `p` is the point of
`ℝ⁴` with the dilated coordinates. -/
theorem coe_rayPoint {p : ℂ × ℂ} (hp : p ≠ 0) :
    (rayPoint p : EuclideanSpace ℝ (Fin 4)) = rayVec p := by
  unfold rayPoint
  rw [dif_pos hp]

/-- The scaled coordinates of the point of the three-sphere on the weighted ray of `p` are
those of `p` dilated by a positive factor. -/
theorem exists_coords_rayPoint {p : ℂ × ℂ} (hp : p ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ coords (rayPoint p) = dilate lam p :=
  ⟨rayScale p, rayScale_pos p, by rw [coe_rayPoint hp, coords_rayVec]⟩

/-- The scaled coordinates determine a point of `ℝ⁴`. -/
theorem coords_injective : Function.Injective coords := by
  intro x y h
  have h1 : z₁ x = z₁ y := mul_left_cancel₀ sqrt_two_ne_zero (congrArg Prod.fst h)
  have h2 : z₂ x = z₂ y := mul_left_cancel₀ sqrt_two_ne_zero (congrArg Prod.snd h)
  rw [← pt_z₁_z₂ x, ← pt_z₁_z₂ y, h1, h2]

/-- Two points of `ℂ²` other than the origin have the same point of the three-sphere on their
weighted rays exactly when one is a weighted dilation of the other by a positive factor. -/
theorem rayPoint_eq_iff {p p' : ℂ × ℂ} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    rayPoint p = rayPoint p' ↔ ∃ lam : ℝ, 0 < lam ∧ p = dilate lam p' := by
  constructor
  · intro h
    have h1 : dilate (rayScale p) p = dilate (rayScale p') p' := by
      rw [← coords_rayVec, ← coords_rayVec, ← coe_rayPoint hp, ← coe_rayPoint hp', h]
    refine ⟨(rayScale p)⁻¹ * rayScale p', mul_pos (inv_pos.2 (rayScale_pos p)) (rayScale_pos p'),
      ?_⟩
    rw [← dilate_dilate, ← h1, dilate_dilate, inv_mul_cancel₀ (rayScale_pos p).ne', dilate_one]
  · rintro ⟨lam, hlam, rfl⟩
    apply Subtype.ext
    rw [coe_rayPoint hp, coe_rayPoint hp']
    apply coords_injective
    rw [coords_rayVec, coords_rayVec, dilate_dilate, rayScale_dilate hlam hp']

/-- The scaled coordinates of a point of the three-sphere are not the origin of `ℂ²`. -/
theorem coords_ne_zero (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    coords (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  intro h
  have h1 := weightedSize_coords (x : EuclideanSpace ℝ (Fin 4))
  rw [h] at h1
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  rw [hx] at h1
  simp [weightedSize] at h1

/-- A point of the three-sphere is the point of the sphere on the weighted ray of its scaled
coordinates: the weighted radial projection is a retraction onto the sphere. -/
theorem rayPoint_coords (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    rayPoint (coords (x : EuclideanSpace ℝ (Fin 4))) = x := by
  have hne := coords_ne_zero x
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  have hs : rayScale (coords (x : EuclideanSpace ℝ (Fin 4))) = 1 := by
    refine rayScale_eq hne one_pos ?_
    rw [weightedSize_coords, hx]
    norm_num
  apply Subtype.ext
  rw [coe_rayPoint hne]
  apply coords_injective
  rw [coords_rayVec, hs, dilate_one]

/-- The weighted radial projection onto the three-sphere is continuous off the origin. -/
theorem continuousOn_rayPoint : ContinuousOn rayPoint {p : ℂ × ℂ | p ≠ 0} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have h1 : ContinuousOn rayVec {p : ℂ × ℂ | p ≠ 0} := by
    have hs : ContinuousOn (fun p : ℂ × ℂ => ((rayScale p : ℝ) : ℂ)) {p : ℂ × ℂ | p ≠ 0} :=
      Complex.continuous_ofReal.comp_continuousOn continuousOn_rayScale
    have hq : ContinuousOn (fun p : ℂ × ℂ =>
        (((rayScale p : ℝ) : ℂ) ^ 2 * p.1 / √2, ((rayScale p : ℝ) : ℂ) ^ 3 * p.2 / √2))
        {p : ℂ × ℂ | p ≠ 0} :=
      (((hs.pow 2).mul continuous_fst.continuousOn).div_const _).prodMk
        (((hs.pow 3).mul continuous_snd.continuousOn).div_const _)
    exact continuous_pt.comp_continuousOn hq
  exact h1.congr fun p hp => coe_rayPoint hp

end Knot.Milnor
