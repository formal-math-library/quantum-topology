/-
Coordinates on the surface of genus two across the middle of the tunnel.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Knot

/-!
# The signed root of the hole function

Below the right hole the surface over a turn `x` is parametrised by a root `q` of the hole
function: `q` determines the radius `rootRadius (x, q)`, hence the absolute meridian angle
`rootAngle (x, q)`, and its sign is the sheet.  In these coordinates the surface is smooth also
where the sheets meet, and the line `q = rootBase x` is the passage of the braid over the tunnel.

## Main results

* `holeFn_rootAngle`: the hole function at the point is `q ^ 2`.
* `contDiffAt_rootVector`: the coordinates are smooth on the open set `rootZone`.
* `hasDerivAt_rootVector_zero`: where the sheets meet the root moves the height.
* `hasDerivAt_rootAngle`: off it the root moves the angle.
-/

open Set Filter Manifold3 Manifold3.TunnelOne
open scoped Topology ContDiff

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-- The signed root of the hole function along the near end of the hole. -/
def rootBase (x : ℝ) : ℝ := √(2 * (lowEnd + highEnd) * lowEnd) * Real.sin (Real.pi * x)

/-- The discriminant of the equation `holeFn = q ^ 2` for the radius. -/
def rootDisc (p : ℝ × ℝ) : ℝ :=
  ((lowEnd + highEnd) * Real.cos (2 * Real.pi * p.1)) ^ 2 - 4 * (lowEnd * highEnd - p.2 ^ 2)

/-- Its smaller solution. -/
def rootRadius (p : ℝ × ℝ) : ℝ :=
  ((lowEnd + highEnd) * Real.cos (2 * Real.pi * p.1) - √(rootDisc p)) / 2

/-- The absolute meridian angle over that radius. -/
def rootAngle (p : ℝ × ℝ) : ℝ := Real.arccos ((rootRadius p - innerRadius) / meridHalf - 1)

/-- The height and the coordinate along the axis of the point with the root `q`. -/
def rootVector (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(Real.sin (rootAngle p) * √(heightFactor (rootAngle p) p.1)) * p.2, axial (rootAngle p))

/-- The pairs for which the radius is inside the annulus. -/
def rootZone : Set (ℝ × ℝ) := {p | 0 < rootDisc p ∧ innerRadius < rootRadius p ∧ rootRadius p < 1}

/-- The annulus has positive width. -/
theorem meridHalf_pos : 0 < meridHalf := lt_trans (by norm_num) meridHalf_bounds.1

/-- The radius depends continuously on the turn and the root. -/
theorem continuous_rootRadius : Continuous rootRadius := by
  unfold rootRadius rootDisc; fun_prop

/-- The zone of the coordinates is open. -/
theorem isOpen_rootZone : IsOpen rootZone := by
  refine (isOpen_lt continuous_const (show Continuous rootDisc by unfold rootDisc; fun_prop)).inter
    ((isOpen_lt continuous_const continuous_rootRadius).inter
      (isOpen_lt continuous_rootRadius continuous_const))

variable {p : ℝ × ℝ}

/-- In the zone the cosine of the angle is strictly between `-1` and `1`. -/
theorem rootCos_mem (hp : p ∈ rootZone) :
    -1 < (rootRadius p - innerRadius) / meridHalf - 1 ∧
      (rootRadius p - innerRadius) / meridHalf - 1 < 1 := by
  have h2 : meridHalf * 2 = 1 - innerRadius := by unfold meridHalf; ring
  constructor
  · have := div_pos (sub_pos.2 hp.2.1) meridHalf_pos
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ meridHalf_pos]
    linarith [hp.2.2]

/-- The cosine of the angle of a root. -/
theorem cos_rootAngle (hp : p ∈ rootZone) :
    Real.cos (rootAngle p) = (rootRadius p - innerRadius) / meridHalf - 1 :=
  Real.cos_arccos (rootCos_mem hp).1.le (rootCos_mem hp).2.le

/-- In the zone the absolute angle has positive sine. -/
theorem sin_rootAngle_pos (hp : p ∈ rootZone) : 0 < Real.sin (rootAngle p) :=
  Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 (rootCos_mem hp).2)
    (lt_of_le_of_ne (Real.arccos_le_pi _) fun h => (rootCos_mem hp).1.not_ge
      (Real.arccos_eq_pi.1 h))

/-- The angle lies over the radius of the root. -/
theorem meridRadius_rootAngle (hp : p ∈ rootZone) :
    meridRadius (rootAngle p) = rootRadius p := by
  rw [meridRadius, cos_rootAngle hp]
  have := meridHalf_pos.ne'
  field_simp
  ring

/-- The hole function at the point is the square of the root. -/
theorem holeFn_rootAngle (hp : p ∈ rootZone) : holeFn (rootAngle p) p.1 = p.2 ^ 2 := by
  rw [holeFn, meridRadius_rootAngle hp, rootRadius]
  have h := Real.sq_sqrt hp.1.le
  generalize √(rootDisc p) = d at h
  rw [rootDisc] at h
  linear_combination h / 4

/-- The first coordinate is the height on the sheet of the sign of the root. -/
theorem rootVector_fst (hp : p ∈ rootZone) :
    (rootVector p).1 = if 0 ≤ p.2 then surfaceHeight (-rootAngle p) p.1
      else surfaceHeight (rootAngle p) p.1 := by
  have hc : Real.cos (-rootAngle p) = Real.cos (rootAngle p) := Real.cos_neg _
  simp only [rootVector, surfaceHeight, holeFn_congr hc, heightFactor_congr hc,
    holeFn_rootAngle hp, Real.sin_neg, Real.sqrt_sq_eq_abs]
  split <;> rename_i h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.1 h)]; ring

/-- The radius is smooth in the zone. -/
theorem contDiffAt_rootRadius (hp : p ∈ rootZone) : ContDiffAt ℝ ∞ rootRadius p := by
  have hD : ContDiff ℝ ∞ rootDisc := by unfold rootDisc; fun_prop
  exact (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
    ).contDiffAt).sub (hD.contDiffAt.sqrt hp.1.ne')).div_const _

/-- The angle is smooth in the zone. -/
theorem contDiffAt_rootAngle (hp : p ∈ rootZone) : ContDiffAt ℝ ∞ rootAngle p :=
  ContDiffAt.comp (f := fun p => (rootRadius p - innerRadius) / meridHalf - 1) p
    (Real.contDiffAt_arccos (rootCos_mem hp).1.ne' (rootCos_mem hp).2.ne)
    ((((contDiffAt_rootRadius hp).sub contDiffAt_const).div_const _).sub contDiffAt_const)

/-- The height and axial coordinate are smooth in the zone. -/
theorem contDiffAt_rootVector (hp : p ∈ rootZone) : ContDiffAt ℝ ∞ rootVector p := by
  have hA := contDiffAt_rootAngle hp
  have hH : ContDiffAt ℝ ∞ (fun p => √(heightFactor (rootAngle p) p.1)) p :=
    contDiff_sqrt_heightFactor.contDiffAt.comp (f := fun p => (rootAngle p, p.1)) p
      (hA.prodMk contDiffAt_fst)
  exact ((((Real.contDiff_sin.contDiffAt.comp p hA).mul hH).neg).mul contDiffAt_snd).prodMk
    (contDiff_axial.contDiffAt.comp p hA)

/-! ### The line of the braid -/

/-- Near whole turns the line of the braid is in the zone and keeps the angle of the feet. -/
theorem rootBase_spec {x : ℝ} (hx : |x| ≤ 1 / 16) :
    (x, rootBase x) ∈ rootZone ∧ rootAngle (x, rootBase x) = seamAngle := by
  obtain ⟨l1, l2⟩ := lowEnd_bounds
  obtain ⟨h1, h2⟩ := highEnd_bounds
  obtain ⟨i1, i2⟩ := innerRadius_bounds
  have hsq : rootBase x ^ 2 =
      (lowEnd + highEnd) * lowEnd * (1 - Real.cos (2 * Real.pi * x)) := by
    rw [rootBase, mul_pow, Real.sq_sqrt (by positivity),
      show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
    linear_combination 2 * (lowEnd + highEnd) * lowEnd * Real.sin_sq_add_cos_sq (Real.pi * x)
  have hc : 92 / 100 ≤ Real.cos (2 * Real.pi * x) := by
    have hb : |2 * Real.pi * x| ≤ 394 / 1000 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_lt_d2, Real.pi_pos, abs_nonneg x]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x)
    have : (2 * Real.pi * x) ^ 2 ≤ (394 / 1000) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    linarith
  set s := (lowEnd + highEnd) * Real.cos (2 * Real.pi * x) - 2 * lowEnd with hs
  have hpos : 0 < s := by
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ lowEnd + highEnd by linarith)
    linarith
  have hD : rootDisc (x, rootBase x) = s ^ 2 := by
    rw [rootDisc, hsq, hs]; ring
  have hR : rootRadius (x, rootBase x) = lowEnd := by
    rw [rootRadius, hD, Real.sqrt_sq hpos.le, hs]; ring
  refine ⟨⟨by rw [hD]; positivity, by rw [hR]; linarith, by rw [hR]; linarith⟩, ?_⟩
  rw [rootAngle, hR, seamAngle, seamCos]

/-- There it is the passage of the braid over the tunnel. -/
theorem rootVector_rootBase {x : ℝ} (hx : |x| ≤ 1 / 16) :
    rootVector (x, rootBase x) = seamVector x := by
  rw [rootVector, (rootBase_spec hx).2, seamVector, rootBase]
  congr 1
  ring

/-- Within a turn the root along the braid has the sign of the turn. -/
theorem rootBase_sign {x : ℝ} (hx : |x| < 1) : (0 < x → 0 < rootBase x) ∧
    (x < 0 → rootBase x < 0) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have hr : 0 < √(2 * (lowEnd + highEnd) * lowEnd) := Real.sqrt_pos.2 (by
    have := lowEnd_bounds.1; have := highEnd_bounds.1; positivity)
  constructor <;> intro h
  · exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos]))
  · refine mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_pos_of_neg Real.pi_pos h) (by nlinarith [Real.pi_pos]))

/-! ### The derivatives in the root -/

/-- The derivative of the angle in the root. -/
theorem hasDerivAt_rootAngle (hp : p ∈ rootZone) :
    HasDerivAt (fun q => rootAngle (p.1, q))
      (2 * p.2 / (√(rootDisc p) * (meridHalf * Real.sin (rootAngle p)))) p.2 := by
  have hD : HasDerivAt (fun q => rootDisc (p.1, q)) (8 * p.2) p.2 := by
    have h := (((hasDerivAt_pow 2 p.2).const_sub (lowEnd * highEnd)).const_mul 4).const_sub
      (((lowEnd + highEnd) * Real.cos (2 * Real.pi * p.1)) ^ 2)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun q => rfl)).congr_deriv ?_
    push_cast
    ring
  have hR : HasDerivAt (fun q => (rootRadius (p.1, q) - innerRadius) / meridHalf - 1)
      (-(8 * p.2 / (2 * √(rootDisc p))) / 2 / meridHalf) p.2 :=
    ((((((hD.sqrt hp.1.ne').const_sub
      ((lowEnd + highEnd) * Real.cos (2 * Real.pi * p.1))).div_const 2).sub_const
        innerRadius).div_const meridHalf).sub_const 1)
  refine ((Real.hasDerivAt_arccos (rootCos_mem hp).1.ne' (rootCos_mem hp).2.ne).comp p.2
    hR).congr_deriv ?_
  rw [← Real.sin_arccos, ← rootAngle]
  have := (Real.sqrt_pos.2 hp.1).ne'
  have := meridHalf_pos.ne'
  have := (sin_rootAngle_pos hp).ne'
  field_simp
  ring

/-- The root moves the height where the sheets meet. -/
theorem hasDerivAt_rootVector_zero {x : ℝ} (hp : (x, 0) ∈ rootZone) :
    HasDerivAt (fun q => (rootVector (x, q)).1)
      (-(Real.sin (rootAngle (x, 0)) * √(heightFactor (rootAngle (x, 0)) x))) 0 := by
  have hA : DifferentiableAt ℝ (fun q => rootAngle (x, q)) 0 :=
    (hasDerivAt_rootAngle hp).differentiableAt
  have hH : DifferentiableAt ℝ (fun p : ℝ × ℝ => √(heightFactor p.1 p.2)) (rootAngle (x, 0), x) :=
    contDiff_sqrt_heightFactor.differentiable (by simp) _
  have hc : DifferentiableAt ℝ (fun q => -(Real.sin (rootAngle (x, q)) *
      √(heightFactor (rootAngle (x, q)) x))) 0 :=
    ((hA.sin).mul (DifferentiableAt.comp (g := fun p : ℝ × ℝ => √(heightFactor p.1 p.2))
      (f := fun q => (rootAngle (x, q), x)) (0 : ℝ) hH
      (hA.prodMk (differentiableAt_const _)))).neg
  refine (hc.hasDerivAt.mul (hasDerivAt_id (0 : ℝ))).congr_deriv ?_
  simp

end FloerLinks.Greene.Sporadic
