/-
Thick exteriors of the great circle and the change of frames on small meridian discs.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Frame

/-!
# Thick exteriors of the great circle

For `δ > 0` the points of the 3-sphere whose disc coordinate in the standard tube of the great
circle has modulus at least `δ` are a circle times a disc, and the points of the great circle's
complement retract to them.  On the meridian disc of radius `δ` of the new solid torus of the
surgery framed by `0` a family of isomorphisms agrees on the rim with the change to the quaternion
frame; for `δ = 1` it is the change of frames of the meridian sphere.

## Main results

* `FurtherTheory.ChargeChern.deepPoint`: the parametrization.
* `FurtherTheory.ChargeChern.deepFrame`: the change of frames.
* `FurtherTheory.ChargeChern.deepReading_rim`: the readings agree on the rim.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter PoleDegree ComplexConjugate

noncomputable section

namespace FurtherTheory.ChargeChern

open Knot.SphereTube Manifold3.ChargeDetermined Manifold3.UnknotSurgery Manifold3.ZeroSurgery
  Manifold3.UnknotCharge

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-! ### The parametrization -/

/-- The point with `z₂ / |z₂| = c` and `√(1 + δ²) z₁` the retraction of `ζ` to the disc. -/
def deepPoint (δ : ℝ) (p : Circle × ℂ) : S3 :=
  ⟨ofCoords (((Real.sqrt (1 + δ ^ 2))⁻¹ : ℝ) * CircleLog.retract p.2)
      ((Real.sqrt (1 - ‖CircleLog.retract p.2‖ ^ 2 / (1 + δ ^ 2)) : ℝ) * (p.1 : ℂ)), by
    have h1 : ‖CircleLog.retract p.2‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (CircleLog.retract_mem p.2)
    have h2 : ‖CircleLog.retract p.2‖ ^ 2 / (1 + δ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [norm_nonneg (CircleLog.retract p.2)]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq,
      zCoord_ofCoords, wCoord_ofCoords, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Circle.norm_coe, mul_one, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
    ring⟩

/-- The second coordinate of a point of the parametrization. -/
theorem wCoord_deepPoint (δ : ℝ) (p : Circle × ℂ) :
    wCoord (deepPoint δ p) =
      (Real.sqrt (1 - ‖CircleLog.retract p.2‖ ^ 2 / (1 + δ ^ 2)) : ℝ) * (p.1 : ℂ) :=
  wCoord_ofCoords _ _

/-- For `δ = 1` it is the parametrization of the exterior. -/
theorem deepPoint_one : deepPoint 1 = exteriorPoint := by
  funext p
  refine Subtype.ext ?_
  simp only [deepPoint, exteriorPoint]
  norm_num

/-- The parametrization is continuous in the radius and the point. -/
theorem continuous_deepPoint : Continuous fun q : ℝ × Circle × ℂ => deepPoint q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  have hr : Continuous fun q : ℝ × Circle × ℂ => CircleLog.retract q.2.2 :=
    CircleLog.continuous_retract.comp (continuous_snd.comp continuous_snd)
  have hd : Continuous fun q : ℝ × Circle × ℂ => 1 + q.1 ^ 2 :=
    continuous_const.add (continuous_fst.pow 2)
  have hz : Continuous fun q : ℝ × Circle × ℂ =>
      (((Real.sqrt (1 + q.1 ^ 2))⁻¹ : ℝ) : ℂ) * CircleLog.retract q.2.2 :=
    (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp hd).inv₀
      fun q => (Real.sqrt_pos.2 (by positivity)).ne')).mul hr
  have hw : Continuous fun q : ℝ × Circle × ℂ =>
      ((Real.sqrt (1 - ‖CircleLog.retract q.2.2‖ ^ 2 / (1 + q.1 ^ 2)) : ℝ) : ℂ) * (q.2.1 : ℂ) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
      ((hr.norm.pow 2).div hd fun q => by positivity)))).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have ho : Continuous fun q : ℂ × ℂ => ofCoords q.1 q.2 := by
    unfold ofCoords
    fun_prop
  exact ho.comp (hz.prodMk hw)

/-- Off `δ = 0` the second coordinate has no zeros on the parametrization. -/
theorem wCoord_deepPoint_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (p : Circle × ℂ) :
    wCoord (deepPoint δ p) ≠ 0 := by
  rw [wCoord_deepPoint]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sub_pos.2 ?_)).ne')
    (Circle.coe_ne_zero _)
  rw [div_lt_one (by positivity)]
  have := mem_closedBall_zero_iff.1 (CircleLog.retract_mem p.2)
  have : 0 < δ ^ 2 := by positivity
  nlinarith [norm_nonneg (CircleLog.retract p.2)]

/-- The parametrization misses the great circle. -/
theorem deepPoint_mem_complement {δ : ℝ} (hδ : δ ≠ 0) (p : Circle × ℂ) :
    deepPoint δ p ∈ greatCircle.complement :=
  (mem_complement_greatCircle _).2 (wCoord_deepPoint_ne_zero hδ p)

/-- The coordinates of the nearest point of the thick exterior. -/
def deepNear (δ : ℝ) (x : S3) : Circle × ℂ :=
  (Circle.exp (Complex.arg (wCoord x)),
    CircleLog.retract (((Real.sqrt (1 + δ ^ 2) : ℝ) : ℂ) * zCoord x))

/-- The nearest point depends continuously on a point off the great circle. -/
theorem continuousOn_deepNear (δ : ℝ) :
    ContinuousOn (deepNear δ) {x : S3 | wCoord x ≠ 0} :=
  (continuousOn_exteriorCoord.fst).prodMk (CircleLog.continuous_retract.comp_continuousOn
    (continuous_const.mul (contDiff_zCoord.continuous.comp continuous_subtype_val)).continuousOn)

/-- A point of the thick exterior is its own nearest point. -/
theorem deepPoint_deepNear {δ : ℝ} (hδ : 0 < δ) {x : S3}
    (hx : δ / Real.sqrt (1 + δ ^ 2) ≤ ‖wCoord x‖) : deepPoint δ (deepNear δ x) = x := by
  have hs : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hw0 : wCoord x ≠ 0 := fun h => by
    rw [h, norm_zero] at hx
    exact absurd hx (not_le.2 (div_pos hδ hs))
  have hsq : δ ^ 2 / (1 + δ ^ 2) ≤ ‖wCoord x‖ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hx 2
    rwa [div_pow, Real.sq_sqrt (by positivity)] at h
  have hsum := Manifold3.UnknotSurgery.norm_sq_coords x
  have hn : ‖((Real.sqrt (1 + δ ^ 2) : ℝ) : ℂ) * zCoord x‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      ← sq_le_one_iff₀ (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hsq
    nlinarith
  have hret : CircleLog.retract (deepNear δ x).2 =
      ((Real.sqrt (1 + δ ^ 2) : ℝ) : ℂ) * zCoord x := by
    simp only [deepNear, CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 hn)]
  refine Subtype.ext ?_
  conv_rhs => rw [← ofCoords_zCoord_wCoord (x : EuclideanSpace ℝ (Fin 4))]
  change ofCoords _ _ = _
  congr 1
  · rw [hret, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one,
      one_mul]
  · have hr : 1 - ‖CircleLog.retract (deepNear δ x).2‖ ^ 2 / (1 + δ ^ 2) = ‖wCoord x‖ ^ 2 := by
      rw [hret, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by positivity)]
      linarith
    rw [hr, Real.sqrt_sq (norm_nonneg _)]
    change (‖wCoord x‖ : ℂ) * (Circle.exp (Complex.arg (wCoord x)) : ℂ) = _
    rw [circleExp_arg hw0, phase, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))]

/-- The nearest point of a point outside the thick exterior is on its boundary torus. -/
theorem norm_wCoord_deepPoint_deepNear {δ : ℝ} (hδ : 0 < δ) {x : S3}
    (hx : ‖wCoord x‖ ≤ δ / Real.sqrt (1 + δ ^ 2)) :
    ‖wCoord (deepPoint δ (deepNear δ x))‖ = δ / Real.sqrt (1 + δ ^ 2) := by
  have hs : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsum := Manifold3.UnknotSurgery.norm_sq_coords x
  have hsq : ‖wCoord x‖ ^ 2 ≤ δ ^ 2 / (1 + δ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [div_pow, Real.sq_sqrt (by positivity)] at h
  have hn : 1 ≤ ‖((Real.sqrt (1 + δ ^ 2) : ℝ) : ℂ) * zCoord x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      ← one_le_sq_iff₀ (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hsq
    nlinarith
  have hne : ‖((Real.sqrt (1 + δ ^ 2) : ℝ) : ℂ) * zCoord x‖ ≠ 0 := by linarith
  have h1 : ‖CircleLog.retract (deepNear δ x).2‖ = 1 := by
    simp only [deepNear, CircleLog.retract_of_mem (CircleLog.retract_mem _)]
    rw [CircleLog.retract, max_eq_right hn, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hne]
  rw [wCoord_deepPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), h1,
    show (1 : ℝ) - 1 ^ 2 / (1 + δ ^ 2) = δ ^ 2 / (1 + δ ^ 2) by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hδ.le]

/-- The point of the boundary torus at the angles `θ` and `φ`. -/
theorem deepPoint_tube {δ : ℝ} (hδ : 0 < δ) (φ θ : ℝ) :
    deepPoint δ (Circle.exp θ, rim φ) = tube 0 0 (φ, (δ : ℂ) * rim θ) := by
  have hs : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hn : ‖(δ : ℂ) * rim θ‖ = δ := by
    rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hR : rho (φ, (δ : ℂ) * rim θ) = Real.sqrt (1 + δ ^ 2) := by
    unfold rho
    rw [hn]
  refine Subtype.ext ?_
  rw [← ofCoords_zCoord_wCoord ((tube 0 0 (φ, (δ : ℂ) * rim θ) : S3) :
    EuclideanSpace ℝ (Fin 4))]
  change ofCoords _ _ = ofCoords (zCoord (tubeFun 0 _)) (wCoord (tubeFun 0 _))
  rw [zCoord_tubeFun, wCoord_tubeFun, hR, CircleLog.retract_of_mem (rim_mem φ), norm_rim,
    show (1 : ℝ) - 1 ^ 2 / (1 + δ ^ 2) = δ ^ 2 / (1 + δ ^ 2) by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hδ.le, Circle.coe_exp]
  congr 1
  simp [twist, rim, div_eq_mul_inv]
  ring

/-- Only the retraction of the disc coordinate matters. -/
theorem deepPoint_retract (δ : ℝ) (c : Circle) (ζ : ℂ) :
    deepPoint δ (c, CircleLog.retract ζ) = deepPoint δ (c, ζ) :=
  Subtype.ext (by simp only [deepPoint, CircleLog.retract_of_mem (CircleLog.retract_mem ζ)])

/-- The boundary torus. -/
theorem norm_wCoord_deepPoint_rim {δ : ℝ} (hδ : 0 < δ) (c : Circle) (φ : ℝ) :
    ‖wCoord (deepPoint δ (c, rim φ))‖ = δ / Real.sqrt (1 + δ ^ 2) := by
  rw [wCoord_deepPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), CircleLog.retract_of_mem (rim_mem φ), norm_rim,
    show (1 : ℝ) - 1 ^ 2 / (1 + δ ^ 2) = δ ^ 2 / (1 + δ ^ 2) by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hδ.le]

/-- The second coordinate and the nearest point of a point near the great circle. -/
theorem deepNear_tube {δ ρ : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ δ) (φ θ : ℝ) :
    deepNear δ (tube 0 0 (φ, (ρ : ℂ) * rim θ)) = (Circle.exp θ, rim φ) ∧
      wCoord (tube 0 0 (φ, (ρ : ℂ) * rim θ) : S3) =
        ((ρ / Real.sqrt (1 + ρ ^ 2) : ℝ) : ℂ) * rim θ := by
  have hn : ‖(ρ : ℂ) * rim θ‖ = ρ := by
    rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hR : rho (φ, (ρ : ℂ) * rim θ) = Real.sqrt (1 + ρ ^ 2) := by
    unfold rho
    rw [hn]
  have hw : wCoord (tubeFun 0 (φ, (ρ : ℂ) * rim θ)) =
      ((ρ / Real.sqrt (1 + ρ ^ 2) : ℝ) : ℂ) * rim θ := by
    rw [wCoord_tubeFun, hR]
    simp [twist]
    ring
  refine ⟨Prod.ext (Subtype.ext ?_) ?_, hw⟩
  · change (Circle.exp (Complex.arg (wCoord (tubeFun 0 _))) : ℂ) = (Circle.exp θ : ℂ)
    have hK : 0 < ρ / Real.sqrt (1 + ρ ^ 2) := div_pos hρ (Real.sqrt_pos.2 (by positivity))
    rw [hw, circleExp_arg (mul_ne_zero (Complex.ofReal_ne_zero.2 hK.ne')
      (norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero))), phase, norm_mul, norm_rim,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hK.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hK.ne'), Circle.coe_exp, rim]
  · change CircleLog.retract ((Real.sqrt (1 + δ ^ 2) : ℝ) * zCoord (tubeFun 0 _)) = rim φ
    rw [zCoord_tubeFun, hR, ← mul_assoc, ← Complex.ofReal_mul]
    refine retract_real_mul ?_ (Complex.norm_exp_ofReal_mul_I φ)
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), one_mul]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-! ### The change of frames -/

/-- The map of `ℝ × ℂ` which is the identity for `w = 0` and, for `|w| ≥ δ`, `1 + |w|²` times the
change from the coordinates of the new solid torus to the quaternion frame. -/
def deepFrame (δ : ℝ) (w : ℂ) (v : ℝ × ℂ) : ℝ × ℂ :=
  ((1 - min (‖w‖ / δ) 1 ^ 2 - ‖w‖ ^ 2) * v.1 -
      min (‖w‖ / δ) 1 / max δ ‖w‖ ^ 2 * (conj w * v.2).im,
    v.2 + Complex.I * w *
      ((min (‖w‖ / δ) 1 * v.1 - 2 / max δ ‖w‖ ^ 2 * (conj w * v.2).im : ℝ) : ℂ))

/-- For `δ = 1` it is the change of frames of the meridian sphere. -/
theorem deepFrame_one : deepFrame 1 = frameChange := by
  funext w v
  simp [deepFrame, frameChange]

/-- The change of frames is continuous. -/
theorem continuousOn_deepFrame :
    ContinuousOn (fun q : ℝ × ℂ × ℝ × ℂ => deepFrame q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  have hn : ∀ q ∈ {q : ℝ × ℂ × ℝ × ℂ | 0 < q.1}, q.1 ≠ 0 := fun q hq => ne_of_gt hq
  have hm : ∀ q ∈ {q : ℝ × ℂ × ℝ × ℂ | 0 < q.1}, max q.1 ‖q.2.1‖ ^ 2 ≠ 0 := fun q hq =>
    (pow_pos (lt_of_lt_of_le hq (le_max_left _ _)) 2).ne'
  have hk : ContinuousOn (fun q : ℝ × ℂ × ℝ × ℂ => min (‖q.2.1‖ / q.1) 1) {q | 0 < q.1} :=
    continuous_min.comp_continuousOn
      (((continuous_norm.comp (continuous_fst.comp continuous_snd)).continuousOn.div
        continuousOn_fst hn).prodMk continuousOn_const)
  have hM : ContinuousOn (fun q : ℝ × ℂ × ℝ × ℂ => max q.1 ‖q.2.1‖ ^ 2) {q | 0 < q.1} :=
    (Continuous.continuousOn (by fun_prop))
  have hi : ContinuousOn (fun q : ℝ × ℂ × ℝ × ℂ => (conj q.2.1 * q.2.2.2).im) {q | 0 < q.1} :=
    (Complex.continuous_im.comp ((Complex.continuous_conj.comp
      (continuous_fst.comp continuous_snd)).mul (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))).continuousOn
  have hα : ContinuousOn (fun q : ℝ × ℂ × ℝ × ℂ => q.2.2.1) {q | 0 < q.1} :=
    Continuous.continuousOn (by fun_prop)
  unfold deepFrame
  refine ContinuousOn.prodMk ?_ ?_
  · exact (((continuousOn_const.sub (hk.pow 2)).sub
      (Continuous.continuousOn (by fun_prop))).mul hα).sub ((hk.div hM hm).mul hi)
  · exact (Continuous.continuousOn (by fun_prop)).add
      ((Continuous.continuousOn (by fun_prop : Continuous fun q : ℝ × ℂ × ℝ × ℂ =>
        Complex.I * q.2.1)).mul (Complex.continuous_ofReal.comp_continuousOn
          ((hk.mul hα).sub ((continuousOn_const.div hM hm).mul hi))))

/-- It has no kernel. -/
theorem deepFrame_ne_zero {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ δ) {v : ℝ × ℂ}
    (hv : v ≠ 0) : deepFrame δ w v ≠ 0 := by
  intro h
  obtain ⟨α, β⟩ := v
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [deepFrame, Prod.fst_zero, Prod.snd_zero] at h1 h2
  set r := ‖w‖ with hr
  set k := r / δ with hk
  have hk0 : 0 ≤ k := div_nonneg (norm_nonneg _) hδ.1.le
  have hk1 : k ≤ 1 := (div_le_one hδ.1).2 hw
  have hrk : r = δ * k := by rw [hk, mul_div_cancel₀ _ hδ.1.ne']
  rw [min_eq_left hk1, max_eq_left hw] at h1 h2
  set b := (conj w * β).im with hb
  set e := k * α - 2 / δ ^ 2 * b with he
  have hβ : β = -(Complex.I * w * (e : ℂ)) := by linear_combination h2
  have hb' : b = -(r ^ 2 * e) := by
    rw [hb, hβ, hr, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have hδ2 : δ ^ 2 ≠ 0 := (pow_pos hδ.1 2).ne'
  have hA : e * (1 - 2 * k ^ 2) = k * α := by
    have h : 2 / δ ^ 2 * b = -(2 * k ^ 2 * e) := by
      rw [hb', hrk]
      field_simp [hδ.1.ne']
    linear_combination he - h
  have hB : (1 - k ^ 2 - r ^ 2) * α = -(k ^ 3 * e) := by
    rw [hb'] at h1
    have : k / δ ^ 2 * -(r ^ 2 * e) = -(k ^ 3 * e) := by
      rw [hrk]
      field_simp [hδ.1.ne']
    linear_combination h1 + this
  have hdet : 0 < (1 - 2 * k ^ 2) * (1 - k ^ 2 - r ^ 2) + k ^ 4 := by
    have hd : δ ^ 2 ≤ 1 := by nlinarith [hδ.1, hδ.2]
    have hq : k ^ 2 ≤ 1 := by nlinarith
    rw [hrk, mul_pow]
    rcases le_total (k ^ 2) (1 / 2) with hq' | hq'
    · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) (by linarith : 0 ≤ 1 - 2 * k ^ 2))
        (sub_nonneg.2 hd), sq_nonneg (5 * k ^ 2 - 2)]
    · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) (by linarith : 0 ≤ 2 * k ^ 2 - 1))
        (sq_nonneg δ), sq_nonneg (2 * k ^ 2 - 1)]
  have hα : α = 0 := by
    refine (mul_eq_zero.1 (?_ :
      α * ((1 - 2 * k ^ 2) * (1 - k ^ 2 - r ^ 2) + k ^ 4) = 0)).resolve_right hdet.ne'
    linear_combination (1 - 2 * k ^ 2) * hB - k ^ 3 * hA
  have he0 : e = 0 := by
    refine (mul_eq_zero.1 (?_ :
      e * ((1 - 2 * k ^ 2) * (1 - k ^ 2 - r ^ 2) + k ^ 4) = 0)).resolve_right hdet.ne'
    linear_combination (1 - k ^ 2 - r ^ 2) * hA + k * hB
  exact hv (Prod.ext hα (by rw [hβ, he0]; simp))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K} {G : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **The readings agree on the rim.** -/
theorem deepReading_rim
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (hT' : IsNewTube φ T') {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    (1 + ρ ^ 2) • fieldCoord (deepPoint ρ (1, conj (rim θ)))
        (pullBack φ G (deepPoint ρ (1, conj (rim θ)))) =
      deepFrame ρ ((ρ : ℂ) * rim θ) (T'.coords 0 G (0, (ρ : ℂ) * rim θ)) := by
  set E : ℂ := (ρ : ℂ) * rim θ with hE
  have hE0 : E ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')
    (norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero))
  have hnE : ‖E‖ = ρ := by
    rw [hE, norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  set c := T'.coords 0 G (0, E) with hc
  set a := (c.2 / E).re
  set τ := (c.2 / E).im
  have hc2 : c.2 = E * ((a : ℂ) + (τ : ℂ) * Complex.I) := by
    rw [Complex.re_add_im, mul_div_cancel₀ _ hE0]
  have hpb := pullBack_tube hφ hT' hρ θ hc hc2
  have hpoint : deepPoint ρ (1, conj (rim θ)) = tube 0 0 (-θ, (ρ : ℂ)) := by
    rw [← Circle.exp_zero, show conj (rim θ) = rim (-θ) by
      rw [rim, rim, ← Complex.exp_conj]; simp, deepPoint_tube hρ]
    simp [rim]
  rw [hpoint, hpb, fieldCoord_torusField, sndSq_tube]
  have hn : ‖((-θ, (ρ : ℂ)) : ℝ × ℂ).2‖ = ρ := by
    simp [Complex.norm_real, abs_of_pos hρ]
  rw [hn]
  have hw : wCoord ((tube 0 0 (-θ, (ρ : ℂ)) : S3) : EuclideanSpace ℝ (Fin 4)) *
      conj (zCoord ((tube 0 0 (-θ, (ρ : ℂ)) : S3) : EuclideanSpace ℝ (Fin 4))) =
      E * (((1 + ρ ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hR : rho (-θ, (ρ : ℂ)) = Real.sqrt (1 + ρ ^ 2) := by
      simp [rho, Complex.norm_real]
    show wCoord (tubeFun 0 _) * conj (zCoord (tubeFun 0 _)) = _
    rw [wCoord_tubeFun, zCoord_tubeFun, hR, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hsq : ((Real.sqrt (1 + ρ ^ 2))⁻¹ : ℝ) * (Real.sqrt (1 + ρ ^ 2))⁻¹ = (1 + ρ ^ 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [hE, rim, ← hsq]
    simp [twist]
    ring
  rw [hw]
  have him : (conj E * c.2).im = ρ ^ 2 * τ := by
    rw [hc2, ← mul_assoc, Complex.conj_mul', hnE]
    simp [pow_two]
  have hmin : min (‖E‖ / ρ) 1 = 1 := by rw [hnE, div_self hρ.ne', min_self]
  have hmax : max ρ ‖E‖ = ρ := by rw [hnE, max_self]
  have hpos : (1 + ρ ^ 2 : ℝ) ≠ 0 := by positivity
  have hposC : (1 + (ρ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  simp only [deepFrame, hmin, hmax, him, Prod.smul_mk, smul_eq_mul, Complex.real_smul]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [hnE]
    field_simp
    ring
  · rw [hc2]
    push_cast
    field_simp
    ring

end FurtherTheory.ChargeChern
