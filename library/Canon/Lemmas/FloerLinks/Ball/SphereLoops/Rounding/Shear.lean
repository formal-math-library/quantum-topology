/-
Rounded absolute values and the shears that carry corners onto them.
-/
import Canon.Lemmas.FloerLinks.Adapted.GluedChart
import Canon.Lemmas.FloerLinks.Picture.Chart
import Canon.Lemmas.Knot.MollifyAffine
import Canon.Tangle.Diagram

/-!
# Rounded corners are sheared corners

The mollification of a path with one corner is `V + s • (a + b) / 2 + M s • (b - a) / 2`, where `M`
is the mollified absolute value.  In the coordinates of the corner a shear supported near it
carries the two straight halves onto this curve.

## Main definitions

* `FloerLinks.SphereLoops.roundedAbs`: the mollified absolute value.
* `FloerLinks.SphereLoops.cornerShift`: the displacement of the shear of a corner.

## Main results

* `FloerLinks.SphereLoops.mollify_bend`: the mollified corner.
* `FloerLinks.SphereLoops.cornerShift_bend`: the shear on the halves.
* `FloerLinks.SphereLoops.cornerShift_eq_zero`: its support.
* `FloerLinks.SphereLoops.exists_cornerShear`: the shear ends an isotopy.
-/

open Set MeasureTheory Knot FoamCat
open GlFoam (det2)
open scoped NNReal

noncomputable section

namespace FloerLinks.SphereLoops

/-- The absolute value, mollified by a bump. -/
def roundedAbs (φ : ContDiffBump (0 : ℝ)) : ℝ → ℝ := mollify φ fun t => |t|

variable (φ : ContDiffBump (0 : ℝ))

/-- Beyond the bump the absolute value is not changed. -/
theorem roundedAbs_eq {s : ℝ} (hs : φ.rOut ≤ |s|) : roundedAbs φ s = |s| := by
  rcases le_abs.1 hs with h | h
  · refine mollify_eq_of_affine φ (u := (1 : ℝ)) fun y hy => ?_
    have := (abs_le.1 hy).1
    rw [abs_of_nonneg (show 0 ≤ y by linarith [φ.rOut_pos]),
      abs_of_nonneg (show 0 ≤ s from φ.rOut_pos.le.trans h), smul_eq_mul]
    ring
  · refine mollify_eq_of_affine φ (u := (-1 : ℝ)) fun y hy => ?_
    have := (abs_le.1 hy).2
    rw [abs_of_nonpos (show y ≤ 0 by linarith [φ.rOut_pos]),
      abs_of_nonpos (show s ≤ 0 by linarith [φ.rOut_pos]), smul_eq_mul]
    ring

/-- The rounded absolute value is nowhere further from the absolute value than the radius of the
bump. -/
theorem abs_roundedAbs_sub_le (s : ℝ) : |(roundedAbs φ s - |s|)| ≤ φ.rOut :=
  norm_mollify_sub_le φ continuous_abs fun y hy =>
    (abs_abs_sub_abs_le_abs_sub y s).trans hy.le

/-- The rounded absolute value has slope at most one. -/
theorem lipschitzWith_roundedAbs : LipschitzWith 1 (roundedAbs φ) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have hi : ∀ z, Integrable fun u => φ.normed volume u • |z - u| :=
    integrable_mollify φ (q := fun u : ℝ => |u|) continuous_abs
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, roundedAbs, mollify_apply,
    mollify_apply, ← integral_sub (hi s) (hi t)]
  refine (norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const ‖s - t‖)
    (.of_forall fun u => ?_)).trans
      (by rw [integral_mul_const, φ.integral_normed, one_mul])
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (φ.nonneg_normed u)]
  refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed u)
  refine (abs_abs_sub_abs_le_abs_sub (s - u) (t - u)).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]

/-- The derivative of the rounded absolute value is at most one in absolute value. -/
theorem abs_deriv_roundedAbs_le (s : ℝ) : |deriv (roundedAbs φ) s| ≤ 1 := by
  have := norm_deriv_le_of_lipschitz (lipschitzWith_roundedAbs φ) (x₀ := s)
  rwa [NNReal.coe_one] at this

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Where two paths agree on the support of the bump their mollifications agree. -/
theorem mollify_congr {q q' : ℝ → F} {x : ℝ}
    (h : ∀ y, |y - x| ≤ φ.rOut → q y = q' y) : mollify φ q x = mollify φ q' x := by
  rw [mollify_apply, mollify_apply]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simp only [h (x - t) (by rw [sub_sub_cancel_left, abs_neg]; exact ht.le)]
  · have h0 : φ.normed volume t = 0 := by
      rw [← Function.notMem_support, φ.support_normed_eq]
      exact ht
    simp only [h0, zero_smul]

variable [CompleteSpace F]

/-- A path with one corner, mollified. -/
theorem mollify_bend (θ₀ : ℝ) (c u w : F) (x : ℝ) :
    mollify φ (fun t => c + (t - θ₀) • u + |t - θ₀| • w) x =
      c + (x - θ₀) • u + roundedAbs φ (x - θ₀) • w := by
  have hI : Integrable (fun t : ℝ => t * φ.normed volume t) :=
    (continuous_id.mul φ.continuous_normed).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_left)
  have hA : Integrable fun t => φ.normed volume t • |x - θ₀ - t| :=
    integrable_mollify φ (q := fun u : ℝ => |u|) continuous_abs _
  have e : ∀ t, φ.normed volume t • (c + (x - t - θ₀) • u + |x - t - θ₀| • w) =
      φ.normed volume t • (c + (x - θ₀) • u) - (t * φ.normed volume t) • u +
        (φ.normed volume t • |x - θ₀ - t|) • w := fun t => by
    rw [smul_eq_mul, sub_right_comm x θ₀ t]
    module
  have h1 : Integrable fun t => φ.normed volume t • (c + (x - θ₀) • u) -
      (t * φ.normed volume t) • u :=
    (φ.integrable_normed.smul_const _).sub (hI.smul_const _)
  rw [mollify_apply]
  simp only [e]
  rw [integral_add h1 (hA.smul_const w), integral_sub (φ.integrable_normed.smul_const _)
    (hI.smul_const _), integral_smul_const, integral_smul_const, integral_smul_const,
    φ.integral_normed, integral_mul_normed_eq_zero, one_smul, zero_smul, sub_zero, roundedAbs,
    mollify_apply]

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The cut-off across the shear: one up to twice the radius, zero from four times on. -/
def shearCut (r σ : ℝ) : ℝ := max 0 (min 1 (2 - |σ| / (2 * r)))

/-- The cut-off is one near zero. -/
theorem shearCut_eq_one {r σ : ℝ} (hr : 0 < r) (h : |σ| ≤ 2 * r) : shearCut r σ = 1 := by
  have : |σ| / (2 * r) ≤ 1 := (div_le_one (by positivity)).2 h
  rw [shearCut, min_eq_left (le_sub_comm.1 (this.trans (by norm_num))), max_eq_right zero_le_one]

/-- The cut-off is zero far out. -/
theorem shearCut_eq_zero {r σ : ℝ} (hr : 0 < r) (h : 4 * r ≤ |σ|) : shearCut r σ = 0 := by
  have : 2 ≤ |σ| / (2 * r) := (le_div_iff₀ (by positivity)).2 (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 this))

/-- The cut-off is between zero and one. -/
theorem shearCut_mem (r σ : ℝ) : shearCut r σ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The slope of the cut-off. -/
theorem abs_shearCut_sub_le {r : ℝ} (hr : 0 < r) (σ σ' : ℝ) :
    |shearCut r σ - shearCut r σ'| ≤ |σ - σ'| / (2 * r) := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * r),
    abs_sub_comm σ]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub σ' σ) (by positivity)

/-- The displacement of the shear at the corner `V` with velocities `a` and `b`: in the coordinates
`x = V + τ • (a + b) / 2 + σ • (b - a) / 2` it lifts `σ` by what rounding adds to `|τ|`, cut off
across. -/
def cornerShift (V a b x : ℝ × ℝ) : ℝ × ℝ :=
  (shearCut φ.rOut (det2 (a + b) (x - V) / det2 a b) *
      (roundedAbs φ (det2 (x - V) (b - a) / det2 a b) - |det2 (x - V) (b - a) / det2 a b|)) •
    ((1 / 2 : ℝ) • (b - a))

/-- The expansion in the coordinates of a corner. -/
theorem eq_corner_coordinates {a b : ℝ × ℝ} (h : det2 a b ≠ 0) (y : ℝ × ℝ) :
    y = (det2 y (b - a) / det2 a b) • ((1 / 2 : ℝ) • (a + b)) +
      (det2 (a + b) y / det2 a b) • ((1 / 2 : ℝ) • (b - a)) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub,
      Prod.snd_sub] <;> field_simp <;> simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add] <;> ring

/-- The coordinates of a point given in them. -/
theorem corner_coordinates_of_eq {a b : ℝ × ℝ} (h : det2 a b ≠ 0) (τ σ : ℝ) :
    det2 (τ • ((1 / 2 : ℝ) • (a + b)) + σ • ((1 / 2 : ℝ) • (b - a))) (b - a) / det2 a b = τ ∧
      det2 (a + b) (τ • ((1 / 2 : ℝ) • (a + b)) + σ • ((1 / 2 : ℝ) • (b - a))) / det2 a b = σ := by
  rw [div_eq_iff h, div_eq_iff h]
  simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  constructor <;> ring

/-- On the two halves at a corner the shear adds what rounding adds. -/
theorem cornerShift_bend {V a b : ℝ × ℝ} (hab : det2 a b ≠ 0 ∨ b = a) {s : ℝ}
    (hs : |s| ≤ 2 * φ.rOut ∨ φ.rOut ≤ |s|) :
    cornerShift φ V a b (V + s • ((1 / 2 : ℝ) • (a + b)) + |s| • ((1 / 2 : ℝ) • (b - a))) =
      (roundedAbs φ s - |s|) • ((1 / 2 : ℝ) • (b - a)) := by
  rcases hab with hab | rfl
  swap; · simp [cornerShift]
  obtain ⟨h1, h2⟩ := corner_coordinates_of_eq hab s |s|
  rw [cornerShift, add_assoc, add_sub_cancel_left, h1, h2]
  rcases hs with hs | hs
  · rw [shearCut_eq_one φ.rOut_pos (by rwa [abs_abs]), one_mul]
  · rw [roundedAbs_eq φ hs, sub_self, mul_zero, zero_smul]

/-- The shear rests further from the corner than three times the radius times the speeds. -/
theorem cornerShift_eq_zero {V a b x : ℝ × ℝ} (hab : det2 a b ≠ 0 ∨ b = a)
    (hx : 3 * φ.rOut * (‖a‖ + ‖b‖) ≤ dist x V) : cornerShift φ V a b x = 0 := by
  rcases hab with hab | rfl
  swap; · simp [cornerShift]
  unfold cornerShift
  set τ := det2 (x - V) (b - a) / det2 a b
  set σ := det2 (a + b) (x - V) / det2 a b
  rcases le_or_gt φ.rOut |τ| with hτ | hτ
  · rw [roundedAbs_eq φ hτ, sub_self, mul_zero, zero_smul]
  rcases le_or_gt (4 * φ.rOut) |σ| with hσ | hσ
  · rw [shearCut_eq_zero φ.rOut_pos hσ, zero_mul, zero_smul]
  exfalso
  rw [dist_eq_norm, eq_corner_coordinates hab (x - V)] at hx
  have h1 : ‖(1 / 2 : ℝ) • (a + b)‖ ≤ (‖a‖ + ‖b‖) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le a b]
  have h2 : ‖(1 / 2 : ℝ) • (b - a)‖ ≤ (‖a‖ + ‖b‖) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_sub_le b a]
  have hpos : 0 < (‖a‖ + ‖b‖) / 2 := by
    have ha : a ≠ 0 := fun h0 => hab (by simp [h0, det2])
    linarith [norm_pos_iff.2 ha, norm_nonneg b]
  have h3 := norm_add_le (τ • ((1 / 2 : ℝ) • (a + b))) (σ • ((1 / 2 : ℝ) • (b - a)))
  rw [norm_smul τ, norm_smul σ, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  nlinarith [mul_le_mul hτ.le h1 (norm_nonneg _) φ.rOut_pos.le,
    mul_le_mul hσ.le h2 (norm_nonneg _)
        (mul_nonneg (by norm_num) φ.rOut_pos.le : (0 : ℝ) ≤ 4 * φ.rOut),
    mul_pos φ.rOut_pos hpos]

/-- The coordinates of a corner, the first scaled by eight, as a homeomorphism. -/
def cornerCoordinates (V a b : ℝ × ℝ) (h : det2 a b ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := V + (p.1 / 8) • ((1 / 2 : ℝ) • (a + b)) + p.2 • ((1 / 2 : ℝ) • (b - a))
  invFun x := (8 * (det2 (x - V) (b - a) / det2 a b), det2 (a + b) (x - V) / det2 a b)
  left_inv p := by
    simp only [add_assoc, add_sub_cancel_left]
    obtain ⟨h1, h2⟩ := corner_coordinates_of_eq h (p.1 / 8) p.2
    rw [h1, h2]
    exact Prod.ext (by ring) rfl
  right_inv x := by
    simp only [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0), add_assoc,
      ← eq_corner_coordinates h (x - V), add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    unfold det2
    fun_prop

/-- The shear of a corner ends an isotopy of the plane. -/
theorem exists_cornerShear {V a b : ℝ × ℝ} (hab : det2 a b ≠ 0 ∨ b = a) :
    ∃ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x) ∧
      ∀ x, g x = x + cornerShift φ V a b x := by
  rcases hab with hab | rfl
  swap
  · exact ⟨Homeomorph.refl _, ⟨PlaneIsotopy.refl, fun _ => rfl⟩, fun x => by simp [cornerShift]⟩
  set r := φ.rOut
  have hr : 0 < r := φ.rOut_pos
  let u : ℝ × ℝ → ℝ × ℝ := fun p =>
    (0, shearCut r p.2 * (roundedAbs φ (p.1 / 8) - |p.1 / 8|))
  have hu : LipschitzWith (3 / 4) u := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    push_cast
    set β : ℝ → ℝ := fun t => roundedAbs φ t - |t|
    show |shearCut r p.2 * β (p.1 / 8) - shearCut r q.2 * β (q.1 / 8)| ≤ _
    have h1 : |shearCut r p.2 - shearCut r q.2| * |β (p.1 / 8)| ≤ |p.2 - q.2| / (2 * r) * r :=
      mul_le_mul (abs_shearCut_sub_le hr _ _) (abs_roundedAbs_sub_le φ _) (abs_nonneg _)
        (by positivity)
    have h2 : |β (p.1 / 8) - β (q.1 / 8)| ≤ |p.1 - q.1| / 4 := by
      have hM := (lipschitzWith_roundedAbs φ).dist_le_mul (p.1 / 8) (q.1 / 8)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hM
      have hA := abs_abs_sub_abs_le_abs_sub (p.1 / 8) (q.1 / 8)
      have he : |p.1 / 8 - q.1 / 8| = |p.1 - q.1| / 8 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      calc |β (p.1 / 8) - β (q.1 / 8)|
          = |roundedAbs φ (p.1 / 8) - roundedAbs φ (q.1 / 8) - (|p.1 / 8| - |q.1 / 8|)| :=
            congrArg abs (by ring)
        _ ≤ |roundedAbs φ (p.1 / 8) - roundedAbs φ (q.1 / 8)| + |(|p.1 / 8| - |q.1 / 8|)| :=
            abs_sub _ _
        _ ≤ _ := by linarith
    obtain ⟨hc0, hc1⟩ := shearCut_mem r q.2
    calc |shearCut r p.2 * β (p.1 / 8) - shearCut r q.2 * β (q.1 / 8)|
        = |(shearCut r p.2 - shearCut r q.2) * β (p.1 / 8) +
            shearCut r q.2 * (β (p.1 / 8) - β (q.1 / 8))| := congrArg abs (by ring)
      _ ≤ |p.2 - q.2| / (2 * r) * r + |p.1 - q.1| / 4 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rwa [abs_mul]
          · rw [abs_mul, abs_of_nonneg hc0]
            exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h2
      _ ≤ 3 / 4 * dist p q := by
          have d1 : |p.1 - q.1| ≤ dist p q := le_max_left (dist p.1 q.1) _
          have d2 : |p.2 - q.2| ≤ dist p q := le_max_right _ (dist p.2 q.2)
          have : |p.2 - q.2| / (2 * r) * r = |p.2 - q.2| / 2 := by field_simp
          linarith
  obtain ⟨ψ, hψ⟩ := Picture.exists_planeIsotopy_of_lipschitz hu
    (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  let C := cornerCoordinates V a b hab
  refine ⟨(C.symm.trans (ψ.toFun 1)).trans C,
    ⟨⟨fun t => (C.symm.trans (ψ.toFun t)).trans C,
      C.continuous.comp
        (ψ.2.1.comp (continuous_fst.prodMk (C.symm.continuous.comp continuous_snd))),
      fun x => ?_⟩, fun x => rfl⟩, fun x => ?_⟩
  · show C (ψ.toFun 0 (C.symm x)) = x
    rw [show ψ.toFun 0 (C.symm x) = C.symm x from ψ.2.2 _, C.apply_symm_apply]
  · show C (ψ.toFun 1 (C.symm x)) = _
    rw [hψ]
    have hlin : ∀ p q, C (p + (0, q)) = C p + q • ((1 / 2 : ℝ) • (b - a)) := fun p q => by
      show V + ((p.1 + 0) / 8) • _ + (p.2 + q) • _ = _ + _
      rw [add_zero, add_smul, ← add_assoc]
      rfl
    rw [hlin, C.apply_symm_apply]
    simp only [C, cornerCoordinates, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
      cornerShift, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
    rfl

end FloerLinks.SphereLoops
