/-
The scale of the half plane with marked points, and its weights.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Space
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The scale

The scale is comparable to the distance to the marked points, Lipschitz with the constant one, and
equivariant under real affine maps.  Weights can be multiplied and raised to powers, the scale is
one of them, and they vary by bounded factors where the distance is at most half the scale.

## Main results

* `ScaledHalfPlane.abs_scale_sub_le`: the scale is Lipschitz.
* `ScaledHalfPlane.isCompact_scale`: bounds of the scale define compact sets.
* `ScaledHalfPlane.IsWeight.le_mul`: the variation of a weight.
-/

open Set
open scoped ContDiff
open KnotContact (upperHalf)

namespace ScaledHalfPlane

variable {X : Finset ℂ} {z w : ℂ}

private theorem norm_sub_pos {a : ℂ} (hz : z ∉ X) (ha : a ∈ X) : 0 < ‖z - a‖ :=
  norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ ha))

theorem density_pos (hX : X.Nonempty) (hz : z ∉ X) : 0 < density X z :=
  Finset.sum_pos (fun _ ha => inv_pos.2 (pow_pos (norm_sub_pos hz ha) 2)) hX

theorem scale_pos (hX : X.Nonempty) (hz : z ∉ X) : 0 < scale X z :=
  inv_pos.2 (Real.sqrt_pos.2 (density_pos hX hz))

theorem density_eq (hX : X.Nonempty) (hz : z ∉ X) : density X z = (scale X z ^ 2)⁻¹ := by
  rw [scale, inv_pow, inv_inv, Real.sq_sqrt (density_pos hX hz).le]

/-- A lower bound of the density is an upper bound of the scale. -/
private theorem scale_le_of_density {t : ℝ} (ht : 0 < t) (h : (t ^ 2)⁻¹ ≤ density X z) :
    scale X z ≤ t := by
  rw [scale]
  refine inv_le_of_inv_le₀ ht ?_
  rw [← Real.sqrt_sq (inv_pos.2 ht).le, inv_pow]
  exact Real.sqrt_le_sqrt h

theorem scale_le {a : ℂ} (ha : a ∈ X) (hz : z ≠ a) : scale X z ≤ ‖z - a‖ :=
  scale_le_of_density (norm_pos_iff.2 (sub_ne_zero.2 hz))
    (Finset.single_le_sum (f := fun a => (‖z - a‖ ^ 2)⁻¹) (fun _ _ => by positivity) ha)

theorem exists_norm_sub_le (hX : X.Nonempty) (hz : z ∉ X) :
    ∃ a ∈ X, ‖z - a‖ ≤ √X.card * scale X z := by
  obtain ⟨a, ha, hmin⟩ := X.exists_min_image (fun a => ‖z - a‖) hX
  refine ⟨a, ha, ?_⟩
  have hp := norm_sub_pos hz ha
  have h : density X z ≤ X.card * (‖z - a‖ ^ 2)⁻¹ := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun b hb =>
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (hmin b hb) 2)
  rw [density_eq hX hz] at h
  have hr := scale_pos hX hz
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp at h
  linarith

/-- The scale at a point is at most the one at another and their distance. -/
private theorem scale_le_add (hX : X.Nonempty) (hz : z ∉ X) (hw : w ∉ X) :
    scale X w ≤ scale X z + ‖z - w‖ := by
  have hr := scale_pos hX hz
  refine scale_le_of_density (by positivity) ?_
  have h : ∀ a ∈ X, scale X z ^ 2 / (scale X z + ‖z - w‖) ^ 2 * (‖z - a‖ ^ 2)⁻¹ ≤
      (‖w - a‖ ^ 2)⁻¹ := by
    intro a ha
    have h1 := norm_sub_pos hz ha
    have h2 := norm_sub_pos hw ha
    have h3 : scale X z ≤ ‖z - a‖ := scale_le ha fun h => hz (h ▸ ha)
    have h4 : scale X z * ‖w - a‖ ≤ (scale X z + ‖z - w‖) * ‖z - a‖ := by
      have h5 : ‖w - a‖ ≤ ‖z - w‖ + ‖z - a‖ := by
        rw [← norm_sub_rev w z]
        exact norm_sub_le_norm_sub_add_norm_sub w z a
      nlinarith [norm_nonneg (z - w)]
    rw [← inv_pow, ← inv_pow, ← div_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← div_eq_mul_inv, div_div, ← one_div, div_le_div_iff₀ (by positivity) h2]
    linarith
  calc ((scale X z + ‖z - w‖) ^ 2)⁻¹
      = scale X z ^ 2 / (scale X z + ‖z - w‖) ^ 2 * density X z := by
        rw [density_eq hX hz]
        field_simp
    _ ≤ density X w := by
        rw [density, density, Finset.mul_sum]
        exact Finset.sum_le_sum h

/-- The scale is Lipschitz with the constant one. -/
theorem abs_scale_sub_le (hX : X.Nonempty) (hz : z ∉ X) (hw : w ∉ X) :
    |scale X z - scale X w| ≤ ‖z - w‖ := by
  have h1 := scale_le_add hX hz hw
  have h2 := scale_le_add hX hw hz
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem contDiffAt_scale (hX : X.Nonempty) (hz : z ∉ X) : ContDiffAt ℝ ∞ (scale X) z := by
  have h : ContDiffAt ℝ ∞ (density X) z :=
    ContDiffAt.sum fun a ha => ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).inv
      (pow_pos (norm_sub_pos hz ha) 2).ne'
  exact (h.sqrt (density_pos hX hz).ne').inv (Real.sqrt_pos.2 (density_pos hX hz)).ne'

theorem norm_fderiv_scale_le (hX : X.Nonempty) (hz : z ∉ X) : ‖fderiv ℝ (scale X) z‖ ≤ 1 := by
  refine norm_fderiv_le_of_lip' ℝ zero_le_one ?_
  filter_upwards [X.finite_toSet.isClosed.isOpen_compl.mem_nhds (x := z) (by simpa using hz)]
    with w hw
  rw [one_mul]
  exact abs_scale_sub_le hX (by simpa using hw) hz

theorem density_image {c : ℝ} (hc : c ≠ 0) (b : ℝ) (z : ℂ) :
    density (X.image fun a => c * a + b) (c * z + b) = (c ^ 2)⁻¹ * density X z := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  rw [density, density, Finset.sum_image fun a _ a' _ h => mul_left_cancel₀ hc'
    (add_right_cancel h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (c * z + b - (c * a + b) : ℂ) = c * (z - a) by ring, norm_mul, Complex.norm_real,
    mul_pow, Real.norm_eq_abs, sq_abs, mul_inv]

/-- The scale is equivariant under real affine maps. -/
theorem scale_image {c : ℝ} (hc : 0 < c) (b : ℝ) (z : ℂ) :
    scale (X.image fun a => c * a + b) (c * z + b) = c * scale X z := by
  rw [scale, scale, density_image hc.ne', Real.sqrt_mul (by positivity), mul_inv, Real.sqrt_inv,
    inv_inv, Real.sqrt_sq hc.le]

/-- The set of points where the scale lies between two positive bounds is compact in the half plane
without the marked points. -/
theorem isCompact_scale (hX : IsMarking X) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCompact {z ∈ upperHalf \ X | a ≤ scale X z ∧ scale X z ≤ b} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hT : IsClosed {z : ℂ | 0 ≤ z.im ∧ ∀ x ∈ X, a ≤ ‖z - x‖} := by
      have h : {z : ℂ | 0 ≤ z.im ∧ ∀ x ∈ X, a ≤ ‖z - x‖} =
          {z | 0 ≤ z.im} ∩ ⋂ x ∈ X, {z | a ≤ ‖z - x‖} := by
        ext
        simp
      rw [h]
      exact (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_biInter fun x _ => isClosed_le continuous_const (by fun_prop))
    have hne {z : ℂ} (hz : ∀ x ∈ X, a ≤ ‖z - x‖) : z ∉ X := fun h => by
      simpa using ha.trans_le (hz z h)
    have hc : ContinuousOn (scale X) {z : ℂ | 0 ≤ z.im ∧ ∀ x ∈ X, a ≤ ‖z - x‖} := fun z hz =>
      (contDiffAt_scale hX.1 (hne hz.2)).continuousAt.continuousWithinAt
    convert hc.preimage_isClosed_of_isClosed hT (isClosed_Icc (a := a) (b := b)) using 1
    ext z
    refine ⟨fun h => ⟨⟨h.1.1, fun x hx => h.2.1.trans (scale_le hx ?_)⟩, h.2⟩,
      fun h => ⟨⟨h.1.1, hne h.1.2⟩, h.2⟩⟩
    rintro rfl
    exact h.1.2 hx
  · refine ((Bornology.isBounded_biUnion_finset X).2 fun x _ =>
      Metric.isBounded_closedBall (x := x) (r := √X.card * b)).subset fun z hz => ?_
    obtain ⟨x, hx, h⟩ := exists_norm_sub_le hX.1 (z := z) hz.1.2
    refine mem_biUnion (Finset.mem_coe.2 hx) (mem_closedBall_iff_norm.2 (h.trans ?_))
    exact mul_le_mul_of_nonneg_left hz.2.2 (Real.sqrt_nonneg _)

theorem uniqueDiffOn_upperHalf : UniqueDiffOn ℝ upperHalf := by
  refine uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ⟨Complex.I, ?_⟩
  rw [upperHalf, Complex.interior_setOfPred_le_im]
  simp

theorem isWeight_one : IsWeight X 0 fun _ => 1 where
  contDiffOn := contDiffOn_const
  pos _ _ := one_pos
  slope _ _ := by simp

/-- A weight is differentiable in the half plane. -/
theorem IsWeight.hasFDerivWithinAt {C : ℝ} {w : ℂ → ℝ} (hw : IsWeight X C w)
    (hz : z ∈ upperHalf \ X) :
    HasFDerivWithinAt w (fderivWithin ℝ w upperHalf z) upperHalf z := by
  refine DifferentiableWithinAt.hasFDerivWithinAt ?_
  refine ((hw.contDiffOn z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin ?_
  exact inter_mem_nhdsWithin _ (X.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2)

theorem IsWeight.mul (hX : IsMarking X) {C C' : ℝ} {v w : ℂ → ℝ} (hv : IsWeight X C v)
    (hw : IsWeight X C' w) : IsWeight X (C + C') fun z => v z * w z where
  contDiffOn := hv.contDiffOn.mul hw.contDiffOn
  pos z hz := mul_pos (hv.pos z hz) (hw.pos z hz)
  slope z hz := by
    rw [fderivWithin_fun_mul (uniqueDiffOn_upperHalf z hz.1)
      (hv.hasFDerivWithinAt hz).differentiableWithinAt
      (hw.hasFDerivWithinAt hz).differentiableWithinAt]
    have h1 := hv.slope z hz
    have h2 := hw.slope z hz
    have h3 := hv.pos z hz
    have h4 := hw.pos z hz
    have h5 := scale_pos hX.1 (z := z) hz.2
    calc scale X z * ‖v z • fderivWithin ℝ w upperHalf z + w z • fderivWithin ℝ v upperHalf z‖
        ≤ scale X z * (v z * ‖fderivWithin ℝ w upperHalf z‖ +
          w z * ‖fderivWithin ℝ v upperHalf z‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) h5.le
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h3.le, Real.norm_of_nonneg h4.le]
      _ ≤ (C + C') * (v z * w z) := by nlinarith

theorem IsWeight.rpow {C : ℝ} {w : ℂ → ℝ} (hw : IsWeight X C w) (s : ℝ) :
    IsWeight X (|s| * C) fun z => w z ^ s where
  contDiffOn := hw.contDiffOn.rpow_const_of_ne fun z hz => (hw.pos z hz).ne'
  pos z hz := Real.rpow_pos_of_pos (hw.pos z hz) s
  slope z hz := by
    have h1 := hw.pos z hz
    rw [((hw.hasFDerivWithinAt hz).rpow_const (.inl h1.ne')).fderivWithin
      (uniqueDiffOn_upperHalf z hz.1), norm_smul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos h1 _).le, Real.rpow_sub_one h1.ne']
    have h2 := mul_le_mul_of_nonneg_left (hw.slope z hz)
      (mul_nonneg (abs_nonneg s) (div_nonneg (Real.rpow_pos_of_pos h1 s).le h1.le))
    calc scale X z * (|s| * (w z ^ s / w z) * ‖fderivWithin ℝ w upperHalf z‖)
        = |s| * (w z ^ s / w z) * (scale X z * ‖fderivWithin ℝ w upperHalf z‖) := by ring
      _ ≤ |s| * (w z ^ s / w z) * (C * w z) := h2
      _ = |s| * C * w z ^ s := by field_simp

theorem isWeight_scale (hX : IsMarking X) : IsWeight X 1 (scale X) where
  contDiffOn _ hz := (contDiffAt_scale hX.1 hz.2).contDiffWithinAt
  pos _ hz := scale_pos hX.1 hz.2
  slope z hz := by
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_upperHalf z hz.1)
      ((contDiffAt_scale hX.1 hz.2).differentiableAt (by simp)), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_fderiv_scale_le hX.1 hz.2) (scale_pos hX.1 hz.2).le

/-- A weight varies by a bounded factor where the distance is at most half the scale. -/
theorem IsWeight.le_mul (hX : IsMarking X) {C : ℝ} {v : ℂ → ℝ} (hv : IsWeight X C v)
    (hz : z ∈ upperHalf \ X) (hw : w ∈ upperHalf) (h : ‖w - z‖ ≤ scale X z / 2) :
    v w ≤ Real.exp C * v z := by
  have hr := scale_pos hX.1 (z := z) hz.2
  have hmem {y : ℂ} (hy : ‖y - z‖ ≤ scale X z / 2) : y ∉ X := fun hyX => by
    have := scale_le (z := z) hyX (by rintro rfl; exact hz.2 hyX)
    rw [norm_sub_rev] at this
    linarith
  have hC : 0 ≤ C := by
    have h1 := (mul_nonneg hr.le (norm_nonneg _)).trans (hv.slope z hz)
    exact nonneg_of_mul_nonneg_left h1 (hv.pos z hz)
  set S := upperHalf ∩ Metric.closedBall z (scale X z / 2)
  have hS {y : ℂ} (hy : y ∈ S) : y ∈ upperHalf \ X :=
    ⟨hy.1, hmem (mem_closedBall_iff_norm.1 hy.2)⟩
  have hd (y : ℂ) (hy : y ∈ S) : HasFDerivWithinAt (fun y => Real.log (v y))
      ((v y)⁻¹ • fderivWithin ℝ v upperHalf y) S y :=
    ((hv.hasFDerivWithinAt (hS hy)).mono inter_subset_left).log (hv.pos y (hS hy)).ne'
  have hb (y : ℂ) (hy : y ∈ S) :
      ‖(v y)⁻¹ • fderivWithin ℝ v upperHalf y‖ ≤ C / (scale X z / 2) := by
    have h1 := hv.pos y (hS hy)
    have h2 := hv.slope y (hS hy)
    have h3 := (abs_sub_le_iff.1 (abs_scale_sub_le hX.1 hz.2 (hS hy).2)).1
    have h4 := mem_closedBall_iff_norm'.1 hy.2
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h1).le, inv_mul_eq_div, div_le_div_iff₀ h1
      (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h2
  have hconv : Convex ℝ S := (convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)
  have hzS : z ∈ S := ⟨hz.1, Metric.mem_closedBall_self (by positivity)⟩
  have hwS : w ∈ S := ⟨hw, mem_closedBall_iff_norm.2 h⟩
  have h1 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hzS hwS
  have h2 : C / (scale X z / 2) * ‖w - z‖ ≤ C := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h hC
  have h3 := (le_abs_self _).trans (h1.trans h2)
  rw [← Real.exp_log (hv.pos w (hS hwS)), ← Real.exp_log (hv.pos z hz), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end ScaledHalfPlane
