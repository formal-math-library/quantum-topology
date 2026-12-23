/-
The standard half tube between the feet of the standard 1-handle.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellSqueeze
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The standard half tube

The half tube `modelTube` is a diffeomorphism onto the half-space without the part of the axis
outside the segment between `-1` and `1`: its parameter at a point is the logarithm of the ratio of
the distances from `-1` and `1`.  So the gluing of the feet of the standard 1-handle, which
multiplies this ratio by `16`, is a translation of the tube.

## Main definitions

* `FurtherNotions.RelativeHandlebody.tubeTime`, `FurtherNotions.RelativeHandlebody.tubeOff`: the inverse of
  the half tube.

## Main results

* `FurtherNotions.RelativeHandlebody.isLocalDiffeomorph_modelTube`,
  `FurtherNotions.RelativeHandlebody.modelTube_injective`,
  `FurtherNotions.RelativeHandlebody.exists_modelTube_eq`: the half tube is a diffeomorphism onto its
  range.
* `FurtherNotions.RelativeHandlebody.modelTube_add_one`: the gluing of the feet translates the tube.
* `FurtherNotions.RelativeHandlebody.exists_modelFoot_false_iff`,
  `FurtherNotions.RelativeHandlebody.exists_modelFoot_true_iff`: the part of the tube in each foot.
* `FurtherNotions.RelativeHandlebody.halfInvert_modelTube`: the inversion inverts the cross-sections.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Coordinates along the axis and beside it -/

/-- The square of the norm in terms of the coordinate on the axis and the other three. -/
theorem norm_sq_eq_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 1 ^ 2 + ‖(axisSplit x).2‖ ^ 2 :=
  norm_sq_eq_axisSplit x

/-- The points of the half-space are determined by their coordinates along the axis and beside
it. -/
theorem ext_axisSplit {x y : EuclideanHalfSpace 4} (h : x.1 1 = y.1 1)
    (h' : (axisSplit x.1).2 = (axisSplit y.1).2) : x = y :=
  Subtype.ext (axisSplit.injective (Prod.ext h h'))

/-- The coordinates beside the axis of the point given by `t` and `y` are `y`. -/
theorem axisSplit_beside_snd (t : ℝ) (y : EuclideanHalfSpace 3) :
    (axisSplit (beside t y).1).2 = y.1 := by
  rw [axisSplit_apply]
  exact PiLp.ext fun i => by fin_cases i <;> rfl

/-- The inversion divides the coordinates beside the axis by the square of the norm. -/
theorem axisSplit_halfInvert_snd (x : EuclideanHalfSpace 4) :
    (axisSplit (halfInvert x).1).2 = (‖x.1‖ ^ 2)⁻¹ • (axisSplit x.1).2 := by
  rw [val_halfInvert, map_smul]
  rfl

/-! ### Distances in the tube -/

/-- The coordinate on the axis of a point of the standard half tube. -/
theorem modelTube_apply_one (s : ℝ) (w : EuclideanHalfSpace 3) : (modelTube s w).1 1 =
    (1 + ‖w.1‖ ^ 2) * ((16 ^ s / 4) ^ 2 - 1) /
      ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2) :=
  rfl

/-- The coordinates beside the axis of a point of the standard half tube. -/
theorem axisSplit_modelTube_snd (s : ℝ) (w : EuclideanHalfSpace 3) :
    (axisSplit (modelTube s w).1).2 =
      (4 * (16 ^ s / 4) / ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2)) • w.1 :=
  axisSplit_beside_snd _ _

/-- The square of the norm of a point of the standard half tube. -/
theorem norm_modelTube_sq (s : ℝ) (w : EuclideanHalfSpace 3) : ‖(modelTube s w).1‖ ^ 2 =
    ((16 ^ s / 4 - 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 + 1) ^ 2) /
      ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2) := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  rw [norm_sq_eq_apply_one, axisSplit_modelTube_snd, modelTube_apply_one, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  generalize (16 : ℝ) ^ s / 4 = a at *
  have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The square of the distance from the point `-1` of the axis. -/
theorem norm_modelTube_sq_add (s : ℝ) (w : EuclideanHalfSpace 3) :
    ‖(modelTube s w).1‖ ^ 2 + 1 + 2 * (modelTube s w).1 1 = 4 * (16 ^ s / 4) ^ 2 *
      ((1 + ‖w.1‖ ^ 2) / ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2)) := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  rw [norm_modelTube_sq, modelTube_apply_one]
  generalize (16 : ℝ) ^ s / 4 = a at *
  have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The square of the distance from the point `1` of the axis. -/
theorem norm_modelTube_sq_sub (s : ℝ) (w : EuclideanHalfSpace 3) :
    ‖(modelTube s w).1‖ ^ 2 + 1 - 2 * (modelTube s w).1 1 = 4 * ((1 + ‖w.1‖ ^ 2) /
      ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2)) := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  rw [norm_modelTube_sq, modelTube_apply_one]
  generalize (16 : ℝ) ^ s / 4 = a at *
  have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### The inverse of the tube -/

/-- The product of the distances from the points `-1` and `1` of the axis. -/
def focalProduct (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  √((‖x‖ ^ 2 + 1 + 2 * x 1) * (‖x‖ ^ 2 + 1 - 2 * x 1))

/-- The parameter of the half tube at a point. -/
def tubeTime (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.logb 16 (4 * (focalProduct x / (‖x‖ ^ 2 + 1 - 2 * x 1)))

/-- The point of the cross-section of the half tube at a point. -/
def tubeOff (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  (2 / (1 - ‖x‖ ^ 2 + focalProduct x)) • (axisSplit x).2

/-- The product of the distances of a point of the standard half tube from `-1` and `1`. -/
theorem focalProduct_modelTube (s : ℝ) (w : EuclideanHalfSpace 3) :
    focalProduct (modelTube s w).1 = 4 * (16 ^ s / 4) *
      ((1 + ‖w.1‖ ^ 2) / ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2)) := by
  rw [focalProduct, norm_modelTube_sq_add, norm_modelTube_sq_sub,
    ← Real.sqrt_sq (show 0 ≤ 4 * ((16 : ℝ) ^ s / 4) * ((1 + ‖w.1‖ ^ 2) /
      ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2)) by positivity)]
  ring_nf

/-- The parameter at a point of the standard half tube is its first coordinate. -/
theorem tubeTime_modelTube (s : ℝ) (w : EuclideanHalfSpace 3) :
    tubeTime (modelTube s w).1 = s := by
  have hD : 0 < (1 + ‖w.1‖ ^ 2) /
    ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2) := by positivity
  rw [tubeTime, focalProduct_modelTube, norm_modelTube_sq_sub, mul_div_mul_right _ _ hD.ne',
    mul_div_cancel_left₀ _ (by norm_num), mul_div_cancel₀ _ (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- The point of the cross-section at a point of the standard half tube is its second coordinate. -/
theorem tubeOff_modelTube (s : ℝ) (w : EuclideanHalfSpace 3) :
    tubeOff (modelTube s w).1 = w.1 := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  rw [tubeOff, focalProduct_modelTube, norm_modelTube_sq, axisSplit_modelTube_snd, smul_smul]
  generalize (16 : ℝ) ^ s / 4 = a at *
  have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
  have h : 1 - ((a - 1) ^ 2 + ‖w.1‖ ^ 2 * (a + 1) ^ 2) /
      ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2) + 4 * a * ((1 + ‖w.1‖ ^ 2) /
      ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2)) =
      8 * a / ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2) := by
    field_simp
    ring
  rw [h]
  convert one_smul ℝ w.1 using 2
  field_simp
  norm_num

/-- The half tube is injective. -/
theorem modelTube_injective {s s' : ℝ} {w w' : EuclideanHalfSpace 3}
    (h : modelTube s w = modelTube s' w') : s = s' ∧ w = w' :=
  ⟨by rw [← tubeTime_modelTube s w, h, tubeTime_modelTube], Subtype.ext (by
    rw [← tubeOff_modelTube s w, h, tubeOff_modelTube])⟩

/-- Off the part of the axis outside the segment the denominators in the inverse of the half tube
are positive. -/
theorem focalProduct_pos {x : EuclideanSpace ℝ (Fin 4)} (h : 1 ≤ |x 1| → (axisSplit x).2 ≠ 0) :
    0 < focalProduct x ∧ 0 < ‖x‖ ^ 2 + 1 - 2 * x 1 ∧ 0 < 1 - ‖x‖ ^ 2 + focalProduct x := by
  have hx : 1 ≤ |x 1| → 0 < ‖(axisSplit x).2‖ := fun h1 => norm_pos_iff.2 (h h1)
  have hr := norm_sq_eq_apply_one x
  have hP : 0 < ‖x‖ ^ 2 + 1 + 2 * x 1 := by
    rcases le_or_gt 1 |x 1| with h1 | h1
    · nlinarith [pow_pos (hx h1) 2, sq_nonneg (x 1 + 1)]
    · nlinarith [sq_nonneg ‖(axisSplit x).2‖, pow_pos (neg_lt_iff_pos_add.1 (abs_lt.1 h1).1) 2]
  have hQ : 0 < ‖x‖ ^ 2 + 1 - 2 * x 1 := by
    rcases le_or_gt 1 |x 1| with h1 | h1
    · nlinarith [pow_pos (hx h1) 2, sq_nonneg (x 1 - 1)]
    · nlinarith [sq_nonneg ‖(axisSplit x).2‖, pow_pos (sub_pos.2 (abs_lt.1 h1).2) 2]
  have hm : 0 < focalProduct x := Real.sqrt_pos.2 (mul_pos hP hQ)
  refine ⟨hm, hQ, ?_⟩
  rcases (norm_nonneg ((axisSplit x).2)).eq_or_lt with h0 | h0
  · have h1 : |x 1| < 1 := lt_of_not_ge fun h1 => (hx h1).ne h0
    rw [← h0] at hr
    nlinarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  · have : ‖x‖ ^ 2 - 1 < focalProduct x := Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos h0 2])
    linarith

private theorem tube_algebra {r t m : ℝ} (hQ : 0 < r + 1 - 2 * t) (hc : 0 < 1 - r + m)
    (hm : 0 < m) (hm2 : m ^ 2 = (r + 1 + 2 * t) * (r + 1 - 2 * t)) :
    (m / (r + 1 - 2 * t) + 1) ^ 2 +
        (2 / (1 - r + m)) ^ 2 * (r - t ^ 2) * (m / (r + 1 - 2 * t) - 1) ^ 2 =
      8 * m / ((r + 1 - 2 * t) * (1 - r + m)) ∧
    (1 + (2 / (1 - r + m)) ^ 2 * (r - t ^ 2)) * ((m / (r + 1 - 2 * t)) ^ 2 - 1) /
      (8 * m / ((r + 1 - 2 * t) * (1 - r + m))) = t := by
  have hn : (2 / (1 - r + m)) ^ 2 * (r - t ^ 2) = (m + r - 1) / (1 - r + m) := by
    field_simp
    linear_combination -hm2
  have hQ' := hQ.ne'
  have hc' := hc.ne'
  rw [hn]
  constructor
  · field_simp
    linear_combination 2 * m * hm2
  · have h : (m / (r + 1 - 2 * t)) ^ 2 = (r + 1 + 2 * t) / (r + 1 - 2 * t) := by
      rw [div_pow, hm2]
      field_simp
    rw [h]
    field_simp
    ring

/-- The points off the range are those of the axis outside the segment. -/
theorem exists_modelTube_eq {x : EuclideanHalfSpace 4}
    (h : ∀ t : ℝ, 1 ≤ |t| → beside t ⟨0, le_rfl⟩ ≠ x) : ∃ s w, modelTube s w = x := by
  obtain ⟨hm, hQ, hc⟩ := focalProduct_pos (x := x.1) fun h1 h0 =>
    h _ h1 (ext_axisSplit rfl ((axisSplit_beside_snd _ _).trans h0.symm))
  have ha : (16 : ℝ) ^ tubeTime x.1 / 4 = focalProduct x.1 / (‖x.1‖ ^ 2 + 1 - 2 * x.1 1) := by
    rw [tubeTime, Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      mul_div_cancel_left₀ _ (by norm_num)]
  have hn : ‖tubeOff x.1‖ ^ 2 =
      (2 / (1 - ‖x.1‖ ^ 2 + focalProduct x.1)) ^ 2 * (‖x.1‖ ^ 2 - x.1 1 ^ 2) := by
    rw [tubeOff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_eq_apply_one x.1]
    ring
  obtain ⟨h1, h2⟩ := tube_algebra hQ hc hm (Real.sq_sqrt (Real.sqrt_pos.1 hm).le)
  refine ⟨tubeTime x.1, ⟨tubeOff x.1, mul_nonneg (by positivity) x.2⟩, ext_axisSplit ?_ ?_⟩
  · rw [modelTube_apply_one, ha, hn, h1, h2]
  · rw [axisSplit_modelTube_snd, ha, hn, h1]
    change _ • _ • (axisSplit x.1).2 = _
    rw [smul_smul]
    convert one_smul ℝ ((axisSplit x.1).2) using 2
    field_simp
    norm_num

/-- The core of the half tube is the segment of the axis between `-1` and `1`. -/
theorem modelTube_zero_mem (s : ℝ) : ∃ t ∈ Ioo (-1 : ℝ) 1,
    modelTube s ⟨0, le_rfl⟩ = beside t ⟨0, le_rfl⟩ := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  refine ⟨(modelTube s ⟨0, le_rfl⟩).1 1, ?_, ext_axisSplit rfl ?_⟩
  · rw [modelTube_apply_one]
    generalize (16 : ℝ) ^ s / 4 = a at *
    simp only [norm_zero]
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
  · rw [axisSplit_modelTube_snd, axisSplit_beside_snd, smul_zero]

/-! ### The tube is a local diffeomorphism -/

/-- The standard half tube consists of the points that do not lie on the axis outside the open
segment between `-1` and `1`. -/
theorem mem_range_modelTube {x : EuclideanHalfSpace 4} :
    x ∈ range (fun q : ℝ × EuclideanHalfSpace 3 => modelTube q.1 q.2) ↔
      (1 ≤ |x.1 1| → (axisSplit x.1).2 ≠ 0) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨s, w⟩, rfl⟩ h h0
    obtain ⟨t, ht, e⟩ := modelTube_zero_mem s
    obtain rfl : w = ⟨0, le_rfl⟩ := by
      refine Subtype.ext ?_
      rw [← tubeOff_modelTube s w, tubeOff]
      exact smul_eq_zero_of_right _ h0
    change 1 ≤ |(modelTube s ⟨0, le_rfl⟩).1 1| at h
    rw [e] at h
    exact h.not_gt (abs_lt.2 ht)
  · obtain ⟨s, w, e⟩ := exists_modelTube_eq (x := x) fun t ht e =>
      h (e ▸ ht) (by rw [← e, axisSplit_beside_snd])
    exact ⟨(s, w), e⟩

/-- The standard half tube is open. -/
theorem isOpen_range_modelTube :
    IsOpen (range fun q : ℝ × EuclideanHalfSpace 3 => modelTube q.1 q.2) := by
  have h : range (fun q : ℝ × EuclideanHalfSpace 3 => modelTube q.1 q.2) =
      {x : EuclideanHalfSpace 4 | 1 ≤ |x.1 1| ∧ (axisSplit x.1).2 = 0}ᶜ := by
    ext x
    rw [mem_range_modelTube]
    simp
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 1 := by fun_prop
  rw [h, isOpen_compl_iff]
  exact (isClosed_le continuous_const (h1.comp continuous_subtype_val).abs).inter (isClosed_eq
    (continuous_snd.comp (axisSplit.continuous.comp continuous_subtype_val)) continuous_const)

/-- The standard half tube is a smooth map. -/
theorem contMDiff_val_modelTube : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡 4) ∞
    fun q : ℝ × EuclideanHalfSpace 3 => (modelTube q.1 q.2).1 := by
  have ha : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (16 : ℝ) ^ q.1 / 4 :=
    (contDiff_const.rpow contDiff_fst fun _ => by norm_num).div_const 4
  have hn : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ‖q.2‖ ^ 2 :=
    contDiff_snd.norm_sq ℝ
  have hD := ((ha.add (contDiff_const (c := 1))).pow 2).add
    (hn.mul ((ha.sub (contDiff_const (c := 1))).pow 2))
  have hD0 : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3),
      ((16 : ℝ) ^ q.1 / 4 + 1) ^ 2 + ‖q.2‖ ^ 2 * (16 ^ q.1 / 4 - 1) ^ 2 ≠ 0 :=
    fun q => by positivity
  have hc := ((contDiff_const (c := (4 : ℝ))).mul ha |>.div hD hD0).smul contDiff_snd
  have hF : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) => (!₂[y 0, t, y 1, y 2] :
        EuclideanSpace ℝ (Fin 4)))
      ((1 + ‖q.2‖ ^ 2) * ((16 ^ q.1 / 4) ^ 2 - 1) /
        ((16 ^ q.1 / 4 + 1) ^ 2 + ‖q.2‖ ^ 2 * (16 ^ q.1 / 4 - 1) ^ 2))
      ((4 * (16 ^ q.1 / 4) / ((16 ^ q.1 / 4 + 1) ^ 2 + ‖q.2‖ ^ 2 * (16 ^ q.1 / 4 - 1) ^ 2)) •
        q.2) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [contDiff_euclidean.1 hc 0,
      ((contDiff_const.add hn).mul ((ha.pow 2).sub contDiff_const)).div hD hD0,
      contDiff_euclidean.1 hc 1, contDiff_euclidean.1 hc 2]
  have h := hF.contMDiff.comp ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡∂ 3) (M := ℝ)
    (N := EuclideanHalfSpace 3)).prodMk_space (contMDiff_val_halfSpace.comp contMDiff_snd))
  exact h

/-- The half tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_modelTube : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 4) ∞
    fun q : ℝ × EuclideanHalfSpace 3 => modelTube q.1 q.2 := by
  set β : ℝ × EuclideanHalfSpace 3 → EuclideanHalfSpace 4 := fun q => modelTube q.1 q.2
  have hinj : Injective β := fun p q h => Prod.ext_iff.2 (modelTube_injective h)
  intro p
  refine isSmoothDomain_halfSpace.isLocalDiffeomorphAt (γ := invFun β) isOpen_univ
    isOpen_range_modelTube (fun q _ => mem_range_self q) (fun _ _ => mem_univ _)
    (fun q _ => leftInverse_invFun hinj q) (fun x hx => invFun_eq hx)
    contMDiff_val_modelTube.contMDiffOn (fun x hx => ?_) (mem_univ p)
  have hγ : ∀ᶠ z in 𝓝 x, (invFun β z).1 = tubeTime z.1 ∧ (invFun β z).2.1 = tubeOff z.1 := by
    filter_upwards [isOpen_range_modelTube.mem_nhds hx] with z hz
    have e := invFun_eq hz
    constructor
    · conv_rhs => rw [← e]
      exact (tubeTime_modelTube _ _).symm
    · conv_rhs => rw [← e]
      exact (tubeOff_modelTube _ _).symm
  obtain ⟨hm, hQ, hc⟩ := focalProduct_pos (mem_range_modelTube.1 hx)
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => 2 * x 1 :=
    contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1)
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 + 1 :=
    (contDiff_norm_sq ℝ).add contDiff_const
  have h3 : ContDiffAt ℝ ∞ focalProduct x.1 :=
    ((h2.add h1).mul (h2.sub h1)).contDiffAt.sqrt (Real.sqrt_pos.1 hm).ne'
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_)
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hγ.mono fun z hz => hz.1)
    refine ContMDiffAt.comp (g := tubeTime) x (ContDiffAt.contMDiffAt ?_)
      (contMDiff_val_halfSpace x)
    exact ((contDiffAt_const.mul (h3.div (h2.sub h1).contDiffAt hQ.ne')).log
      (mul_pos four_pos (div_pos hm hQ)).ne').div_const _
  · refine isSmoothDomain_halfSpace.lift _ _ x (ContMDiffAt.congr_of_eventuallyEq ?_
      (hγ.mono fun z hz => hz.2))
    refine ContMDiffAt.comp (g := tubeOff) x (ContDiffAt.contMDiffAt ?_)
      (contMDiff_val_halfSpace x)
    exact (contDiffAt_const.div ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.add h3)
      hc.ne').smul (contDiff_snd.comp axisSplit.contDiff).contDiffAt

/-! ### The feet -/

/-- The coordinates beside the axis in a foot of the standard 1-handle. -/
theorem axisSplit_modelFoot_snd (b : Bool) (v : EuclideanHalfSpace 4) :
    (axisSplit (modelFoot b v).1).2 = (8 / 15 : ℝ) • (axisSplit v.1).2 := by
  ext i
  fin_cases i <;> rfl

/-- The coordinate on the axis in a foot of the standard 1-handle. -/
theorem modelFoot_apply_one (b : Bool) (v : EuclideanHalfSpace 4) :
    (modelFoot b v).1 1 = (if b then 1 else -1) * (17 / 15 - 8 / 15 * v.1 1) :=
  rfl

/-- The feet are half-balls of radius `8 / 15` round the points `-17 / 15` and `17 / 15` of the
axis. -/
theorem norm_modelFoot_sq (b : Bool) (v : EuclideanHalfSpace 4) :
    ‖(modelFoot b v).1‖ ^ 2 + 1 - (if b then 34 / 15 else -34 / 15) * (modelFoot b v).1 1 =
      64 / 225 * (‖v.1‖ ^ 2 - 1) := by
  rw [norm_sq_eq_apply_one, norm_sq_eq_apply_one v.1, axisSplit_modelFoot_snd, modelFoot_apply_one,
    norm_smul, mul_pow]
  cases b <;> norm_num <;> ring

/-- The open half-ball of radius `1` in a foot of the standard 1-handle, described by an inequality
between the norm and the coordinate on the axis. -/
theorem exists_modelFoot_iff {b : Bool} {x : EuclideanHalfSpace 4} :
    (∃ v, ‖v.1‖ < 1 ∧ modelFoot b v = x) ↔
      ‖x.1‖ ^ 2 + 1 < (if b then 34 / 15 else -34 / 15) * x.1 1 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h := norm_modelFoot_sq b v
    have h1 := (sq_lt_one_iff₀ (norm_nonneg v.1)).2 hv
    linarith
  · intro h
    obtain ⟨v, rfl⟩ : ∃ v, modelFoot b v = x := by
      refine ⟨⟨!₂[15 / 8 * x.1 0, 17 / 8 - (if b then 1 else -1) * (15 / 8 * x.1 1),
        15 / 8 * x.1 2, 15 / 8 * x.1 3], mul_nonneg (by norm_num) x.2⟩, Subtype.ext ?_⟩
      ext i
      cases b <;> fin_cases i <;> simp [modelFoot] <;> ring
    have h1 := norm_modelFoot_sq b v
    exact ⟨v, (sq_lt_one_iff₀ (norm_nonneg _)).1 (by linarith), rfl⟩

/-- The half-ball of radius `1` in the first foot is the part `s < 0` of the half tube. -/
theorem exists_modelFoot_false_iff {s : ℝ} {w : EuclideanHalfSpace 3} :
    (∃ v, ‖v.1‖ < 1 ∧ modelFoot false v = modelTube s w) ↔ s < 0 := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  have hs : s < 0 ↔ (16 : ℝ) ^ s / 4 < 1 / 4 := by
    rw [div_lt_div_iff_of_pos_right (by norm_num), ← Real.rpow_zero 16,
      Real.rpow_lt_rpow_left_iff (by norm_num)]
  rw [exists_modelFoot_iff, norm_modelTube_sq, modelTube_apply_one, hs, ← sub_pos]
  generalize (16 : ℝ) ^ s / 4 = a at *
  have h : (if false = true then (34 / 15 : ℝ) else -34 / 15) * ((1 + ‖w.1‖ ^ 2) * (a ^ 2 - 1) /
      ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2)) - (((a - 1) ^ 2 + ‖w.1‖ ^ 2 * (a + 1) ^ 2) /
      ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2) + 1) = 64 / 15 * ((1 + ‖w.1‖ ^ 2) * (a + 1 / 4) /
      ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2)) * (1 / 4 - a) := by
    have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
    simp only [Bool.false_eq_true, if_false]
    field_simp
    ring
  rw [h, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- The half-ball of radius `1` in the second foot is the part `1 < s` of the half tube. -/
theorem exists_modelFoot_true_iff {s : ℝ} {w : EuclideanHalfSpace 3} :
    (∃ v, ‖v.1‖ < 1 ∧ modelFoot true v = modelTube s w) ↔ 1 < s := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  have hs : 1 < s ↔ 4 < (16 : ℝ) ^ s / 4 := by
    rw [lt_div_iff₀ (by norm_num), ← Real.rpow_lt_rpow_left_iff (x := 16) (by norm_num),
      Real.rpow_one]
    norm_num
  rw [exists_modelFoot_iff, norm_modelTube_sq, modelTube_apply_one, hs, ← sub_pos]
  generalize (16 : ℝ) ^ s / 4 = a at *
  have h : (if true = true then (34 / 15 : ℝ) else -34 / 15) * ((1 + ‖w.1‖ ^ 2) * (a ^ 2 - 1) /
      ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2)) - (((a - 1) ^ 2 + ‖w.1‖ ^ 2 * (a + 1) ^ 2) /
      ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2) + 1) = 4 / 15 * ((1 + ‖w.1‖ ^ 2) * (a + 4) /
      ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2)) * (a - 4) := by
    have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
    simp only [if_true]
    field_simp
    ring
  rw [h, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- The gluing of the feet is the translation by `1` in the tube. -/
theorem modelTube_add_one {s : ℝ} {w : EuclideanHalfSpace 3} {v : EuclideanHalfSpace 4}
    (h : modelTube s w = modelFoot false v) (hv : v.1 ≠ 0) :
    modelTube (s + 1) w = modelFoot true (halfInvert v) := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  have ha' : (16 : ℝ) ^ (s + 1) / 4 = 16 * (16 ^ s / 4) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  have h1 := norm_modelFoot_sq false v
  have h2 := modelFoot_apply_one false v
  have h3 := axisSplit_modelFoot_snd false v
  rw [← h, axisSplit_modelTube_snd] at h3
  rw [← h, modelTube_apply_one] at h2
  rw [← h, norm_modelTube_sq, modelTube_apply_one] at h1
  have hv2 : ‖v.1‖ ^ 2 =
      ((16 * (16 ^ s / 4) + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 * (16 ^ s / 4) - 1) ^ 2) /
      (16 * ((16 ^ s / 4 + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 ^ s / 4 - 1) ^ 2)) := by
    generalize (16 : ℝ) ^ s / 4 = a at *
    have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
    simp only [Bool.false_eq_true, if_false] at h1
    rw [eq_div_iff (by positivity)]
    field_simp at h1
    linarith
  have hn := pow_pos (norm_pos_iff.2 hv) 2
  rw [hv2] at hn
  refine ext_axisSplit ?_ ?_
  · rw [modelFoot_apply_one, val_halfInvert, PiLp.smul_apply, modelTube_apply_one, ha', smul_eq_mul,
      hv2]
    generalize (16 : ℝ) ^ s / 4 = a at *
    have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
    have hv1 : v.1 1 = 15 / 8 * ((1 + ‖w.1‖ ^ 2) * (a ^ 2 - 1) /
        ((a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2) + 17 / 15) := by
      rw [h2]
      simp only [Bool.false_eq_true, if_false]
      ring
    rw [hv1]
    simp only [if_true]
    have hD' : (16 * a + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 * a - 1) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · rw [axisSplit_modelFoot_snd, axisSplit_halfInvert_snd, axisSplit_modelTube_snd, ha', hv2,
      smul_comm, ← h3, smul_smul]
    generalize (16 : ℝ) ^ s / 4 = a at *
    have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
    have hD' : (16 * a + 1) ^ 2 + ‖w.1‖ ^ 2 * (16 * a - 1) ^ 2 ≠ 0 := by positivity
    congr 1
    field_simp

/-- The inversion of the half-space carries each cross-section of the half tube to itself, by the
inversion of the cross-section. -/
theorem halfInvert_modelTube {s : ℝ} {w : EuclideanHalfSpace 3} (hw : w.1 ≠ 0) :
    halfInvert (modelTube s w) =
      modelTube s ⟨(‖w.1‖ ^ 2)⁻¹ • w.1, mul_nonneg (by positivity) w.2⟩ := by
  have ha : 0 < (16 : ℝ) ^ s / 4 := by positivity
  have hn := norm_pos_iff.2 hw
  have hn' : ‖(‖w.1‖ ^ 2)⁻¹ • w.1‖ ^ 2 = (‖w.1‖ ^ 2)⁻¹ := by
    rw [norm_smul, mul_pow, norm_inv, norm_pow, norm_norm]
    field_simp
  refine ext_axisSplit ?_ ?_
  · rw [val_halfInvert, PiLp.smul_apply, norm_modelTube_sq, modelTube_apply_one,
      modelTube_apply_one, hn', smul_eq_mul]
    generalize (16 : ℝ) ^ s / 4 = a at *
    have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
    have hD' : (a - 1) ^ 2 + ‖w.1‖ ^ 2 * (a + 1) ^ 2 ≠ 0 := by positivity
    have hD'' : (a + 1) ^ 2 + (‖w.1‖ ^ 2)⁻¹ * (a - 1) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · rw [axisSplit_halfInvert_snd, norm_modelTube_sq, axisSplit_modelTube_snd,
      axisSplit_modelTube_snd, hn', smul_smul, smul_smul]
    generalize (16 : ℝ) ^ s / 4 = a at *
    have hD : (a + 1) ^ 2 + ‖w.1‖ ^ 2 * (a - 1) ^ 2 ≠ 0 := by positivity
    have hD' : (a - 1) ^ 2 + ‖w.1‖ ^ 2 * (a + 1) ^ 2 ≠ 0 := by positivity
    have hD'' : (a + 1) ^ 2 + (‖w.1‖ ^ 2)⁻¹ * (a - 1) ^ 2 ≠ 0 := by positivity
    congr 1
    field_simp
    ring

end FurtherNotions.RelativeHandlebody

end
