/-
Two great circles on the two-sphere: charts at their two crossing points, the arcs between the
crossings with their push-off curves, and the four regions.
-/
import Canon.Lemmas.HeegaardFloer.CliffordTorus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two great circles on the two-sphere

The two-sphere is the set of the pairs `(ζ, t)` of a complex and a real number with
`‖ζ‖ ^ 2 + t ^ 2 = 1`. The great circle `Im ζ = 0` and the great circle `Re ζ = 0` cross at the
two poles `(0, 1)` and `(0, -1)` and cut the sphere into four regions, one over each open quarter
of the `ζ`-plane; each region has two corners, one at each pole.

This file provides what is needed to read a cell code off this picture:

* `HeegaardFloer.polePoint`: the projection `(ζ, t) ↦ ζ` inverted on the upper hemisphere, and
  `HeegaardFloer.sphereFlip`, the symmetry that exchanges the poles and keeps both circles;
* `HeegaardFloer.sphereChart`: the charts around the two poles;
* `HeegaardFloer.sphereArc`: the four half circles from one pole to the other, with curves
  pushed off to the left;
* `HeegaardFloer.sphereQuarter`: the four regions, which are connected
  (`isPreconnected_sphereQuarter`), are the connected components of the complement of the
  circles (`connectedComponentIn_sphereQuarter`) and are open discs
  (`nonempty_homeomorph_sphereQuarter`).
-/

open Set Complex

namespace HeegaardFloer

/-- The point `z / max 1 ‖z‖` of the closed unit disc: `z` itself when `‖z‖ ≤ 1`. -/
noncomputable def clampUnit (z : ℂ) : ℂ := z / (max 1 ‖z‖ : ℝ)

theorem clampUnit_of_le {z : ℂ} (hz : ‖z‖ ≤ 1) : clampUnit z = z := by
  rw [clampUnit, max_eq_left hz, ofReal_one, div_one]

theorem norm_clampUnit_le (z : ℂ) : ‖clampUnit z‖ ≤ 1 := by
  have h : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  rw [clampUnit, norm_div, Complex.norm_real, Real.norm_of_nonneg h.le, div_le_one h]
  exact le_max_right _ _

theorem continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  refine Continuous.div continuous_id (by fun_prop) fun z => ?_
  exact_mod_cast (lt_max_of_lt_left (one_pos : (0 : ℝ) < 1)).ne'

/-- The point of the closed upper hemisphere over the point `z` of the unit disc. -/
noncomputable def polePoint (z : ℂ) : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} :=
  ⟨(clampUnit z, √(1 - ‖clampUnit z‖ ^ 2)), by
    have h := norm_clampUnit_le z
    change ‖clampUnit z‖ ^ 2 + √(1 - ‖clampUnit z‖ ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg (clampUnit z)])]
    ring⟩

theorem polePoint_coe {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (polePoint z : ℂ × ℝ) = (z, √(1 - ‖z‖ ^ 2)) := by
  change (clampUnit z, √(1 - ‖clampUnit z‖ ^ 2)) = _
  rw [clampUnit_of_le hz]

/-- A point of the open upper hemisphere is the point over its projection. -/
theorem polePoint_fst {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} (hq : 0 < (q : ℂ × ℝ).2) :
    polePoint (q : ℂ × ℝ).1 = q := by
  have h : ‖(q : ℂ × ℝ).1‖ ^ 2 + (q : ℂ × ℝ).2 ^ 2 = 1 := q.2
  have h1 : ‖(q : ℂ × ℝ).1‖ ≤ 1 := by nlinarith [norm_nonneg (q : ℂ × ℝ).1]
  refine Subtype.ext ?_
  rw [polePoint_coe h1]
  refine Prod.ext rfl ?_
  change √(1 - ‖(q : ℂ × ℝ).1‖ ^ 2) = (q : ℂ × ℝ).2
  rw [show 1 - ‖(q : ℂ × ℝ).1‖ ^ 2 = (q : ℂ × ℝ).2 ^ 2 by linarith, Real.sqrt_sq hq.le]

/-- The projection of a point of the open upper hemisphere lies in the open unit disc. -/
theorem norm_fst_lt_one {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} (hq : (q : ℂ × ℝ).2 ≠ 0) :
    ‖(q : ℂ × ℝ).1‖ < 1 := by
  have h : ‖(q : ℂ × ℝ).1‖ ^ 2 + (q : ℂ × ℝ).2 ^ 2 = 1 := q.2
  have h2 : 0 < (q : ℂ × ℝ).2 ^ 2 := by positivity
  nlinarith [norm_nonneg (q : ℂ × ℝ).1]

theorem continuous_polePoint : Continuous polePoint := by
  refine Continuous.subtype_mk ?_ _
  have := continuous_clampUnit
  fun_prop

/-- The symmetry `(ζ, t) ↦ (-conj ζ, -t)` of the sphere: it exchanges the two poles and maps each
of the two circles to itself. -/
noncomputable def sphereFlip (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} :=
  ⟨(-(starRingEnd ℂ) (q : ℂ × ℝ).1, -(q : ℂ × ℝ).2), by
    have h : ‖(q : ℂ × ℝ).1‖ ^ 2 + (q : ℂ × ℝ).2 ^ 2 = 1 := q.2
    change ‖-(starRingEnd ℂ) (q : ℂ × ℝ).1‖ ^ 2 + (-(q : ℂ × ℝ).2) ^ 2 = 1
    rw [norm_neg, RCLike.norm_conj, neg_sq]
    exact h⟩

theorem sphereFlip_fst (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    (sphereFlip q : ℂ × ℝ).1 = -(starRingEnd ℂ) (q : ℂ × ℝ).1 := rfl

theorem sphereFlip_snd (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    (sphereFlip q : ℂ × ℝ).2 = -(q : ℂ × ℝ).2 := rfl

theorem sphereFlip_sphereFlip (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    sphereFlip (sphereFlip q) = q := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [sphereFlip_fst, sphereFlip_fst, map_neg, Complex.conj_conj, neg_neg]
  · rw [sphereFlip_snd, sphereFlip_snd, neg_neg]

theorem continuous_sphereFlip : Continuous sphereFlip := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} => (q : ℂ × ℝ).1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} => (q : ℂ × ℝ).2 :=
    continuous_snd.comp continuous_subtype_val
  exact ((Complex.continuous_conj.comp h1).neg).prodMk h2.neg

/-- The symmetry applied `n` times: the identity for `n = 0`, the symmetry for `n = 1`. -/
theorem sphereFlip_iterate_iterate (n : ℕ) (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    sphereFlip^[n] (sphereFlip^[n] q) = q := by
  rw [← Function.iterate_add_apply,
    (show Function.Involutive sphereFlip from sphereFlip_sphereFlip).iterate_even
      (Even.add_self n)]
  rfl

theorem continuous_sphereFlip_iterate (n : ℕ) : Continuous sphereFlip^[n] :=
  continuous_sphereFlip.iterate n

/-- The chart around the pole `(0, 1)` (for `n = 0`) or around the pole `(0, -1)` (for `n = 1`):
on the open hemisphere around the pole it is the projection `(ζ, t) ↦ ζ`, after the symmetry
for the second pole, onto the open unit disc. -/
noncomputable def sphereChart (n : ℕ) :
    OpenPartialHomeomorph ↥(univ : Set {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) ℂ where
  toFun q := (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1
  invFun z := ⟨sphereFlip^[n] (polePoint z), mem_univ _⟩
  source := {q | 0 < (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2}
  target := Metric.ball 0 1
  map_source' q hq := by
    have h : ‖(sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1‖ ^ 2 +
        (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2 ^ 2 = 1 :=
      (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1})).2
    have hq' : 0 < (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2 := hq
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1]
  map_target' z hz := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    change 0 < (sphereFlip^[n] (sphereFlip^[n] (polePoint z)) : ℂ × ℝ).2
    rw [sphereFlip_iterate_iterate, polePoint_coe hz1.le]
    exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
  left_inv' q hq := by
    have h : ‖(sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1‖ ^ 2 +
        (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2 ^ 2 = 1 :=
      (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1})).2
    have hq' : 0 < (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2 := hq
    have h1 : ‖(sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1‖ ≤ 1 := by
      nlinarith [norm_nonneg
        (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1]
    have h2 : polePoint (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1 =
        sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) := by
      refine Subtype.ext ?_
      rw [polePoint_coe h1]
      refine Prod.ext rfl ?_
      change √(1 - ‖(sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1‖ ^ 2) =
        (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2
      rw [show 1 - ‖(sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1‖ ^ 2 =
        (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2 ^ 2 by linarith,
        Real.sqrt_sq hq'.le]
    refine Subtype.ext ?_
    change sphereFlip^[n] (polePoint
      (sphereFlip^[n] (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1) = _
    rw [h2, sphereFlip_iterate_iterate]
  right_inv' z hz := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    change (sphereFlip^[n] (sphereFlip^[n] (polePoint z)) : ℂ × ℝ).1 = z
    rw [sphereFlip_iterate_iterate, polePoint_coe hz1.le]
  open_source := isOpen_lt continuous_const (continuous_snd.comp (continuous_subtype_val.comp
    ((continuous_sphereFlip_iterate n).comp continuous_subtype_val)))
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (continuous_fst.comp (continuous_subtype_val.comp
    ((continuous_sphereFlip_iterate n).comp continuous_subtype_val))).continuousOn
  continuousOn_invFun :=
    (((continuous_sphereFlip_iterate n).comp continuous_polePoint).subtype_mk _).continuousOn

theorem sphereChart_target (n : ℕ) : (sphereChart n).target = Metric.ball 0 1 := rfl

theorem sphereChart_symm_apply (n : ℕ) (z : ℂ) :
    (((sphereChart n).symm z : ↥(univ : Set {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1})) :
      {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) = sphereFlip^[n] (polePoint z) := rfl

section Circles

variable {a b : Fin 1 × Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}

/-- The circle `u ↦ (Re u, Im u)` on the sphere consists of the points `(ζ, t)` with `ζ` real. -/
theorem mem_range_sphere_lower
    (ha : ∀ q : Fin 1 × Circle, (a q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ), (q.2 : ℂ).im))
    (y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : y ∈ range a ↔ (y : ℂ × ℝ).1.im = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [ha]
    simp
  · intro h0
    have hy : ‖(y : ℂ × ℝ).1‖ ^ 2 + (y : ℂ × ℝ).2 ^ 2 = 1 := y.2
    have h1 : (y : ℂ × ℝ).1 = ((y : ℂ × ℝ).1.re : ℂ) := Complex.ext rfl (by simp [h0])
    have h2 : ‖(⟨(y : ℂ × ℝ).1.re, (y : ℂ × ℝ).2⟩ : ℂ)‖ = 1 := by
      rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hy
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linarith
    refine ⟨(0, ⟨⟨(y : ℂ × ℝ).1.re, (y : ℂ × ℝ).2⟩, mem_sphere_zero_iff_norm.2 h2⟩),
      Subtype.ext ?_⟩
    rw [ha]
    exact Prod.ext h1.symm rfl

/-- The circle `u ↦ (i Re u, Im u)` on the sphere consists of the points `(ζ, t)` with `ζ`
imaginary. -/
theorem mem_range_sphere_upper
    (hb : ∀ q : Fin 1 × Circle, (b q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ) * I, (q.2 : ℂ).im))
    (y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : y ∈ range b ↔ (y : ℂ × ℝ).1.re = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [hb]
    simp
  · intro h0
    have hy : ‖(y : ℂ × ℝ).1‖ ^ 2 + (y : ℂ × ℝ).2 ^ 2 = 1 := y.2
    have h1 : (y : ℂ × ℝ).1 = ((y : ℂ × ℝ).1.im : ℂ) * I := Complex.ext (by simp [h0]) (by simp)
    have h2 : ‖(⟨(y : ℂ × ℝ).1.im, (y : ℂ × ℝ).2⟩ : ℂ)‖ = 1 := by
      rw [h1, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hy
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linarith
    refine ⟨(0, ⟨⟨(y : ℂ × ℝ).1.im, (y : ℂ × ℝ).2⟩, mem_sphere_zero_iff_norm.2 h2⟩),
      Subtype.ext ?_⟩
    rw [hb]
    exact Prod.ext h1.symm rfl

end Circles

theorem sphereFlip_iterate_im (n : ℕ) (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    (sphereFlip^[n] q : ℂ × ℝ).1.im = (q : ℂ × ℝ).1.im := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, sphereFlip_fst]
    simp

theorem sphereFlip_iterate_re_eq_zero (n : ℕ) (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    (sphereFlip^[n] q : ℂ × ℝ).1.re = 0 ↔ (q : ℂ × ℝ).1.re = 0 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, sphereFlip_fst]
    simp

/-! ### The half circles between the poles -/

/-- The reflection `z ↦ -conj z` in the imaginary axis maps the direction `i ^ (2 - j)` to the
direction `i ^ j`. -/
theorem neg_conj_I_pow (j : ZMod 4) : -(starRingEnd ℂ) (I ^ (2 - j).val) = I ^ j.val := by
  have key : ∀ m n : ℕ, m < 4 → n < 4 → (m + n) % 4 = 2 → -(starRingEnd ℂ) (I ^ m) = I ^ n := by
    intro m n hm hn h
    interval_cases m <;> interval_cases n <;> simp_all [pow_succ]
  refine key _ _ (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← ZMod.val_add, sub_add_cancel]
  rfl

/-- The half circle that leaves the pole `(0, 1)` in the direction `i ^ j` and ends at the pole
`(0, -1)` (`s = 0`), and its push-off curves to the left (`0 < s`). -/
noncomputable def sphereArc (j : ZMod 4) (t s : ℝ) : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} :=
  ⟨(I ^ j.val * exp ((s / 2 : ℝ) * I) *
      (Real.sin (Real.pi * (s / 4 + t * (1 - s / 2))) : ℝ),
    Real.cos (Real.pi * (s / 4 + t * (1 - s / 2)))), by
    change ‖I ^ j.val * exp ((s / 2 : ℝ) * I) *
      (Real.sin (Real.pi * (s / 4 + t * (1 - s / 2))) : ℝ)‖ ^ 2 +
      Real.cos (Real.pi * (s / 4 + t * (1 - s / 2))) ^ 2 = 1
    rw [norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]⟩

theorem sphereArc_fst (j : ZMod 4) (t s : ℝ) :
    (sphereArc j t s : ℂ × ℝ).1 = I ^ j.val * exp ((s / 2 : ℝ) * I) *
      (Real.sin (Real.pi * (s / 4 + t * (1 - s / 2))) : ℝ) := rfl

theorem sphereArc_snd (j : ZMod 4) (t s : ℝ) :
    (sphereArc j t s : ℂ × ℝ).2 = Real.cos (Real.pi * (s / 4 + t * (1 - s / 2))) := rfl

theorem continuous_sphereArc (j : ZMod 4) : Continuous (Function.uncurry (sphereArc j)) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem sphereArc_zero_zero (j : ZMod 4) : sphereArc j 0 0 = polePoint 0 := by
  refine Subtype.ext ?_
  rw [polePoint_coe (by simp)]
  refine Prod.ext ?_ ?_
  · rw [sphereArc_fst]
    simp
  · rw [sphereArc_snd]
    simp

theorem sphereArc_one_zero (j : ZMod 4) : sphereArc j 1 0 = sphereFlip (polePoint 0) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [sphereArc_fst, sphereFlip_fst, polePoint_coe (by simp)]
    simp
  · rw [sphereArc_snd, sphereFlip_snd, polePoint_coe (by simp)]
    simp

/-- The point of the upper hemisphere over `r i ^ n` with `r = sin x`, for `cos x > 0`. -/
theorem polePoint_sin_mul_I_pow {x : ℝ} (hc : 0 < Real.cos x) (n : ℕ) :
    (polePoint ((Real.sin x : ℝ) * I ^ n) : ℂ × ℝ) = ((Real.sin x : ℝ) * I ^ n, Real.cos x) := by
  have hn : ‖((Real.sin x : ℝ) : ℂ) * I ^ n‖ = |Real.sin x| := by
    rw [norm_mul, norm_pow, norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [polePoint_coe (by rw [hn]; exact Real.abs_sin_le_one x), hn, sq_abs,
    show 1 - Real.sin x ^ 2 = Real.cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
    Real.sqrt_sq hc.le]

/-- Near its start the half circle is the radius of direction `i ^ j` of the chart at the first
pole. -/
theorem sphereArc_eq_of_lt (j : ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, sphereArc j t 0 = polePoint (r * I ^ j.val) := by
  have hpi := Real.pi_pos
  have h1 : 0 < Real.pi * t := mul_pos hpi ht.1
  have h2 : Real.pi * t < Real.pi / 2 := by nlinarith [ht.2]
  have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have hc : 0 < Real.cos (Real.pi * t) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  refine ⟨Real.sin (Real.pi * t), ⟨hs, by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]⟩,
    Subtype.ext ?_⟩
  rw [polePoint_sin_mul_I_pow hc]
  refine Prod.ext ?_ ?_
  · rw [sphereArc_fst, show Real.pi * (0 / 4 + t * (1 - 0 / 2)) = Real.pi * t by ring]
    simp only [zero_div, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  · rw [sphereArc_snd, show Real.pi * (0 / 4 + t * (1 - 0 / 2)) = Real.pi * t by ring]

/-- Near its end the half circle is the radius of direction `i ^ (2 - j)` of the chart at the
second pole. -/
theorem sphereArc_eq_of_gt (j : ZMod 4) {t : ℝ} (ht : t ∈ Ioo (1 - 1 / 2 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) 1, sphereArc j t 0 = sphereFlip (polePoint (r * I ^ (2 - j).val)) := by
  have hpi := Real.pi_pos
  have h1 : Real.pi / 2 < Real.pi * t := by nlinarith [ht.1]
  have h2 : Real.pi * t < Real.pi := by nlinarith [ht.2]
  have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
  have hs' : Real.sin (Real.pi * t) = Real.sin (Real.pi - Real.pi * t) :=
    (Real.sin_pi_sub _).symm
  have hc' : Real.cos (Real.pi * t) = -Real.cos (Real.pi - Real.pi * t) := by
    rw [Real.cos_pi_sub, neg_neg]
  have hc : 0 < Real.cos (Real.pi - Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨Real.sin (Real.pi - Real.pi * t), ⟨hs' ▸ hs,
    by nlinarith [Real.sin_sq_add_cos_sq (Real.pi - Real.pi * t)]⟩, Subtype.ext ?_⟩
  refine Prod.ext ?_ ?_
  · rw [sphereFlip_fst, polePoint_sin_mul_I_pow hc, sphereArc_fst, map_mul, Complex.conj_ofReal,
      ← mul_neg, neg_conj_I_pow, ← hs', show Real.pi * (0 / 4 + t * (1 - 0 / 2)) = Real.pi * t by
      ring]
    simp only [zero_div, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  · rw [sphereFlip_snd, polePoint_sin_mul_I_pow hc, sphereArc_snd,
      show Real.pi * (0 / 4 + t * (1 - 0 / 2)) = Real.pi * t by ring, hc']

/-- A push-off curve starts in the quarter `j` of the chart at the first pole. -/
theorem sphereArc_zero (j : ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ z : ℂ, (‖z‖ < 1 ∧ 0 < (z * (-I) ^ j.val).re ∧ 0 < (z * (-I) ^ j.val).im) ∧
      polePoint z = sphereArc j 0 s := by
  have hpi := Real.pi_pos
  have hpi2 := Real.two_le_pi
  have hx0 : 0 < Real.pi * (s / 4 + 0 * (1 - s / 2)) := by nlinarith [hs.1]
  have hx1 : Real.pi * (s / 4 + 0 * (1 - s / 2)) < Real.pi / 2 := by nlinarith [hs.2]
  have hsin : 0 < Real.sin (Real.pi * (s / 4 + 0 * (1 - s / 2))) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hcos : 0 < Real.cos (Real.pi * (s / 4 + 0 * (1 - s / 2))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hc2 : 0 < Real.cos (s / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs2 : 0 < Real.sin (s / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
  have h1 : (sphereArc j 0 s : ℂ × ℝ).1 * (-I) ^ j.val = exp ((s / 2 : ℝ) * I) *
      (Real.sin (Real.pi * (s / 4 + 0 * (1 - s / 2))) : ℝ) := by
    have h5 : I ^ j.val * (-I) ^ j.val = 1 := by
      rw [← mul_pow]
      simp
    rw [sphereArc_fst]
    linear_combination exp ((s / 2 : ℝ) * I) *
      (Real.sin (Real.pi * (s / 4 + 0 * (1 - s / 2))) : ℝ) * h5
  have hq : 0 < (sphereArc j 0 s : ℂ × ℝ).2 := hcos
  refine ⟨(sphereArc j 0 s : ℂ × ℝ).1, ⟨norm_fst_lt_one hq.ne', ?_, ?_⟩, polePoint_fst hq⟩
  · rw [h1, re_mul_ofReal, exp_ofReal_mul_I_re]
    positivity
  · rw [h1, im_mul_ofReal, exp_ofReal_mul_I_im]
    positivity

/-- A push-off curve ends in the quarter `1 - j` of the chart at the second pole. -/
theorem sphereArc_one (j : ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ z : ℂ, (‖z‖ < 1 ∧ 0 < (z * (-I) ^ (1 - j).val).re ∧ 0 < (z * (-I) ^ (1 - j).val).im) ∧
      sphereFlip (polePoint z) = sphereArc j 1 s := by
  have hpi := Real.pi_pos
  have hpi2 := Real.two_le_pi
  have hx : Real.pi * (s / 4 + 1 * (1 - s / 2)) = Real.pi - Real.pi * (s / 4) := by ring
  have hx0 : 0 < Real.pi * (s / 4) := by nlinarith [hs.1]
  have hx1 : Real.pi * (s / 4) < Real.pi / 2 := by nlinarith [hs.2]
  have hsin : 0 < Real.sin (Real.pi * (s / 4 + 1 * (1 - s / 2))) := by
    rw [hx, Real.sin_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hcos : 0 < -Real.cos (Real.pi * (s / 4 + 1 * (1 - s / 2))) := by
    rw [hx, Real.cos_pi_sub, neg_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hc2 : 0 < Real.cos (s / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs2 : 0 < Real.sin (s / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
  have h4 : (-I) ^ 4 = 1 := by
    rw [neg_pow, I_pow_four]
    norm_num
  have hI : -(starRingEnd ℂ) (I ^ j.val) = I ^ (1 - j).val * I := by
    have h := neg_conj_I_pow (2 - j)
    rw [sub_sub_cancel] at h
    rw [h, show (2 : ZMod 4) - j = (1 - j) + 1 by ring, pow_val_add_of_pow_four I_pow_four,
      show (1 : ZMod 4).val = 1 from rfl, pow_one]
  have h1 : (sphereFlip (sphereArc j 1 s) : ℂ × ℝ).1 * (-I) ^ (1 - j).val =
      I * (starRingEnd ℂ) (exp ((s / 2 : ℝ) * I)) *
        (Real.sin (Real.pi * (s / 4 + 1 * (1 - s / 2))) : ℝ) := by
    rw [sphereFlip_fst, sphereArc_fst, map_mul, map_mul, Complex.conj_ofReal, ← neg_mul,
      ← neg_mul, hI]
    have h5 : I ^ (1 - j).val * (-I) ^ (1 - j).val = 1 := by
      rw [← mul_pow]
      simp
    linear_combination I * (starRingEnd ℂ) (exp ((s / 2 : ℝ) * I)) *
      (Real.sin (Real.pi * (s / 4 + 1 * (1 - s / 2))) : ℝ) * h5
  have hq : 0 < (sphereFlip (sphereArc j 1 s) : ℂ × ℝ).2 := hcos
  refine ⟨(sphereFlip (sphereArc j 1 s) : ℂ × ℝ).1, ⟨norm_fst_lt_one hq.ne', ?_, ?_⟩, ?_⟩
  · rw [h1, re_mul_ofReal, I_mul_re, Complex.conj_im, neg_neg, exp_ofReal_mul_I_im]
    positivity
  · rw [h1, im_mul_ofReal, I_mul_im, Complex.conj_re, exp_ofReal_mul_I_re]
    positivity
  · rw [polePoint_fst hq, sphereFlip_sphereFlip]

/-- The push-off curves run off the two circles. -/
theorem sphereArc_re_ne_zero_and_im_ne_zero (j : ZMod 4) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    (sphereArc j t s : ℂ × ℝ).1.re ≠ 0 ∧ (sphereArc j t s : ℂ × ℝ).1.im ≠ 0 := by
  have hpi := Real.pi_pos
  have hpi2 := Real.two_le_pi
  have hx0 : 0 < Real.pi * (s / 4 + t * (1 - s / 2)) := by
    have : 0 < s / 4 + t * (1 - s / 2) := by nlinarith [ht.1, ht.2, hs.1, hs.2]
    positivity
  have hx1 : Real.pi * (s / 4 + t * (1 - s / 2)) < Real.pi := by
    have : s / 4 + t * (1 - s / 2) < 1 := by nlinarith [ht.1, ht.2, hs.1, hs.2]
    nlinarith
  have hsin : 0 < Real.sin (Real.pi * (s / 4 + t * (1 - s / 2))) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 hx1
  have hc2 : 0 < Real.cos (s / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs2 : 0 < Real.sin (s / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
  have h1 : (sphereArc j t s : ℂ × ℝ).1 * (-I) ^ j.val = exp ((s / 2 : ℝ) * I) *
      (Real.sin (Real.pi * (s / 4 + t * (1 - s / 2))) : ℝ) := by
    have h5 : I ^ j.val * (-I) ^ j.val = 1 := by
      rw [← mul_pow]
      simp
    rw [sphereArc_fst]
    linear_combination exp ((s / 2 : ℝ) * I) *
      (Real.sin (Real.pi * (s / 4 + t * (1 - s / 2))) : ℝ) * h5
  refine re_ne_zero_and_im_ne_zero_of_quarter (n := j.val) ?_ ?_
  · rw [h1, re_mul_ofReal, exp_ofReal_mul_I_re]
    positivity
  · rw [h1, im_mul_ofReal, exp_ofReal_mul_I_im]
    positivity

/-- Between the poles the half circle runs on one of the two circles and meets no pole. -/
theorem sphereArc_im_eq_zero_or_re_eq_zero (j : ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((sphereArc j t 0 : ℂ × ℝ).1.im = 0 ∨ (sphereArc j t 0 : ℂ × ℝ).1.re = 0) ∧
      (sphereArc j t 0 : ℂ × ℝ).1 ≠ 0 := by
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi ht.1) (by nlinarith [ht.2])
  have h1 : (sphereArc j t 0 : ℂ × ℝ).1 = ((Real.sin (Real.pi * t) : ℝ) : ℂ) * I ^ j.val := by
    rw [sphereArc_fst, show Real.pi * (0 / 4 + t * (1 - 0 / 2)) = Real.pi * t by ring]
    simp only [zero_div, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  rw [h1]
  refine ⟨?_, mul_ne_zero (by exact_mod_cast hsin.ne') (pow_ne_zero _ I_ne_zero)⟩
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · exact Or.inl ((im_ofReal_mul_I_pow_eq_zero_iff hsin.ne' j).2 h)
  · exact Or.inr ((re_ofReal_mul_I_pow_eq_zero_iff hsin.ne' j).2 h)

/-! ### The four regions -/

/-- The region of the sphere over the open quarter `j` of the `ζ`-plane: the points `(ζ, t)` for
which `ζ (-i) ^ j` has positive real and imaginary part. -/
def sphereQuarter (j : ZMod 4) : Set {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} :=
  {q | 0 < ((q : ℂ × ℝ).1 * (-I) ^ j.val).re ∧ 0 < ((q : ℂ × ℝ).1 * (-I) ^ j.val).im}

/-- A point off both circles lies in one of the four regions. -/
theorem exists_mem_sphereQuarter {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (hre : (q : ℂ × ℝ).1.re ≠ 0) (him : (q : ℂ × ℝ).1.im ≠ 0) : ∃ j, q ∈ sphereQuarter j := by
  rcases lt_or_gt_of_ne hre with h1 | h1 <;> rcases lt_or_gt_of_ne him with h2 | h2
  · refine ⟨2, ?_⟩
    simp only [sphereQuarter, mem_ofPred_eq, show (2 : ZMod 4).val = 2 from rfl]
    constructor <;> simp [pow_two] <;> linarith
  · refine ⟨1, ?_⟩
    simp only [sphereQuarter, mem_ofPred_eq, show (1 : ZMod 4).val = 1 from rfl]
    constructor <;> simp <;> linarith
  · refine ⟨3, ?_⟩
    simp only [sphereQuarter, mem_ofPred_eq, show (3 : ZMod 4).val = 3 from rfl]
    constructor <;> simp [pow_succ] <;> linarith
  · refine ⟨0, ?_⟩
    simp only [sphereQuarter, mem_ofPred_eq, ZMod.val_zero]
    constructor <;> simp <;> linarith

/-- The four regions are pairwise disjoint. -/
theorem sphereQuarter_unique {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} {j k : ZMod 4}
    (hj : q ∈ sphereQuarter j) (hk : q ∈ sphereQuarter k) : j = k := by
  have h4 : (-I) ^ 4 = 1 := by
    rw [neg_pow, I_pow_four]
    norm_num
  have h1 : (q : ℂ × ℝ).1 * (-I) ^ k.val =
      (q : ℂ × ℝ).1 * (-I) ^ j.val * (-I) ^ (k - j).val := by
    rw [mul_assoc, ← pow_val_add_of_pow_four h4, add_sub_cancel]
  have hk' : 0 < ((q : ℂ × ℝ).1 * (-I) ^ j.val * (-I) ^ (k - j).val).re ∧
      0 < ((q : ℂ × ℝ).1 * (-I) ^ j.val * (-I) ^ (k - j).val).im := by
    rw [← h1]
    exact hk
  have hj' : 0 < ((q : ℂ × ℝ).1 * (-I) ^ j.val).re ∧ 0 < ((q : ℂ × ℝ).1 * (-I) ^ j.val).im := hj
  have key : ∀ n : ℕ, n < 4 → ∀ w : ℂ, 0 < w.re → 0 < w.im → 0 < (w * (-I) ^ n).re →
      0 < (w * (-I) ^ n).im → n = 0 := by
    intro n hn w h1 h2 h3 h4
    interval_cases n
    · rfl
    · simp at h4
      linarith
    · simp [pow_two] at h3
      linarith
    · simp [pow_succ] at h3
      linarith
  have h0 := key _ (ZMod.val_lt (k - j)) _ hj'.1 hj'.2 hk'.1 hk'.2
  exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)).symm

/-- The points of the four regions lie off both circles. -/
theorem re_ne_zero_and_im_ne_zero_of_mem_sphereQuarter
    {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} {j : ZMod 4} (hq : q ∈ sphereQuarter j) :
    (q : ℂ × ℝ).1.re ≠ 0 ∧ (q : ℂ × ℝ).1.im ≠ 0 :=
  re_ne_zero_and_im_ne_zero_of_quarter hq.1 hq.2

/-- The part of the upper hemisphere over the quarter `j` of the unit disc lies in the region
`j`. -/
theorem polePoint_mem_sphereQuarter {z : ℂ} {j : ZMod 4} (hz : ‖z‖ < 1)
    (hre : 0 < (z * (-I) ^ j.val).re) (him : 0 < (z * (-I) ^ j.val).im) :
    polePoint z ∈ sphereQuarter j := by
  change 0 < ((polePoint z : ℂ × ℝ).1 * (-I) ^ j.val).re ∧
    0 < ((polePoint z : ℂ × ℝ).1 * (-I) ^ j.val).im
  rw [polePoint_coe hz.le]
  exact ⟨hre, him⟩

/-- The symmetry maps the region `j` to the region `1 - j`. -/
theorem sphereFlip_mem_sphereQuarter {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} {j : ZMod 4}
    (hq : q ∈ sphereQuarter j) : sphereFlip q ∈ sphereQuarter (1 - j) := by
  have h4 : (-I) ^ 4 = 1 := by
    rw [neg_pow, I_pow_four]
    norm_num
  have h5 : I ^ j.val * (-I) ^ j.val = 1 := by
    rw [← mul_pow]
    simp
  have h6 : (-I) ^ j.val * (-I) ^ (1 - j).val = -I := by
    rw [← pow_val_add_of_pow_four h4, add_sub_cancel, show (1 : ZMod 4).val = 1 from rfl, pow_one]
  have h1 : (sphereFlip q : ℂ × ℝ).1 * (-I) ^ (1 - j).val =
      (starRingEnd ℂ) ((q : ℂ × ℝ).1 * (-I) ^ j.val) * I := by
    rw [sphereFlip_fst, map_mul, map_pow, map_neg, conj_I, neg_neg]
    linear_combination ((starRingEnd ℂ) (q : ℂ × ℝ).1 * (-I) ^ (1 - j).val) * h5 -
      ((starRingEnd ℂ) (q : ℂ × ℝ).1 * I ^ j.val) * h6
  change 0 < ((sphereFlip q : ℂ × ℝ).1 * (-I) ^ (1 - j).val).re ∧
    0 < ((sphereFlip q : ℂ × ℝ).1 * (-I) ^ (1 - j).val).im
  rw [h1, mul_I_re, mul_I_im, Complex.conj_im, neg_neg, Complex.conj_re]
  exact ⟨hq.2, hq.1⟩

theorem mul_I_pow_mul_neg_I_pow (z : ℂ) (n : ℕ) : z * I ^ n * (-I) ^ n = z := by
  rw [mul_assoc, ← mul_pow]
  simp

theorem mul_neg_I_pow_mul_I_pow (z : ℂ) (n : ℕ) : z * (-I) ^ n * I ^ n = z := by
  rw [mul_assoc, ← mul_pow]
  simp

/-- Multiplication by a power of `-i` keeps the real and the imaginary part away from zero. -/
theorem re_ne_zero_and_im_ne_zero_mul_neg_I_pow {z : ℂ} (hre : z.re ≠ 0) (him : z.im ≠ 0)
    (n : ℕ) : (z * (-I) ^ n).re ≠ 0 ∧ (z * (-I) ^ n).im ≠ 0 := by
  have h : (-I) ^ n = I ^ (3 * n) := by rw [pow_mul, I_pow_three]
  rw [h]
  rcases abs_re_im_mul_I_pow z (3 * n) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨abs_ne_zero.1 (h1 ▸ abs_ne_zero.2 hre), abs_ne_zero.1 (h2 ▸ abs_ne_zero.2 him)⟩
  · exact ⟨abs_ne_zero.1 (h1 ▸ abs_ne_zero.2 him), abs_ne_zero.1 (h2 ▸ abs_ne_zero.2 hre)⟩

/-- A continuous real function without zeros on a preconnected set keeps its sign. -/
theorem pos_of_isPreconnected_of_ne_zero {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) {y z : X}
    (hy : y ∈ s) (hz : z ∈ s) (hpos : 0 < f y) : 0 < f z := by
  by_contra h
  obtain ⟨x, hx, hx0⟩ := hs.intermediate_value hz hy hf ⟨not_lt.1 h, hpos.le⟩
  exact h0 x hx hx0

/-- The point of the region `j` with the coordinates `p = (u, v)`: the point `(ζ, t)` with
`ζ (-i) ^ j = (1 + e ^ u i) / N` and `t = v / N`, where `N ^ 2 = 1 + e ^ (2 u) + v ^ 2`. -/
noncomputable def sphereQuarterPoint (j : ZMod 4) (p : ℝ × ℝ) :
    {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} :=
  ⟨((((1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
      ((Real.exp p.1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * I) * I ^ j.val,
    p.2 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2)), by
    have hN : 0 < 1 + Real.exp p.1 ^ 2 + p.2 ^ 2 := by positivity
    have hN' : √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
    change ‖(((1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
      ((Real.exp p.1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * I) * I ^ j.val‖ ^ 2 +
      (p.2 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2)) ^ 2 = 1
    rw [norm_mul, norm_pow, norm_I, one_pow, mul_one, Complex.sq_norm, Complex.normSq_add_mul_I,
      div_pow, div_pow, div_pow, Real.sq_sqrt hN.le]
    field_simp⟩

theorem sphereQuarterPoint_fst (j : ZMod 4) (p : ℝ × ℝ) :
    (sphereQuarterPoint j p : ℂ × ℝ).1 * (-I) ^ j.val =
      ((1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ((Real.exp p.1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) * I :=
  mul_I_pow_mul_neg_I_pow _ _

theorem sphereQuarterPoint_snd (j : ZMod 4) (p : ℝ × ℝ) :
    (sphereQuarterPoint j p : ℂ × ℝ).2 = p.2 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) := rfl

theorem sphereQuarterPoint_mem (j : ZMod 4) (p : ℝ × ℝ) :
    sphereQuarterPoint j p ∈ sphereQuarter j := by
  have hN : 0 < 1 + Real.exp p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hN' : 0 < √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.2 hN
  change 0 < ((sphereQuarterPoint j p : ℂ × ℝ).1 * (-I) ^ j.val).re ∧
    0 < ((sphereQuarterPoint j p : ℂ × ℝ).1 * (-I) ^ j.val).im
  rw [sphereQuarterPoint_fst]
  constructor
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    positivity
  · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    positivity

theorem continuous_sphereQuarterPoint (j : ZMod 4) : Continuous (sphereQuarterPoint j) := by
  refine Continuous.subtype_mk ?_ _
  have hN : ∀ p : ℝ × ℝ, √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) ≠ 0 := fun p =>
    (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : Continuous fun p : ℝ × ℝ => 1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) :=
    Continuous.div continuous_const (by fun_prop) hN
  have h2 : Continuous fun p : ℝ × ℝ => Real.exp p.1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) hN
  have h3 : Continuous fun p : ℝ × ℝ => p.2 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) hN
  exact (((Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)).mul continuous_const).prodMk h3

/-- A point `(ζ, t)` of the region `j` with `ζ (-i) ^ j = x + y i` has the coordinates
`(log (y / x), t / x)`. -/
theorem sphereQuarterPoint_log {j : ZMod 4} {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (hq : q ∈ sphereQuarter j) :
    sphereQuarterPoint j
      (Real.log (((q : ℂ × ℝ).1 * (-I) ^ j.val).im / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re),
        (q : ℂ × ℝ).2 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re) = q := by
  obtain ⟨hx, hy⟩ : 0 < ((q : ℂ × ℝ).1 * (-I) ^ j.val).re ∧
    0 < ((q : ℂ × ℝ).1 * (-I) ^ j.val).im := hq
  have h : ‖(q : ℂ × ℝ).1‖ ^ 2 + (q : ℂ × ℝ).2 ^ 2 = 1 := q.2
  have hn : ‖(q : ℂ × ℝ).1‖ ^ 2 = ((q : ℂ × ℝ).1 * (-I) ^ j.val).re ^ 2 +
      ((q : ℂ × ℝ).1 * (-I) ^ j.val).im ^ 2 := by
    have h0 := Complex.sq_norm ((q : ℂ × ℝ).1 * (-I) ^ j.val)
    rw [Complex.normSq_apply, norm_mul, norm_pow, norm_neg, norm_I, one_pow, mul_one] at h0
    rw [h0]
    ring
  have hM : 1 + (((q : ℂ × ℝ).1 * (-I) ^ j.val).im / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re) ^ 2 +
      ((q : ℂ × ℝ).2 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re) ^ 2 =
      (1 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re) ^ 2 := by
    field_simp
    linarith
  have hs : √(1 + Real.exp (Real.log (((q : ℂ × ℝ).1 * (-I) ^ j.val).im /
      ((q : ℂ × ℝ).1 * (-I) ^ j.val).re)) ^ 2 +
      ((q : ℂ × ℝ).2 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re) ^ 2) =
      1 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re := by
    rw [Real.exp_log (div_pos hy hx), hM, Real.sqrt_sq (by positivity)]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change (((1 / √(1 + Real.exp (Real.log (((q : ℂ × ℝ).1 * (-I) ^ j.val).im /
      ((q : ℂ × ℝ).1 * (-I) ^ j.val).re)) ^ 2 +
      ((q : ℂ × ℝ).2 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re) ^ 2) : ℝ) : ℂ) +
      ((Real.exp (Real.log (((q : ℂ × ℝ).1 * (-I) ^ j.val).im /
      ((q : ℂ × ℝ).1 * (-I) ^ j.val).re)) / √(1 + Real.exp (Real.log
      (((q : ℂ × ℝ).1 * (-I) ^ j.val).im / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re)) ^ 2 +
      ((q : ℂ × ℝ).2 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re) ^ 2) : ℝ) : ℂ) * I) * I ^ j.val =
      (q : ℂ × ℝ).1
    rw [hs, Real.exp_log (div_pos hy hx), one_div_one_div, div_div_div_cancel_right₀ hx.ne',
      div_one, Complex.re_add_im, mul_neg_I_pow_mul_I_pow]
  · change (q : ℂ × ℝ).2 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re /
      √(1 + Real.exp (Real.log (((q : ℂ × ℝ).1 * (-I) ^ j.val).im /
      ((q : ℂ × ℝ).1 * (-I) ^ j.val).re)) ^ 2 +
      ((q : ℂ × ℝ).2 / ((q : ℂ × ℝ).1 * (-I) ^ j.val).re) ^ 2) = (q : ℂ × ℝ).2
    rw [hs, div_div_div_cancel_right₀ hx.ne', div_one]

/-- The region `j` is homeomorphic to the plane. -/
noncomputable def sphereQuarterHomeomorph (j : ZMod 4) : ↥(sphereQuarter j) ≃ₜ ℝ × ℝ where
  toFun q :=
    (Real.log ((((q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1 * (-I) ^ j.val).im /
        (((q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1 * (-I) ^ j.val).re),
      ((q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2 /
        (((q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1 * (-I) ^ j.val).re)
  invFun p := ⟨sphereQuarterPoint j p, sphereQuarterPoint_mem j p⟩
  left_inv q := Subtype.ext (sphereQuarterPoint_log q.2)
  right_inv p := by
    have hN : 0 < √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h1 : ((sphereQuarterPoint j p : ℂ × ℝ).1 * (-I) ^ j.val).re =
        1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) := by
      rw [sphereQuarterPoint_fst]
      simp
    have h2 : ((sphereQuarterPoint j p : ℂ × ℝ).1 * (-I) ^ j.val).im =
        Real.exp p.1 / √(1 + Real.exp p.1 ^ 2 + p.2 ^ 2) := by
      rw [sphereQuarterPoint_fst]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
    refine Prod.ext ?_ ?_
    · change Real.log (((sphereQuarterPoint j p : ℂ × ℝ).1 * (-I) ^ j.val).im /
        ((sphereQuarterPoint j p : ℂ × ℝ).1 * (-I) ^ j.val).re) = p.1
      rw [h1, h2, div_div_div_cancel_right₀ hN.ne', div_one, Real.log_exp]
    · change (sphereQuarterPoint j p : ℂ × ℝ).2 /
        ((sphereQuarterPoint j p : ℂ × ℝ).1 * (-I) ^ j.val).re = p.2
      rw [h1, sphereQuarterPoint_snd, div_div_div_cancel_right₀ hN.ne', div_one]
  continuous_toFun := by
    have h1 : Continuous fun q : ↥(sphereQuarter j) =>
        (((q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1 * (-I) ^ j.val).re :=
      Complex.continuous_re.comp ((continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const)
    have h2 : Continuous fun q : ↥(sphereQuarter j) =>
        (((q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1 * (-I) ^ j.val).im :=
      Complex.continuous_im.comp ((continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const)
    have h3 : Continuous fun q : ↥(sphereQuarter j) =>
        ((q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hx : ∀ q : ↥(sphereQuarter j),
        (((q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : ℂ × ℝ).1 * (-I) ^ j.val).re ≠ 0 :=
      fun q => q.2.1.ne'
    exact ((h2.div h1 hx).log fun q => (div_pos q.2.2 q.2.1).ne').prodMk (h3.div h1 hx)
  continuous_invFun := (continuous_sphereQuarterPoint j).subtype_mk _

/-- The four regions are connected. -/
theorem isPreconnected_sphereQuarter (j : ZMod 4) : IsPreconnected (sphereQuarter j) := by
  have h : sphereQuarter j = range (sphereQuarterPoint j) := by
    ext q
    exact ⟨fun hq => ⟨_, sphereQuarterPoint_log hq⟩, fun ⟨p, hp⟩ => hp ▸ sphereQuarterPoint_mem j p⟩
  rw [h]
  exact isPreconnected_range (continuous_sphereQuarterPoint j)

/-- The four regions are open discs. -/
theorem nonempty_homeomorph_sphereQuarter (j : ZMod 4) :
    Nonempty (↥(sphereQuarter j) ≃ₜ ↥(Metric.ball (0 : ℂ) 1)) :=
  ⟨((sphereQuarterHomeomorph j).trans Complex.equivRealProdCLM.symm.toHomeomorph).trans
    Homeomorph.unitBall⟩

section Circles

variable {a b : Fin 1 × Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}

/-- The four regions lie off the two circles. -/
theorem sphereQuarter_subset
    (ha : ∀ q : Fin 1 × Circle, (a q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ), (q.2 : ℂ).im))
    (hb : ∀ q : Fin 1 × Circle, (b q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ) * I, (q.2 : ℂ).im))
    (j : ZMod 4) : sphereQuarter j ⊆ univ \ (range a ∪ range b) := by
  intro q hq
  have h := re_ne_zero_and_im_ne_zero_of_mem_sphereQuarter hq
  refine ⟨mem_univ _, ?_⟩
  rintro (h' | h')
  · exact h.2 ((mem_range_sphere_lower ha q).1 h')
  · exact h.1 ((mem_range_sphere_upper hb q).1 h')

/-- The four regions are the connected components of the complement of the two circles. -/
theorem connectedComponentIn_sphereQuarter
    (ha : ∀ q : Fin 1 × Circle, (a q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ), (q.2 : ℂ).im))
    (hb : ∀ q : Fin 1 × Circle, (b q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ) * I, (q.2 : ℂ).im))
    {j : ZMod 4} {y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} (hy : y ∈ sphereQuarter j) :
    connectedComponentIn (univ \ (range a ∪ range b)) y = sphereQuarter j := by
  refine Subset.antisymm (fun z hz => ?_)
    ((isPreconnected_sphereQuarter j).subset_connectedComponentIn hy
      (sphereQuarter_subset ha hb j))
  have hpre := isPreconnected_connectedComponentIn (F := univ \ (range a ∪ range b)) (x := y)
  have hyc : y ∈ connectedComponentIn (univ \ (range a ∪ range b)) y :=
    mem_connectedComponentIn (sphereQuarter_subset ha hb j hy)
  have hne : ∀ x ∈ connectedComponentIn (univ \ (range a ∪ range b)) y,
      ((x : ℂ × ℝ).1 * (-I) ^ j.val).re ≠ 0 ∧ ((x : ℂ × ℝ).1 * (-I) ^ j.val).im ≠ 0 := by
    intro x hx
    have hx' := connectedComponentIn_subset _ _ hx
    exact re_ne_zero_and_im_ne_zero_mul_neg_I_pow
      (fun h => hx'.2 (Or.inr ((mem_range_sphere_upper hb x).2 h)))
      (fun h => hx'.2 (Or.inl ((mem_range_sphere_lower ha x).2 h))) _
  have hc : Continuous fun x : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} =>
      (x : ℂ × ℝ).1 * (-I) ^ j.val :=
    (continuous_fst.comp continuous_subtype_val).mul continuous_const
  exact ⟨pos_of_isPreconnected_of_ne_zero hpre (Complex.continuous_re.comp hc).continuousOn
      (fun x hx => (hne x hx).1) hyc hz hy.1,
    pos_of_isPreconnected_of_ne_zero hpre (Complex.continuous_im.comp hc).continuousOn
      (fun x hx => (hne x hx).2) hyc hz hy.2⟩

end Circles

/-- Every quarter of the unit disc has a point. -/
theorem exists_norm_lt_one_and_quarter (n : ℕ) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ 0 < (z * (-I) ^ n).re ∧ 0 < (z * (-I) ^ n).im := by
  refine ⟨(((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) * I ^ n, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one, ← sq_lt_one_iff₀ (norm_nonneg _),
      Complex.sq_norm, Complex.normSq_add_mul_I]
    norm_num
  · rw [mul_I_pow_mul_neg_I_pow]
    simp
  · rw [mul_I_pow_mul_neg_I_pow]
    simp

/-- The two poles are the points `(ζ, t)` of the sphere with `ζ = 0`. -/
theorem fst_eq_zero_iff (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    (q : ℂ × ℝ).1 = 0 ↔ q = polePoint 0 ∨ q = sphereFlip (polePoint 0) := by
  have h0 : (polePoint 0 : ℂ × ℝ) = (0, 1) := by
    rw [polePoint_coe (by simp)]
    simp
  constructor
  · intro h
    have hq : ‖(q : ℂ × ℝ).1‖ ^ 2 + (q : ℂ × ℝ).2 ^ 2 = 1 := q.2
    rw [h, norm_zero] at hq
    have h1 : (q : ℂ × ℝ).2 = 1 ∨ (q : ℂ × ℝ).2 = -1 := by
      have : ((q : ℂ × ℝ).2 - 1) * ((q : ℂ × ℝ).2 + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h1 with h1 | h1
    · exact Or.inl (Subtype.ext (Prod.ext (by rw [h, h0]) (by rw [h1, h0])))
    · refine Or.inr (Subtype.ext (Prod.ext ?_ ?_))
      · rw [h, sphereFlip_fst, h0]
        simp
      · rw [h1, sphereFlip_snd, h0]
  · rintro (rfl | rfl)
    · rw [h0]
    · rw [sphereFlip_fst, h0]
      simp

/-- The two poles are distinct. -/
theorem polePoint_zero_ne_sphereFlip : polePoint 0 ≠ sphereFlip (polePoint 0) := by
  intro h
  have h0 : (polePoint 0 : ℂ × ℝ) = (0, 1) := by
    rw [polePoint_coe (by simp)]
    simp
  have h1 := congrArg (fun q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} => (q : ℂ × ℝ).2) h
  simp only [sphereFlip_snd, h0] at h1
  norm_num at h1

theorem sphereFlip_iterate_fst_eq_zero (n : ℕ) (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    (sphereFlip^[n] q : ℂ × ℝ).1 = 0 ↔ (q : ℂ × ℝ).1 = 0 := by
  rw [Complex.ext_iff, Complex.ext_iff, sphereFlip_iterate_im, zero_re,
    sphereFlip_iterate_re_eq_zero]

/-- For the two poles `p = 0, 1`: the symmetry after the chart map of `p` is the chart map of the
other pole. -/
theorem sphereFlip_iterate_sphereFlip (p : Fin 2)
    (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    sphereFlip^[p.val] (sphereFlip q) = sphereFlip^[(1 - p).val] q := by
  fin_cases p
  · rfl
  · exact sphereFlip_sphereFlip q

/-- The symmetry maps the region `j` to the region `1 - j`. -/
theorem sphereFlip_iterate_mem_sphereQuarter (p : Fin 2)
    {q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} {j : ZMod 4} (hq : q ∈ sphereQuarter j) :
    sphereFlip^[p.val] q ∈ sphereQuarter (if p = 0 then j else 1 - j) := by
  fin_cases p
  · exact hq
  · exact sphereFlip_mem_sphereQuarter hq

end HeegaardFloer
