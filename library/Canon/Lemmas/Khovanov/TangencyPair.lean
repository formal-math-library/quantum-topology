import Canon.Skein.Diagram.Curve
import Canon.Lemmas.Khovanov.SpaceCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UnitInterval

/-!
# Two circles and a push: the model of a tangency move

Two unit circles of space lie side by side over the plane: the southern one about the origin at
a height `e`, the northern one about `(0, 21/10)` at the height `0`.  A push of space, the
identity off the cylinder over a round disc, lifts the upper arc of the southern circle by `1/2`
in the plane, across the lower arc of the northern circle.  Before the push the circles have no
double point; after it they have two, `(± 3/5, 13/10)`, both inside the disc.

Everything is stated for the bare maps `ℝ → (ℝ × ℝ) × ℝ` and for the sets they define, so that
the examples for any definition of the tangency move can
build their diagrams from them.

* `pushFwd a`: the push of the line by `a`; `push t`: the push of space at time `t`, a
  homeomorphism that moves a point `((x, y), z)` along its `y`-line only, by an amount that
  vanishes at the height `0`, off `x² < 3/4` and off `0 < y < 2`.
* `disc`: the round disc of radius `29/20` about `(0, 21/20)`.  It meets each circle in a half
  circle, the parameters `[0, 1/2]`.
* `south e`, `north`, `lifted z`: the southern circle, the northern circle (run clockwise) and
  the pushed southern circle at the heights `z`; `base e` and `pair z` are the pairs before and
  after the push.  `push 1` carries `base e` to `pair (fun _ => e)` when `|e| ≥ 1`.
-/

open Real Set

open scoped ContDiff

namespace Khovanov.TangencyPair

open SpaceCurve

/-! ### A push of the line -/

/-- The push of the line by `a`: the points of `[1/2, 1]` move up by `a`, the points outside
`(0, 2)` stay, and the map is affine on `[0, 1/2]` and on `[1, 2]`. -/
def pushFwd (a y : ℝ) : ℝ := max y (min ((1 + 2 * a) * y) (min (y + a) ((1 - a) * y + 2 * a)))

/-- The inverse of the push by `a`, for `0 ≤ a < 1`. -/
noncomputable def pushInv (a y : ℝ) : ℝ :=
  min y (max (y / (1 + 2 * a)) (max (y - a) ((y - 2 * a) / (1 - a))))

theorem pushFwd_le_iff {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (x y : ℝ) :
    pushFwd a x ≤ y ↔ x ≤ pushInv a y := by
  have e1 : (1 + 2 * a) * x ≤ y ↔ x ≤ y / (1 + 2 * a) := by
    rw [le_div_iff₀ (by linarith), mul_comm]
  have e2 : x + a ≤ y ↔ x ≤ y - a := le_sub_iff_add_le.symm
  have e3 : (1 - a) * x + 2 * a ≤ y ↔ x ≤ (y - 2 * a) / (1 - a) := by
    rw [le_div_iff₀ (by linarith), mul_comm, le_sub_iff_add_le]
  rw [pushFwd, pushInv, max_le_iff, le_min_iff, min_le_iff, min_le_iff, le_max_iff, le_max_iff, e1,
    e2, e3]

theorem le_pushFwd_iff {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (x y : ℝ) :
    y ≤ pushFwd a x ↔ pushInv a y ≤ x := by
  have e1 : y ≤ (1 + 2 * a) * x ↔ y / (1 + 2 * a) ≤ x := by
    rw [div_le_iff₀ (by linarith), mul_comm]
  have e2 : y ≤ x + a ↔ y - a ≤ x := sub_le_iff_le_add.symm
  have e3 : y ≤ (1 - a) * x + 2 * a ↔ (y - 2 * a) / (1 - a) ≤ x := by
    rw [div_le_iff₀ (by linarith), mul_comm, sub_le_iff_le_add]
  rw [pushFwd, pushInv, le_max_iff, min_le_iff, le_min_iff, le_min_iff, max_le_iff, max_le_iff, e1,
    e2, e3]

theorem pushInv_pushFwd {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (y : ℝ) :
    pushInv a (pushFwd a y) = y :=
  le_antisymm ((le_pushFwd_iff h0 h1 _ _).1 le_rfl) ((pushFwd_le_iff h0 h1 _ _).1 le_rfl)

theorem pushFwd_pushInv {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (y : ℝ) :
    pushFwd a (pushInv a y) = y :=
  le_antisymm ((pushFwd_le_iff h0 h1 _ _).2 le_rfl) ((le_pushFwd_iff h0 h1 _ _).2 le_rfl)

theorem pushFwd_zero (y : ℝ) : pushFwd 0 y = y := by
  simp only [pushFwd, mul_zero, add_zero, one_mul, sub_zero, min_self, max_self]

theorem pushFwd_of_mem {a y : ℝ} (h0 : 0 ≤ a) (hy : 1 / 2 ≤ y) (hy' : y ≤ 1) :
    pushFwd a y = y + a := by
  rw [pushFwd, min_eq_left (a := y + a) (by nlinarith), min_eq_right (by nlinarith),
    max_eq_right (by linarith)]

theorem pushFwd_of_nonpos {a y : ℝ} (h0 : 0 ≤ a) (hy : y ≤ 0) : pushFwd a y = y :=
  max_eq_left ((min_le_left _ _).trans (by nlinarith))

theorem pushFwd_of_two_le {a y : ℝ} (h0 : 0 ≤ a) (hy : 2 ≤ y) : pushFwd a y = y :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by nlinarith)))

theorem continuous_pushFwd : Continuous fun p : ℝ × ℝ => pushFwd p.1 p.2 := by
  unfold pushFwd
  fun_prop

theorem continuous_pushInv {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x < 1) :
    Continuous fun x => pushInv (f x) (g x) := by
  unfold pushInv
  exact hg.min ((hg.div (by fun_prop) fun x => by linarith [h0 x]).max ((hg.sub hf).max
    ((hg.sub (by fun_prop)).div (by fun_prop) fun x => by linarith [h1 x])))

/-! ### The bump, the step and the disc -/

/-- The bump in the abscissa: `1` for `x² ≤ 1/2`, `0` for `x² ≥ 3/4`. -/
noncomputable def bump (x : ℝ) : ℝ := smoothTransition (3 - 4 * x ^ 2)

/-- The step: `0` for `s ≤ 0`, `1` for `s ≥ 1/2`. -/
noncomputable def step (s : ℝ) : ℝ := smoothTransition (2 * s)

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := smoothTransition.nonneg _

theorem bump_le_one (x : ℝ) : bump x ≤ 1 := smoothTransition.le_one _

theorem bump_eq_zero {x : ℝ} (h : 3 / 4 ≤ x ^ 2) : bump x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem bump_eq_one {x : ℝ} (h : x ^ 2 ≤ 1 / 2) : bump x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem contDiff_bump : ContDiff ℝ ∞ bump := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold bump
  fun_prop

theorem step_nonneg (s : ℝ) : 0 ≤ step s := smoothTransition.nonneg _

theorem step_le_one (s : ℝ) : step s ≤ 1 := smoothTransition.le_one _

theorem step_eq_zero {s : ℝ} (h : s ≤ 0) : step s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem step_eq_one {s : ℝ} (h : 1 / 2 ≤ s) : step s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem contDiff_step : ContDiff ℝ ∞ step := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold step
  fun_prop

/-- The disc of the move: the round disc of radius `29/20` about `(0, 21/20)`. -/
def disc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 21 / 20) ^ 2 ≤ (29 / 20) ^ 2}

/-- The chart `ℝ × ℝ → ℂ` reads the distance to the centre of the disc. -/
theorem norm_chart_sub_sq (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.toHomeomorph.symm p - (⟨0, 21 / 20⟩ : ℂ)‖ ^ 2 =
      p.1 ^ 2 + (p.2 - 21 / 20) ^ 2 := by
  rw [show Complex.equivRealProdCLM.toHomeomorph.symm p = (p.1 : ℂ) + p.2 * Complex.I from
    Complex.equivRealProdCLM_symm_apply p, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
    Complex.add_im, Complex.mul_im, zero_add, sub_zero]
  ring

theorem disc_eq : disc = Complex.equivRealProdCLM.toHomeomorph.symm ⁻¹'
    Metric.closedBall (⟨0, 21 / 20⟩ : ℂ) (29 / 20) := by
  ext p
  simp only [disc, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rw [← norm_chart_sub_sq, pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero]

theorem mem_interior_disc {p : ℝ × ℝ} :
    p ∈ interior disc ↔ p.1 ^ 2 + (p.2 - 21 / 20) ^ 2 < (29 / 20) ^ 2 := by
  rw [disc_eq, ← Homeomorph.preimage_interior, interior_closedBall _ (by norm_num)]
  simp only [mem_preimage, Metric.mem_ball, dist_eq_norm]
  rw [← norm_chart_sub_sq, pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero]

theorem mem_frontier_disc {p : ℝ × ℝ} :
    p ∈ frontier disc ↔ p.1 ^ 2 + (p.2 - 21 / 20) ^ 2 = (29 / 20) ^ 2 := by
  rw [disc_eq, ← Homeomorph.preimage_frontier, frontier_closedBall _ (by norm_num)]
  simp only [mem_preimage, mem_sphere_iff_norm]
  rw [← norm_chart_sub_sq]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).symm

theorem isClosedDisc_disc : CurveDiagram.IsClosedDisc (ℝ × ℝ) disc := by
  let E : ℂ ≃ₜ ℝ × ℝ := ((Homeomorph.smulOfNeZero (29 / 20 : ℝ) (by norm_num)).trans
    (Homeomorph.addRight (⟨0, 21 / 20⟩ : ℂ))).trans Complex.equivRealProdCLM.toHomeomorph
  refine ⟨fun z => E z, E.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  ext p
  rw [disc_eq]
  simp only [mem_range, Subtype.exists, Metric.mem_closedBall, mem_preimage, dist_eq_norm,
    sub_zero]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [E, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addRight, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num)]
    nlinarith [norm_nonneg z]
  · intro hp
    refine ⟨(29 / 20 : ℝ)⁻¹ • (Complex.equivRealProdCLM.toHomeomorph.symm p - ⟨0, 21 / 20⟩), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), inv_mul_le_iff₀ (by norm_num),
        mul_one]
      exact hp
    · simp only [E, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, smul_smul,
        Homeomorph.coe_addRight]
      rw [mul_inv_cancel₀ (by norm_num), one_smul, sub_add_cancel, Homeomorph.apply_symm_apply]

/-! ### The push of space -/

/-- The amount by which the push at time `t` lifts the plateau over the point `p`: all of
`t / 2` at the heights `z` with `|z| ≥ 1` over the points with `x² ≤ 1/2`, nothing at the
height `0`, nothing where the bump vanishes. -/
noncomputable def amount (t : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  t * (1 / 2) * bump p.1.1 * min 1 |p.2|

theorem continuous_amount : Continuous fun q : ℝ × ((ℝ × ℝ) × ℝ) => amount q.1 q.2 := by
  have h := contDiff_bump.continuous
  unfold amount
  fun_prop

theorem amount_nonneg {t : ℝ} (ht : 0 ≤ t) (p : (ℝ × ℝ) × ℝ) : 0 ≤ amount t p :=
  mul_nonneg (mul_nonneg (mul_nonneg ht (by norm_num)) (bump_nonneg _))
    (le_min zero_le_one (abs_nonneg _))

theorem amount_lt_one {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (p : (ℝ × ℝ) × ℝ) : amount t p < 1 := by
  have h1 : min 1 |p.2| ≤ 1 := min_le_left _ _
  have h2 : (0 : ℝ) ≤ min 1 |p.2| := le_min zero_le_one (abs_nonneg _)
  have h3 := bump_nonneg p.1.1
  have h4 := bump_le_one p.1.1
  have h5 : t * (1 / 2) * bump p.1.1 ≤ 1 / 2 := by nlinarith
  have h6 : 0 ≤ t * (1 / 2) * bump p.1.1 := by positivity
  unfold amount
  nlinarith

/-- The push of space at time `t`: the point `((x, y), z)` moves to `((x, y'), z)`, where `y'` is
the push of `y` by the amount at that point. -/
noncomputable def push (t : unitInterval) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun p := ((p.1.1, pushFwd (amount t p) p.1.2), p.2)
  invFun p := ((p.1.1, pushInv (amount t p) p.1.2), p.2)
  left_inv p := by
    change ((p.1.1, pushInv (amount t p) (pushFwd (amount t p) p.1.2)), p.2) = p
    rw [pushInv_pushFwd (amount_nonneg t.2.1 p) (amount_lt_one t.2.1 t.2.2 p)]
  right_inv p := by
    change ((p.1.1, pushFwd (amount t p) (pushInv (amount t p) p.1.2)), p.2) = p
    rw [pushFwd_pushInv (amount_nonneg t.2.1 p) (amount_lt_one t.2.1 t.2.2 p)]
  continuous_toFun := by
    have h : Continuous fun p : (ℝ × ℝ) × ℝ => amount t p :=
      continuous_amount.comp (continuous_const.prodMk continuous_id)
    exact ((continuous_fst.comp continuous_fst).prodMk (continuous_pushFwd.comp
      (h.prodMk (continuous_snd.comp continuous_fst)))).prodMk continuous_snd
  continuous_invFun := by
    have h : Continuous fun p : (ℝ × ℝ) × ℝ => amount t p :=
      continuous_amount.comp (continuous_const.prodMk continuous_id)
    exact ((continuous_fst.comp continuous_fst).prodMk (continuous_pushInv h
      (continuous_snd.comp continuous_fst) (amount_nonneg t.2.1)
      (amount_lt_one t.2.1 t.2.2))).prodMk continuous_snd

theorem push_apply (t : unitInterval) (p : (ℝ × ℝ) × ℝ) :
    push t p = ((p.1.1, pushFwd (amount t p) p.1.2), p.2) := rfl

/-- The pushes form a continuous family. -/
theorem continuous_push :
    Continuous fun q : unitInterval × ((ℝ × ℝ) × ℝ) => push q.1 q.2 := by
  have h : Continuous fun q : unitInterval × ((ℝ × ℝ) × ℝ) => amount q.1 q.2 :=
    continuous_amount.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
    (continuous_pushFwd.comp (h.prodMk (continuous_snd.comp (continuous_fst.comp
      continuous_snd))))).prodMk (continuous_snd.comp continuous_snd)

/-- The push at time `0` moves nothing. -/
theorem push_zero : push 0 = Homeomorph.refl _ := by
  ext p : 1
  rw [push_apply, show amount ((0 : unitInterval) : ℝ) p = 0 by
    simp only [amount, Set.Icc.coe_zero, zero_mul], pushFwd_zero]
  rfl

/-- The push moves no point over the complement of the open disc. -/
theorem push_of_notMem {p : (ℝ × ℝ) × ℝ} (h : p.1 ∉ interior disc) (t : unitInterval) :
    push t p = p := by
  have key : pushFwd (amount t p) p.1.2 = p.1.2 := by
    by_cases hb : 3 / 4 ≤ p.1.1 ^ 2
    · rw [show amount t p = 0 by simp only [amount, bump_eq_zero hb, mul_zero, zero_mul],
        pushFwd_zero]
    · rcases le_or_gt p.1.2 0 with h0 | h0
      · exact pushFwd_of_nonpos (amount_nonneg t.2.1 p) h0
      · rcases le_or_gt 2 p.1.2 with h2 | h2
        · exact pushFwd_of_two_le (amount_nonneg t.2.1 p) h2
        · exact absurd (mem_interior_disc.2 (by nlinarith)) h
  rw [push_apply, key]

/-! ### The three curves -/

/-- The gate of the push along the southern circle: `1` on the plateau, `0` on the lower half of
the circle and near its left and right ends. -/
noncomputable def gate (t : ℝ) : ℝ := bump (cos (2 * π * t)) * step (sin (2 * π * t))

/-- The southern circle: the unit circle about the origin, at height `e`. -/
noncomputable def south (e t : ℝ) : (ℝ × ℝ) × ℝ := ((cos (2 * π * t), sin (2 * π * t)), e)

/-- The northern circle: the unit circle about `(0, 21/10)`, at height `0`, run clockwise. -/
noncomputable def north (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((cos (2 * π * t), 21 / 10 - sin (2 * π * t)), 0)

/-- The southern circle after the push, at the heights `z`: in the plane, the upper arc of the
circle over `x² ≤ 1/2` is lifted by `1/2`. -/
noncomputable def lifted (z : ℝ → ℝ) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((cos (2 * π * t), sin (2 * π * t) + 1 / 2 * gate t), z t)

theorem gate_nonneg (t : ℝ) : 0 ≤ gate t := mul_nonneg (bump_nonneg _) (step_nonneg _)

theorem gate_le_one (t : ℝ) : gate t ≤ 1 :=
  mul_le_one₀ (bump_le_one _) (step_nonneg _) (step_le_one _)

theorem gate_of_sin_nonpos {t : ℝ} (h : sin (2 * π * t) ≤ 0) : gate t = 0 := by
  rw [gate, step_eq_zero h, mul_zero]

theorem gate_of_le_cos_sq {t : ℝ} (h : 3 / 4 ≤ cos (2 * π * t) ^ 2) : gate t = 0 := by
  rw [gate, bump_eq_zero h, zero_mul]

theorem gate_of_plateau {t : ℝ} (h : cos (2 * π * t) ^ 2 ≤ 1 / 2) (h' : 1 / 2 ≤ sin (2 * π * t)) :
    gate t = 1 := by
  rw [gate, bump_eq_one h, step_eq_one h', mul_one]

theorem contDiff_gate : ContDiff ℝ ∞ gate := by
  have h := contDiff_bump
  have h' := contDiff_step
  unfold gate
  fun_prop

theorem deriv_gate_of_lt_cos_sq {t : ℝ} (h : 3 / 4 < cos (2 * π * t) ^ 2) : deriv gate t = 0 := by
  have hev : gate =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ =>
      cos (2 * π * t) ^ 2)).mem_nhds h] with u hu
    exact gate_of_le_cos_sq (le_of_lt hu)
  rw [hev.deriv_eq, deriv_const]

theorem deriv_gate_of_plateau {t : ℝ} (h : cos (2 * π * t) ^ 2 < 1 / 2)
    (h' : 1 / 2 < sin (2 * π * t)) : deriv gate t = 0 := by
  have hev : gate =ᶠ[nhds t] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun t : ℝ => cos (2 * π * t) ^ 2)
      continuous_const).mem_nhds h, (isOpen_lt continuous_const (by fun_prop : Continuous
      fun t : ℝ => sin (2 * π * t))).mem_nhds h'] with u hu hu'
    exact gate_of_plateau (le_of_lt hu) (le_of_lt hu')
  rw [hev.deriv_eq, deriv_const]

theorem contDiff_south (e : ℝ) : ContDiff ℝ ∞ (south e) := by
  unfold south
  fun_prop

theorem contDiff_north : ContDiff ℝ ∞ north := by
  unfold north
  fun_prop

theorem contDiff_lifted {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ (lifted z) := by
  have h := contDiff_gate
  unfold lifted
  fun_prop

theorem gate_periodic : Function.Periodic gate 1 := fun t => by
  simp only [gate, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem south_periodic (e : ℝ) : Function.Periodic (south e) 1 := fun t => by
  simp only [south, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem north_periodic : Function.Periodic north 1 := fun t => by
  simp only [north, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem lifted_periodic {z : ℝ → ℝ} (hz : Function.Periodic z 1) :
    Function.Periodic (lifted z) 1 := fun t => by
  simp only [lifted, gate_periodic t, hz t, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem south_fst_eq {e s t : ℝ} (h : (south e s).1 = (south e t).1) : ∃ k : ℤ, t = s + k :=
  exists_int_of_cos_sin (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem north_fst_eq {s t : ℝ} (h : (north s).1 = (north t).1) : ∃ k : ℤ, t = s + k := by
  have h2 : 21 / 10 - sin (2 * π * s) = 21 / 10 - sin (2 * π * t) := congrArg Prod.snd h
  exact exists_int_of_cos_sin (congrArg Prod.fst h) (by linarith)

theorem lifted_fst_eq {z z' : ℝ → ℝ} {s t : ℝ} (h : (lifted z s).1 = (lifted z' t).1) :
    ∃ k : ℤ, t = s + k := by
  have hc : cos (2 * π * s) = cos (2 * π * t) := congrArg Prod.fst h
  have hs : sin (2 * π * s) + 1 / 2 * gate s = sin (2 * π * t) + 1 / 2 * gate t :=
    congrArg Prod.snd h
  refine exists_int_of_cos_sin hc ?_
  have h2 : sin (2 * π * s) ^ 2 = sin (2 * π * t) ^ 2 := by
    have e : cos (2 * π * s) ^ 2 = cos (2 * π * t) ^ 2 := by rw [hc]
    linarith [sin_sq_add_cos_sq (2 * π * s), sin_sq_add_cos_sq (2 * π * t)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e
  · exact e
  · rcases le_total 0 (sin (2 * π * t)) with h0 | h0
    · rw [gate_of_sin_nonpos (by linarith : sin (2 * π * s) ≤ 0)] at hs
      linarith [gate_nonneg t]
    · rw [gate_of_sin_nonpos h0] at hs
      linarith [gate_nonneg s]

theorem hasDerivAt_cos_angle (t : ℝ) :
    HasDerivAt (fun t : ℝ => cos (2 * π * t)) (-(2 * π) * sin (2 * π * t)) t :=
  (hasDerivAt_angle t).cos.congr_deriv (by ring)

theorem hasDerivAt_sin_angle (t : ℝ) :
    HasDerivAt (fun t : ℝ => sin (2 * π * t)) (2 * π * cos (2 * π * t)) t :=
  (hasDerivAt_angle t).sin.congr_deriv (by ring)

theorem hasDerivAt_south (e t : ℝ) : HasDerivAt (fun t => (south e t).1)
    (-(2 * π) * sin (2 * π * t), 2 * π * cos (2 * π * t)) t :=
  (hasDerivAt_cos_angle t).prodMk (hasDerivAt_sin_angle t)

theorem hasDerivAt_north (t : ℝ) : HasDerivAt (fun t => (north t).1)
    (-(2 * π) * sin (2 * π * t), -(2 * π * cos (2 * π * t))) t :=
  (hasDerivAt_cos_angle t).prodMk ((hasDerivAt_sin_angle t).const_sub (21 / 10))

theorem hasDerivAt_lifted (z : ℝ → ℝ) (t : ℝ) : HasDerivAt (fun t => (lifted z t).1)
    (-(2 * π) * sin (2 * π * t), 2 * π * cos (2 * π * t) + 1 / 2 * deriv gate t) t :=
  (hasDerivAt_cos_angle t).prodMk ((hasDerivAt_sin_angle t).add
    (((contDiff_gate.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul (1 / 2)))

/-- A vector `(-2π s, w)` with `s² + c² = 1` is not zero as soon as `w = ± 2π c` when `s = 0`. -/
theorem velocity_ne_zero {s c w : ℝ} (h : s ^ 2 + c ^ 2 = 1)
    (hw : s = 0 → w = 2 * π * c ∨ w = -(2 * π * c)) : (-(2 * π) * s, w) ≠ (0 : ℝ × ℝ) := by
  intro e
  have h1 : -(2 * π) * s = 0 := congrArg Prod.fst e
  have h2 : w = 0 := congrArg Prod.snd e
  have hs : s = 0 := (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (by positivity))
  have hc : c ^ 2 = 1 := by rw [hs] at h; linarith
  have hc' : 2 * π * c = 0 := by
    rcases hw hs with e' | e' <;> linarith
  have hc0 : c = 0 := (mul_eq_zero.1 hc').resolve_left (by positivity)
  rw [hc0] at hc
  norm_num at hc

theorem deriv_south_ne_zero (e t : ℝ) : deriv (fun t => (south e t).1) t ≠ 0 := by
  rw [(hasDerivAt_south e t).deriv]
  exact velocity_ne_zero (sin_sq_add_cos_sq _) fun _ => Or.inl rfl

theorem deriv_north_ne_zero (t : ℝ) : deriv (fun t => (north t).1) t ≠ 0 := by
  rw [(hasDerivAt_north t).deriv]
  exact velocity_ne_zero (sin_sq_add_cos_sq _) fun _ => Or.inr rfl

theorem deriv_lifted_ne_zero (z : ℝ → ℝ) (t : ℝ) : deriv (fun t => (lifted z t).1) t ≠ 0 := by
  rw [(hasDerivAt_lifted z t).deriv]
  refine velocity_ne_zero (sin_sq_add_cos_sq _) fun hs => Or.inl ?_
  have hc : cos (2 * π * t) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hs] at this
    linarith
  rw [deriv_gate_of_lt_cos_sq (by rw [hc]; norm_num), mul_zero, add_zero]

/-- The circles do not meet in the plane before the push. -/
theorem south_ne_north (e s t : ℝ) : (south e s).1 ≠ (north t).1 := by
  intro h
  have h2 : sin (2 * π * s) = 21 / 10 - sin (2 * π * t) := congrArg Prod.snd h
  linarith [sin_le_one (2 * π * s), sin_le_one (2 * π * t)]

/-- **Where the pushed circle meets the northern one**: at the two points of the plateau with
`sin = 4/5`, reached at the same parameter on both circles. -/
theorem lifted_eq_north {z : ℝ → ℝ} {s t : ℝ} (h : (lifted z s).1 = (north t).1) :
    sin (2 * π * s) = 4 / 5 ∧ sin (2 * π * t) = 4 / 5 ∧ cos (2 * π * t) = cos (2 * π * s) ∧
      cos (2 * π * s) ^ 2 = 9 / 25 ∧ gate s = 1 := by
  have hc : cos (2 * π * s) = cos (2 * π * t) := congrArg Prod.fst h
  have hs : sin (2 * π * s) + 1 / 2 * gate s = 21 / 10 - sin (2 * π * t) := congrArg Prod.snd h
  have h2 : sin (2 * π * s) ^ 2 = sin (2 * π * t) ^ 2 := by
    have e : cos (2 * π * s) ^ 2 = cos (2 * π * t) ^ 2 := by rw [hc]
    linarith [sin_sq_add_cos_sq (2 * π * s), sin_sq_add_cos_sq (2 * π * t)]
  have g0 := gate_nonneg s
  have g1 := gate_le_one s
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e
  · have hσ : 4 / 5 ≤ sin (2 * π * s) := by linarith
    have hc2 : cos (2 * π * s) ^ 2 ≤ 9 / 25 := by
      nlinarith [sin_sq_add_cos_sq (2 * π * s)]
    have hg : gate s = 1 := gate_of_plateau (by linarith) (by linarith)
    have hσ' : sin (2 * π * s) = 4 / 5 := by linarith
    refine ⟨hσ', e ▸ hσ', hc.symm, ?_, hg⟩
    have := sin_sq_add_cos_sq (2 * π * s)
    rw [hσ'] at this
    linarith
  · exfalso
    linarith

/-! ### The push carries the southern circle to the pushed one -/

theorem push_one_south {e : ℝ} (he : 1 ≤ |e|) (s : ℝ) :
    push 1 (south e s) = lifted (fun _ => e) s := by
  have ha : amount ((1 : unitInterval) : ℝ) (south e s) = 1 / 2 * bump (cos (2 * π * s)) := by
    simp only [amount, south, Set.Icc.coe_one, one_mul, min_eq_left he, mul_one]
  have hb := bump_nonneg (cos (2 * π * s))
  have key : pushFwd (1 / 2 * bump (cos (2 * π * s))) (sin (2 * π * s)) =
      sin (2 * π * s) + 1 / 2 * gate s := by
    by_cases h : 3 / 4 ≤ cos (2 * π * s) ^ 2
    · rw [bump_eq_zero h, mul_zero, pushFwd_zero, gate_of_le_cos_sq h, mul_zero, add_zero]
    · have h2 : 1 / 4 < sin (2 * π * s) ^ 2 := by
        linarith [sin_sq_add_cos_sq (2 * π * s), not_le.1 h]
      rcases le_or_gt (sin (2 * π * s)) 0 with h0 | h0
      · rw [pushFwd_of_nonpos (by positivity) h0, gate_of_sin_nonpos h0, mul_zero, add_zero]
      · have h12 : 1 / 2 ≤ sin (2 * π * s) := by nlinarith
        rw [pushFwd_of_mem (by positivity) h12 (sin_le_one _), gate, step_eq_one h12, mul_one]
  rw [push_apply, ha]
  exact congrArg (fun y => ((cos (2 * π * s), y), e)) key

theorem push_north (t : unitInterval) (s : ℝ) : push t (north s) = north s := by
  rw [push_apply, show amount (t : ℝ) (north s) = 0 by
    simp only [amount, north, abs_zero, min_eq_right zero_le_one, mul_zero], pushFwd_zero]

/-! ### The curves and the disc -/

theorem south_mem_disc_iff (e t : ℝ) : (south e t).1 ∈ disc ↔ 0 ≤ sin (2 * π * t) := by
  simp only [disc, south, mem_ofPred_eq]
  constructor <;> intro h <;> nlinarith [sin_sq_add_cos_sq (2 * π * t)]

theorem south_mem_interior_iff (e t : ℝ) :
    (south e t).1 ∈ interior disc ↔ 0 < sin (2 * π * t) := by
  rw [mem_interior_disc]
  simp only [south]
  constructor <;> intro h <;> nlinarith [sin_sq_add_cos_sq (2 * π * t)]

theorem south_mem_frontier_iff (e t : ℝ) :
    (south e t).1 ∈ frontier disc ↔ sin (2 * π * t) = 0 := by
  rw [mem_frontier_disc]
  simp only [south]
  constructor <;> intro h <;> nlinarith [sin_sq_add_cos_sq (2 * π * t)]

theorem north_mem_disc_iff (t : ℝ) : (north t).1 ∈ disc ↔ 0 ≤ sin (2 * π * t) := by
  simp only [disc, north, mem_ofPred_eq]
  constructor <;> intro h <;> nlinarith [sin_sq_add_cos_sq (2 * π * t)]

theorem north_mem_interior_iff (t : ℝ) : (north t).1 ∈ interior disc ↔ 0 < sin (2 * π * t) := by
  rw [mem_interior_disc]
  simp only [north]
  constructor <;> intro h <;> nlinarith [sin_sq_add_cos_sq (2 * π * t)]

theorem north_mem_frontier_iff (t : ℝ) : (north t).1 ∈ frontier disc ↔ sin (2 * π * t) = 0 := by
  rw [mem_frontier_disc]
  simp only [north]
  constructor <;> intro h <;> nlinarith [sin_sq_add_cos_sq (2 * π * t)]

theorem lifted_mem_disc_iff (z : ℝ → ℝ) (t : ℝ) :
    (lifted z t).1 ∈ disc ↔ 0 ≤ sin (2 * π * t) := by
  have g0 := gate_nonneg t
  have g1 := gate_le_one t
  constructor
  · intro h
    by_contra hs
    have hg := gate_of_sin_nonpos (le_of_lt (not_le.1 hs))
    simp only [disc, lifted, mem_ofPred_eq, hg, mul_zero, add_zero] at h
    nlinarith [sin_sq_add_cos_sq (2 * π * t)]
  · intro hs
    simp only [disc, lifted, mem_ofPred_eq]
    nlinarith [sin_sq_add_cos_sq (2 * π * t), mul_nonneg hs (by linarith : (0 : ℝ) ≤
      21 / 20 - 1 / 2 * gate t), mul_nonneg g0 (by linarith : (0 : ℝ) ≤ 21 / 20 - 1 / 4 * gate t)]

/-! ### Closed curves of period `1` and their upper halves -/

section Periodic

variable {f : ℝ → (ℝ × ℝ) × ℝ}

theorem apply_add_int (hf : Function.Periodic f 1) (t : ℝ) (k : ℤ) : f (t + k) = f t := by
  simpa only [mul_one] using hf.int_mul k t

/-- A parameter with `sin 2πt ≥ 0` may be taken in `[0, 1/2]`. -/
theorem exists_mem_Icc_of_sin_nonneg (hf : Function.Periodic f 1) {t : ℝ}
    (h : 0 ≤ sin (2 * π * t)) : ∃ u ∈ Icc (0 : ℝ) (1 / 2), f u = f t := by
  have e : Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, ?_⟩, by rw [e, apply_add_int hf]⟩
  by_contra hlt
  have h1 := Int.fract_lt_one t
  have hs : sin (2 * π * Int.fract t) = sin (2 * π * t) := by
    rw [Int.fract, mul_sub, show 2 * π * (⌊t⌋ : ℝ) = ⌊t⌋ * (2 * π) by ring,
      sin_sub_int_mul_two_pi]
  have hneg : sin (2 * π * Int.fract t) < 0 := by
    rw [← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos, not_le.1 hlt])
  linarith

/-- A parameter with `sin 2πt = 0` is `0` or `1/2` up to periods. -/
theorem eq_zero_or_half_of_sin_eq_zero (hf : Function.Periodic f 1) {t : ℝ}
    (h : sin (2 * π * t) = 0) : f t = f 0 ∨ f t = f (1 / 2) := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  have ht : t = n / 2 := by
    have : π * (2 * t - n) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left pi_ne_zero
    linarith
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · left
    rw [ht, show ((2 * m : ℤ) : ℝ) / 2 = 0 + (m : ℝ) by push_cast; ring, apply_add_int hf]
  · right
    rw [ht, show ((2 * m + 1 : ℤ) : ℝ) / 2 = 1 / 2 + (m : ℝ) by push_cast; ring, apply_add_int hf]

/-- The part of a closed curve over a set that holds its points with `sin 2πt ≥ 0` is the arc
of the parameters `[0, 1/2]`. -/
theorem range_inter_eq_image (hf : Function.Periodic f 1) {S : Set (ℝ × ℝ)}
    (h : ∀ t, (f t).1 ∈ S ↔ 0 ≤ sin (2 * π * t)) :
    (range fun t => (f t).1) ∩ S = (fun t => (f t).1) '' Icc 0 (1 / 2) := by
  ext p
  constructor
  · rintro ⟨⟨t, rfl⟩, hp⟩
    obtain ⟨u, hu, e⟩ := exists_mem_Icc_of_sin_nonneg hf ((h t).1 hp)
    exact ⟨u, hu, congrArg Prod.fst e⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, rfl⟩, (h u).2 (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, hu.1])
      (by nlinarith [pi_pos, hu.2]))⟩

/-- A curve with abscissa `cos 2πt` is injective in the plane on `[0, 1/2]`. -/
theorem injOn_of_fst (h : ∀ t, (f t).1.1 = cos (2 * π * t)) :
    InjOn (fun t => (f t).1) (Icc 0 (1 / 2)) := by
  intro s hs t ht e
  have e' : cos (2 * π * s) = cos (2 * π * t) := by
    rw [← h, ← h]
    exact congrArg Prod.fst e
  have := injOn_cos ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos, hs.2]⟩
    ⟨by nlinarith [pi_pos, ht.1], by nlinarith [pi_pos, ht.2]⟩ e'
  exact mul_left_cancel₀ (by positivity) this

end Periodic

/-! ### Pairs of closed curves -/

section Family

variable {f : Fin 2 → ℝ → (ℝ × ℝ) × ℝ}

/-- On a closed curve that is injective in the plane, two parameters over one point of the plane
give one point of space. -/
theorem eq_of_fst_eq (hp : ∀ i, Function.Periodic (f i) 1)
    (hi : ∀ i s t, (f i s).1 = (f i t).1 → ∃ k : ℤ, t = s + k) {i : Fin 2} {s t : ℝ}
    (h : (f i s).1 = (f i t).1) : f i s = f i t := by
  obtain ⟨k, rfl⟩ := hi i s t h
  exact (apply_add_int (hp i) s k).symm

theorem family_eq (hi : ∀ i s t, (f i s).1 = (f i t).1 → ∃ k : ℤ, t = s + k)
    (hn : ∀ s t, f 0 s ≠ f 1 t) : ∀ i j s t, f i s = f j t → i = j ∧ ∃ k : ℤ, t = s + k
  | 0, 0, s, t, h => ⟨rfl, hi 0 s t (congrArg Prod.fst h)⟩
  | 1, 1, s, t, h => ⟨rfl, hi 1 s t (congrArg Prod.fst h)⟩
  | 0, 1, s, t, h => absurd h (hn s t)
  | 1, 0, s, t, h => absurd h.symm (hn t s)

theorem family_no_triple (hp : ∀ i, Function.Periodic (f i) 1)
    (hi : ∀ i s t, (f i s).1 = (f i t).1 → ∃ k : ℤ, t = s + k) (i j k : Fin 2) (s t u : ℝ)
    (h : (f i s).1 = (f j t).1) (h' : (f i s).1 = (f k u).1) :
    f i s = f j t ∨ f i s = f k u ∨ f j t = f k u := by
  by_cases hij : i = j
  · subst hij
    exact Or.inl (eq_of_fst_eq hp hi h)
  · by_cases hik : i = k
    · subst hik
      exact Or.inr (Or.inl (eq_of_fst_eq hp hi h'))
    · have hjk : j = k := by
        have := Fin.val_ne_of_ne hij
        have := Fin.val_ne_of_ne hik
        exact Fin.ext (by omega)
      subst hjk
      exact Or.inr (Or.inr (eq_of_fst_eq hp hi (h.symm.trans h')))

end Family

/-- The two circles before the push: the southern one at height `e`, the northern one at
height `0`. -/
noncomputable def base (e : ℝ) : Fin 2 → ℝ → (ℝ × ℝ) × ℝ := ![south e, north]

/-- The two circles after the push, the pushed one at the heights `z`. -/
noncomputable def pair (z : ℝ → ℝ) : Fin 2 → ℝ → (ℝ × ℝ) × ℝ := ![lifted z, north]

section Base

variable (e : ℝ)

theorem base_smooth : ∀ i, ContDiff ℝ ∞ (base e i) :=
  Fin.forall_fin_two.2 ⟨contDiff_south e, contDiff_north⟩

theorem base_periodic : ∀ i, Function.Periodic (base e i) 1 :=
  Fin.forall_fin_two.2 ⟨south_periodic e, north_periodic⟩

theorem base_fst_eq : ∀ i s t, (base e i s).1 = (base e i t).1 → ∃ k : ℤ, t = s + k :=
  Fin.forall_fin_two.2 ⟨fun _ _ => south_fst_eq, fun _ _ => north_fst_eq⟩

theorem base_eq : ∀ i j s t, base e i s = base e j t → i = j ∧ ∃ k : ℤ, t = s + k :=
  family_eq (base_fst_eq e) fun s t h => south_ne_north e s t (congrArg Prod.fst h)

theorem base_deriv_ne_zero : ∀ i t, deriv (fun t => (base e i t).1) t ≠ 0 :=
  Fin.forall_fin_two.2 ⟨deriv_south_ne_zero e, deriv_north_ne_zero⟩

theorem base_no_triple : ∀ i j k s t u, (base e i s).1 = (base e j t).1 →
    (base e i s).1 = (base e k u).1 →
    base e i s = base e j t ∨ base e i s = base e k u ∨ base e j t = base e k u :=
  family_no_triple (base_periodic e) (base_fst_eq e)

/-- Before the push no point of the plane lies under two points of the circles. -/
theorem base_eq_of_fst_eq : ∀ i j s t, (base e i s).1 = (base e j t).1 → base e i s = base e j t
  | 0, 0, _, _, h => eq_of_fst_eq (base_periodic e) (base_fst_eq e) h
  | 1, 1, _, _, h => eq_of_fst_eq (base_periodic e) (base_fst_eq e) h
  | 0, 1, s, t, h => absurd h (south_ne_north e s t)
  | 1, 0, s, t, h => absurd h.symm (south_ne_north e t s)

theorem base_transverse (i j : Fin 2) (s t : ℝ) (h : (base e i s).1 = (base e j t).1)
    (hne : base e i s ≠ base e j t) :
    (deriv (fun t => (base e i t).1) s).1 * (deriv (fun t => (base e j t).1) t).2 -
      (deriv (fun t => (base e i t).1) s).2 * (deriv (fun t => (base e j t).1) t).1 ≠ 0 :=
  absurd (base_eq_of_fst_eq e i j s t h) hne

/-- **Before the push the two circles have no double point.** -/
theorem base_crossings :
    {x | ∃ i j s t, (base e i s).1 = x ∧ (base e j t).1 = x ∧ base e i s ≠ base e j t} = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨i, j, s, t, h, h', hne⟩ =>
    hne (base_eq_of_fst_eq e i j s t (h.trans h'.symm))

theorem base_finite :
    {x | ∃ i j s t, (base e i s).1 = x ∧ (base e j t).1 = x ∧ base e i s ≠ base e j t}.Finite := by
  rw [base_crossings]
  exact finite_empty

end Base

section Pair

variable {z : ℝ → ℝ}

theorem pair_smooth (hz : ContDiff ℝ ∞ z) : ∀ i, ContDiff ℝ ∞ (pair z i) :=
  Fin.forall_fin_two.2 ⟨contDiff_lifted hz, contDiff_north⟩

theorem pair_periodic (hz : Function.Periodic z 1) : ∀ i, Function.Periodic (pair z i) 1 :=
  Fin.forall_fin_two.2 ⟨lifted_periodic hz, north_periodic⟩

theorem pair_fst_eq (z : ℝ → ℝ) : ∀ i s t, (pair z i s).1 = (pair z i t).1 → ∃ k : ℤ, t = s + k :=
  Fin.forall_fin_two.2 ⟨fun _ _ => lifted_fst_eq, fun _ _ => north_fst_eq⟩

/-- The pushed circle and the northern one do not meet in space, when the heights `z` do not
vanish over the two points where they meet in the plane. -/
theorem lifted_ne_north (h0 : ∀ t, cos (2 * π * t) ^ 2 = 9 / 25 → z t ≠ 0) (s t : ℝ) :
    lifted z s ≠ north t := fun h =>
  h0 s (lifted_eq_north (congrArg Prod.fst h)).2.2.2.1 (congrArg Prod.snd h)

theorem pair_eq (h0 : ∀ t, cos (2 * π * t) ^ 2 = 9 / 25 → z t ≠ 0) :
    ∀ i j s t, pair z i s = pair z j t → i = j ∧ ∃ k : ℤ, t = s + k :=
  family_eq (pair_fst_eq z) (lifted_ne_north h0)

theorem pair_deriv_ne_zero (z : ℝ → ℝ) : ∀ i t, deriv (fun t => (pair z i t).1) t ≠ 0 :=
  Fin.forall_fin_two.2 ⟨deriv_lifted_ne_zero z, deriv_north_ne_zero⟩

theorem pair_no_triple (hz : Function.Periodic z 1) : ∀ i j k s t u,
    (pair z i s).1 = (pair z j t).1 → (pair z i s).1 = (pair z k u).1 →
    pair z i s = pair z j t ∨ pair z i s = pair z k u ∨ pair z j t = pair z k u :=
  family_no_triple (pair_periodic hz) (pair_fst_eq z)

/-- The velocities of the pushed circle and of the northern one where they meet in the plane:
`2π (-4/5, c)` and `2π (-4/5, -c)` with `c = ± 3/5`. -/
theorem deriv_of_lifted_eq_north {s t : ℝ} (h : (lifted z s).1 = (north t).1) :
    deriv (fun t => (lifted z t).1) s = (-(2 * π) * (4 / 5), 2 * π * cos (2 * π * s)) ∧
      deriv (fun t => (north t).1) t = (-(2 * π) * (4 / 5), -(2 * π * cos (2 * π * s))) ∧
      cos (2 * π * s) ≠ 0 := by
  obtain ⟨hs, ht, hc, hc2, -⟩ := lifted_eq_north h
  refine ⟨?_, ?_, fun e => ?_⟩
  · rw [(hasDerivAt_lifted z s).deriv, deriv_gate_of_plateau (by rw [hc2]; norm_num)
      (by rw [hs]; norm_num), hs, mul_zero, add_zero]
  · rw [(hasDerivAt_north t).deriv, ht, hc]
  · rw [e] at hc2
    norm_num at hc2

theorem pair_transverse (hz : Function.Periodic z 1) : ∀ i j s t,
    (pair z i s).1 = (pair z j t).1 → pair z i s ≠ pair z j t →
    (deriv (fun t => (pair z i t).1) s).1 * (deriv (fun t => (pair z j t).1) t).2 -
      (deriv (fun t => (pair z i t).1) s).2 * (deriv (fun t => (pair z j t).1) t).1 ≠ 0
  | 0, 0, _, _, h, hne => absurd (eq_of_fst_eq (pair_periodic hz) (pair_fst_eq z) h) hne
  | 1, 1, _, _, h, hne => absurd (eq_of_fst_eq (pair_periodic hz) (pair_fst_eq z) h) hne
  | 0, 1, s, t, h, _ => by
    obtain ⟨e1, e2, hc⟩ := deriv_of_lifted_eq_north (z := z) h
    have e1' : deriv (fun t => (pair z 0 t).1) s = _ := e1
    have e2' : deriv (fun t => (pair z 1 t).1) t = _ := e2
    rw [e1', e2']
    have hπ : π ≠ 0 := pi_ne_zero
    intro e
    apply hc
    have : π ^ 2 * cos (2 * π * s) = 0 := by
      simp only at e
      linarith
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hπ)
  | 1, 0, s, t, h, _ => by
    obtain ⟨e1, e2, hc⟩ := deriv_of_lifted_eq_north (z := z) h.symm
    have e1' : deriv (fun t => (pair z 0 t).1) t = _ := e1
    have e2' : deriv (fun t => (pair z 1 t).1) s = _ := e2
    rw [e1', e2']
    have hπ : π ≠ 0 := pi_ne_zero
    intro e
    apply hc
    have : π ^ 2 * cos (2 * π * t) = 0 := by
      simp only at e
      linarith
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hπ)

/-- Over `(c, 13/10)` with `c = ± 3/5` lie a point of the pushed circle and a point of the
northern one, at one parameter of `[0, 1/2]`. -/
theorem exists_crossing_param (z : ℝ → ℝ) {c : ℝ} (hc : c ^ 2 = 9 / 25) :
    ∃ t ∈ Icc (0 : ℝ) (1 / 2), cos (2 * π * t) = c ∧ (lifted z t).1 = (c, 13 / 10) ∧
      (north t).1 = (c, 13 / 10) := by
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  have hπ := pi_pos
  have e : 2 * π * (arccos c / (2 * π)) = arccos c := by field_simp
  have hcos : cos (2 * π * (arccos c / (2 * π))) = c := by rw [e, cos_arccos hc1 hc2]
  have hsin : sin (2 * π * (arccos c / (2 * π))) = 4 / 5 := by
    have h0 : 0 ≤ sin (arccos c) := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg c) (arccos_le_pi c)
    have h1 := sin_sq_add_cos_sq (arccos c)
    rw [cos_arccos hc1 hc2, hc] at h1
    rw [e]
    nlinarith
  refine ⟨arccos c / (2 * π), ⟨div_nonneg (arccos_nonneg c) (by positivity), ?_⟩, hcos, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [arccos_le_pi c]
  · have hg : gate (arccos c / (2 * π)) = 1 :=
      gate_of_plateau (by rw [hcos, hc]; norm_num) (by rw [hsin]; norm_num)
    simp only [lifted, hcos, hsin, hg, Prod.mk.injEq, true_and]
    norm_num
  · simp only [north, hcos, hsin, Prod.mk.injEq, true_and]
    norm_num

/-- The points of the plane under two points of the pushed pair are among `(± 3/5, 13/10)`. -/
theorem pair_crossings_subset (hz : Function.Periodic z 1) :
    {x | ∃ i j s t, (pair z i s).1 = x ∧ (pair z j t).1 = x ∧ pair z i s ≠ pair z j t} ⊆
      {(3 / 5, 13 / 10), (-3 / 5, 13 / 10)} := by
  have key : ∀ s t, (lifted z s).1 = (north t).1 →
      (lifted z s).1 ∈ ({(3 / 5, 13 / 10), (-3 / 5, 13 / 10)} : Set (ℝ × ℝ)) := by
    intro s t h
    obtain ⟨hs, -, -, hc2, hg⟩ := lifted_eq_north h
    have hc : cos (2 * π * s) = 3 / 5 ∨ cos (2 * π * s) = -(3 / 5) :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hc2]; norm_num)
    rcases hc with hc | hc
    · left
      simp only [lifted, hc, hs, hg, Prod.mk.injEq, true_and]
      norm_num
    · right
      simp only [lifted, hc, hs, hg]
      norm_num
  rintro x ⟨i, j, s, t, rfl, h, hne⟩
  match i, j, h, hne with
  | 0, 0, h, hne => exact absurd (eq_of_fst_eq (pair_periodic hz) (pair_fst_eq z) h.symm) hne
  | 1, 1, h, hne => exact absurd (eq_of_fst_eq (pair_periodic hz) (pair_fst_eq z) h.symm) hne
  | 0, 1, h, _ => exact key s t h.symm
  | 1, 0, h, _ =>
    have h' : (north s).1 = (lifted z t).1 := h.symm
    exact h' ▸ key t s h

/-- **After the push the two circles have two double points**, `(3/5, 13/10)` and
`(-3/5, 13/10)`. -/
theorem pair_crossings (hz : Function.Periodic z 1)
    (h0 : ∀ t, cos (2 * π * t) ^ 2 = 9 / 25 → z t ≠ 0) :
    {x | ∃ i j s t, (pair z i s).1 = x ∧ (pair z j t).1 = x ∧ pair z i s ≠ pair z j t} =
      {(3 / 5, 13 / 10), (-3 / 5, 13 / 10)} := by
  refine Subset.antisymm (pair_crossings_subset hz) ?_
  have key : ∀ c : ℝ, c ^ 2 = 9 / 25 → (c, (13 / 10 : ℝ)) ∈
      {x | ∃ i j s t, (pair z i s).1 = x ∧ (pair z j t).1 = x ∧ pair z i s ≠ pair z j t} := by
    intro c hc
    obtain ⟨t, -, -, e1, e2⟩ := exists_crossing_param z hc
    exact ⟨0, 1, t, t, e1, e2, lifted_ne_north h0 t t⟩
  rintro x (rfl | rfl)
  · exact key _ (by norm_num)
  · exact key _ (by norm_num)

theorem pair_finite (hz : Function.Periodic z 1) :
    {x | ∃ i j s t, (pair z i s).1 = x ∧ (pair z j t).1 = x ∧ pair z i s ≠ pair z j t}.Finite :=
  (toFinite {((3 / 5 : ℝ), (13 / 10 : ℝ)), (-3 / 5, 13 / 10)}).subset (pair_crossings_subset hz)

end Pair

/-! ### The pairs in the disc -/

theorem push_one_base {e : ℝ} (he : 1 ≤ |e|) : ∀ i s, push 1 (base e i s) = pair (fun _ => e) i s :=
  Fin.forall_fin_two.2 ⟨push_one_south he, push_north 1⟩

theorem pair_mem_disc_iff (z : ℝ → ℝ) : ∀ i t, (pair z i t).1 ∈ disc ↔ 0 ≤ sin (2 * π * t) :=
  Fin.forall_fin_two.2 ⟨lifted_mem_disc_iff z, north_mem_disc_iff⟩

theorem pair_image_inter {z : ℝ → ℝ} (hz : Function.Periodic z 1) :
    (⋃ i, range fun t => (pair z i t).1) ∩ disc = ⋃ k, (fun t => (pair z k t).1) '' Icc 0 (1 / 2) := by
  rw [iUnion_inter]
  exact iUnion_congr fun i => range_inter_eq_image (pair_periodic hz i) (pair_mem_disc_iff z i)

theorem south_zero (e : ℝ) : south e 0 = ((1, 0), e) := by
  simp only [south, mul_zero, cos_zero, sin_zero]

theorem south_half (e : ℝ) : south e (1 / 2) = ((-1, 0), e) := by
  simp only [south, show 2 * π * (1 / 2) = π by ring, cos_pi, sin_pi]

theorem north_zero : north 0 = ((1, 21 / 10), 0) := by
  simp only [north, mul_zero, cos_zero, sin_zero, sub_zero]

theorem north_half : north (1 / 2) = ((-1, 21 / 10), 0) := by
  simp only [north, show 2 * π * (1 / 2) = π by ring, cos_pi, sin_pi, sub_zero]

section Base

variable (e : ℝ)

theorem base_mem_disc_iff : ∀ i t, (base e i t).1 ∈ disc ↔ 0 ≤ sin (2 * π * t) :=
  Fin.forall_fin_two.2 ⟨south_mem_disc_iff e, north_mem_disc_iff⟩

theorem base_mem_interior_iff : ∀ i t, (base e i t).1 ∈ interior disc ↔ 0 < sin (2 * π * t) :=
  Fin.forall_fin_two.2 ⟨south_mem_interior_iff e, north_mem_interior_iff⟩

theorem base_mem_frontier_iff : ∀ i t, (base e i t).1 ∈ frontier disc ↔ sin (2 * π * t) = 0 :=
  Fin.forall_fin_two.2 ⟨south_mem_frontier_iff e, north_mem_frontier_iff⟩

/-- **In the disc the circles are two arcs**, their halves over the parameters `[0, 1/2]`. -/
theorem base_image_inter : (⋃ i, range fun t => (base e i t).1) ∩ disc =
    ⋃ k, (fun t => (base e k t).1) '' Icc 0 (1 / 2) := by
  rw [iUnion_inter]
  exact iUnion_congr fun i => range_inter_eq_image (base_periodic e i) (base_mem_disc_iff e i)

theorem base_injOn : ∀ k, InjOn (fun t => (base e k t).1) (Icc 0 (1 / 2)) :=
  Fin.forall_fin_two.2 ⟨injOn_of_fst fun _ => rfl, injOn_of_fst fun _ => rfl⟩

theorem base_mem_interior (k : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    (base e k t).1 ∈ interior disc :=
  (base_mem_interior_iff e k t).2 (sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, ht.1])
    (by nlinarith [pi_pos, ht.2]))

theorem base_arcs_disjoint : Disjoint ((fun t => (base e 0 t).1) '' Icc 0 (1 / 2))
    ((fun t => (base e 1 t).1) '' Icc 0 (1 / 2)) :=
  disjoint_left.2 fun _ ⟨s, _, hs⟩ ⟨t, _, ht⟩ => south_ne_north e s t (hs.trans ht.symm)

/-- **The circles meet the rim of the disc in the four ends of the two arcs.** -/
theorem base_rim : (⋃ i, range fun t => (base e i t).1) ∩ frontier disc =
    ⋃ k, {(base e k 0).1, (base e k (1 / 2)).1} := by
  rw [iUnion_inter]
  refine iUnion_congr fun i => ?_
  ext p
  constructor
  · rintro ⟨⟨t, rfl⟩, hp⟩
    rcases eq_zero_or_half_of_sin_eq_zero (base_periodic e i)
      ((base_mem_frontier_iff e i t).1 hp) with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, (base_mem_frontier_iff e i 0).2 (by rw [mul_zero, sin_zero])⟩
    · exact ⟨⟨1 / 2, rfl⟩, (base_mem_frontier_iff e i (1 / 2)).2
        (by rw [show 2 * π * (1 / 2) = π by ring, sin_pi])⟩

theorem base_rim_ncard : ((⋃ i, range fun t => (base e i t).1) ∩ frontier disc).ncard = 4 := by
  have h : (⋃ k : Fin 2, ({(base e k 0).1, (base e k (1 / 2)).1} : Set (ℝ × ℝ))) =
      {(1, 0), (-1, 0), (1, 21 / 10), (-1, 21 / 10)} := by
    ext p
    simp only [mem_iUnion, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff]
    change (p = (south e 0).1 ∨ p = (south e (1 / 2)).1) ∨
      p = (north 0).1 ∨ p = (north (1 / 2)).1 ↔ _
    rw [south_zero, south_half, north_zero, north_half, or_assoc]
  rw [base_rim, h, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
  · simp only [ne_eq, Prod.mk.injEq]; norm_num
  · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]; norm_num
  · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]; norm_num

end Base

/-- Two disjoint closed connected sets make up a set with two components. -/
theorem ncomp_union_eq_two {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hd : Disjoint A B) (cA : IsConnected A) (cB : IsConnected B) :
    CurveDiagram.ncomp (A ∪ B) = 2 := by
  have key : ∀ {C : Set X}, C ⊆ A ∪ B → IsPreconnected C → ∀ x y : ↥(A ∪ B), (x : X) ∈ C →
      (y : X) ∈ C → (x : ConnectedComponents ↥(A ∪ B)) = y := by
    intro C hC hpre x y hx hy
    have h : IsPreconnected ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' C) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hC]
      exact hpre
    exact ConnectedComponents.coe_eq_coe'.2 (h.subset_connectedComponent hy hx)
  obtain ⟨a, ha⟩ := cA.nonempty
  obtain ⟨b, hb⟩ := cB.nonempty
  refine Nat.card_eq_two_iff.2 ⟨((⟨a, Or.inl ha⟩ : ↥(A ∪ B)) : ConnectedComponents ↥(A ∪ B)),
    ((⟨b, Or.inr hb⟩ : ↥(A ∪ B)) : ConnectedComponents ↥(A ∪ B)), fun e => ?_, ?_⟩
  · have hclopen : IsClopen ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) := by
      refine ⟨hA.preimage continuous_subtype_val, ?_⟩
      have : (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A = ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B)ᶜ := by
        ext x
        simp only [mem_preimage, mem_compl_iff]
        exact ⟨fun hx hx' => disjoint_left.1 hd hx hx', fun hx => x.2.resolve_right hx⟩
      rw [this]
      exact (hB.preimage continuous_subtype_val).isOpen_compl
    have hb' : (⟨b, Or.inr hb⟩ : ↥(A ∪ B)) ∈ connectedComponent (⟨a, Or.inl ha⟩ : ↥(A ∪ B)) :=
      ConnectedComponents.coe_eq_coe'.1 e.symm
    exact disjoint_left.1 hd (hclopen.connectedComponent_subset ha hb') hb
  · refine eq_univ_of_forall fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases x.2 with hx | hx
    · exact Or.inl (key subset_union_left cA.isPreconnected _ _ hx ha)
    · exact Or.inr (key subset_union_right cB.isPreconnected _ _ hx hb)

theorem continuous_base_fst (e : ℝ) : ∀ k, Continuous fun t => (base e k t).1 := fun k =>
  continuous_fst.comp (base_smooth e k).continuous

theorem continuous_pair_fst (z : ℝ → ℝ) : ∀ k, Continuous fun t => (pair z k t).1 := by
  have h := contDiff_gate.continuous
  refine Fin.forall_fin_two.2 ⟨?_, continuous_fst.comp contDiff_north.continuous⟩
  change Continuous fun t => (cos (2 * π * t), sin (2 * π * t) + 1 / 2 * gate t)
  fun_prop

/-- **In the disc the circles have two components before the push.** -/
theorem base_ncomp (e : ℝ) :
    CurveDiagram.ncomp ((⋃ i, range fun t => (base e i t).1) ∩ disc) = 2 := by
  have h : (⋃ k : Fin 2, (fun t => (base e k t).1) '' Icc (0 : ℝ) (1 / 2)) =
      (fun t => (base e 0 t).1) '' Icc 0 (1 / 2) ∪ (fun t => (base e 1 t).1) '' Icc 0 (1 / 2) := by
    ext p
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  rw [base_image_inter, h]
  exact ncomp_union_eq_two (isCompact_Icc.image (continuous_base_fst e 0)).isClosed
    (isCompact_Icc.image (continuous_base_fst e 1)).isClosed (base_arcs_disjoint e)
    ((isConnected_Icc (by norm_num)).image _ (continuous_base_fst e 0).continuousOn)
    ((isConnected_Icc (by norm_num)).image _ (continuous_base_fst e 1).continuousOn)

/-- **In the disc the circles are connected after the push.** -/
theorem pair_isConnected {z : ℝ → ℝ} (hz : Function.Periodic z 1) :
    IsConnected ((⋃ i, range fun t => (pair z i t).1) ∩ disc) := by
  have e : (⋃ k : Fin 2, (fun t => (pair z k t).1) '' Icc (0 : ℝ) (1 / 2)) =
      (fun t => (pair z 0 t).1) '' Icc 0 (1 / 2) ∪ (fun t => (pair z 1 t).1) '' Icc 0 (1 / 2) := by
    ext p
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  rw [pair_image_inter hz, e]
  obtain ⟨t, ht, -, e1, e2⟩ := exists_crossing_param z (c := 3 / 5) (by norm_num)
  exact IsConnected.union ⟨(3 / 5, 13 / 10), ⟨t, ht, e1⟩, ⟨t, ht, e2⟩⟩
    ((isConnected_Icc (by norm_num)).image _ (continuous_pair_fst z 0).continuousOn)
    ((isConnected_Icc (by norm_num)).image _ (continuous_pair_fst z 1).continuousOn)

/-- The top `(0, 1)` of the southern circle is not on the pushed pair. -/
theorem pair_fst_ne_top (z : ℝ → ℝ) : ∀ i t, (pair z i t).1 ≠ (0, 1)
  | 0, t, h => by
    have hc : cos (2 * π * t) = 0 := congrArg Prod.fst h
    have hs : sin (2 * π * t) + 1 / 2 * gate t = 1 := congrArg Prod.snd h
    have h1 := sin_sq_add_cos_sq (2 * π * t)
    rw [hc] at h1
    have h2 : sin (2 * π * t) = 1 ∨ sin (2 * π * t) = -1 :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
    rcases h2 with h2 | h2
    · rw [gate_of_plateau (by rw [hc]; norm_num) (by rw [h2]; norm_num), h2] at hs
      norm_num at hs
    · rw [gate_of_sin_nonpos (by rw [h2]; norm_num), h2] at hs
      norm_num at hs
  | 1, t, h => by
    have hs : 21 / 10 - sin (2 * π * t) = 1 := congrArg Prod.snd h
    linarith [sin_le_one (2 * π * t)]

/-- **After the push the disc holds the two double points.** -/
theorem pair_crossings_inter_ncard {z : ℝ → ℝ} (hz : Function.Periodic z 1)
    (h0 : ∀ t, cos (2 * π * t) ^ 2 = 9 / 25 → z t ≠ 0) :
    ({x | ∃ i j s t, (pair z i s).1 = x ∧ (pair z j t).1 = x ∧ pair z i s ≠ pair z j t} ∩
      disc).ncard = 2 := by
  rw [pair_crossings hz h0, inter_eq_left.2, ncard_pair]
  · simp only [ne_eq, Prod.mk.injEq]; norm_num
  · rintro x (rfl | rfl) <;> simp only [disc, mem_ofPred_eq] <;> norm_num

end Khovanov.TangencyPair
