/-
The piece of the three-torus that is glued to the exterior of a knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Square
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The torus side of a closure

In the three-torus with circle coordinates `(p, a, b)` the square `|u|, |v| ≤ 1` lies as
`a = exp (π i u / 2)`, `b = exp (π i v)` over every `p`; its top and bottom are glued, as `b`
goes once around.  Taking away the levels up to `1/4` leaves an open subset that will be glued to
the exterior of a knot along the shell of the tube of radii between `1` and `2`.

## Main definitions and results

* `GaugeAnalysis.KnotClosure.torusPoint`, `squareInTorus`, `squareCoord`: the coordinates.
* `GaugeAnalysis.KnotClosure.piece`: the open subset of the torus.
-/

open Set Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

attribute [local instance] finrank_real_complex_fact'

/-- The three-torus. -/
abbrev T3 : Type := Manifold.FlatTorus 3

/-- The point of the three-torus with the given circle coordinates. -/
def torusPoint (p a b : Circle) : T3 := Manifold.FlatTorus.piCircle.symm ![p, a, b]

/-- The circle coordinate `k` of a point of the three-torus. -/
def torusCoord (k : Fin 3) (y : T3) : Circle := Manifold.FlatTorus.piCircle y k

/-- The first coordinate of a point given by coordinates. -/
@[simp] theorem torusCoord_zero (p a b : Circle) : torusCoord 0 (torusPoint p a b) = p := by
  simp [torusCoord, torusPoint]

/-- The second coordinate of a point given by coordinates. -/
@[simp] theorem torusCoord_one (p a b : Circle) : torusCoord 1 (torusPoint p a b) = a := by
  simp [torusCoord, torusPoint]

/-- The third coordinate of a point given by coordinates. -/
@[simp] theorem torusCoord_two (p a b : Circle) : torusCoord 2 (torusPoint p a b) = b := by
  simp [torusCoord, torusPoint]

/-- A point is given by its coordinates. -/
theorem torusPoint_torusCoord (y : T3) :
    torusPoint (torusCoord 0 y) (torusCoord 1 y) (torusCoord 2 y) = y := by
  refine Manifold.FlatTorus.piCircle.injective ?_
  refine (Manifold.FlatTorus.piCircle.apply_symm_apply _).trans (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The coordinates are smooth. -/
theorem contMDiff_torusCoord (k : Fin 3) : ContMDiff (𝓡 3) (𝓡 1) ∞ (torusCoord k) :=
  (Manifold.contMDiff_pi_apply (M := fun _ : Fin 3 => Circle) (n := ∞) (fun _ : Fin 3 => 𝓡 1) k).comp
    Manifold.FlatTorus.piCircle.contMDiff

/-- A map to the torus is smooth where its coordinates are. -/
theorem contMDiffAt_torusPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f g h : N → Circle} {x : N} (hf : ContMDiffAt J (𝓡 1) ∞ f x)
    (hg : ContMDiffAt J (𝓡 1) ∞ g x) (hh : ContMDiffAt J (𝓡 1) ∞ h x) :
    ContMDiffAt J (𝓡 3) ∞ (fun z => torusPoint (f z) (g z) (h z)) x := by
  refine Manifold.FlatTorus.piCircle.symm.contMDiff.contMDiffAt.comp x ?_
  have h3 : ∀ i : Fin 3, ContMDiffAt J (𝓡 1) ∞ (fun z => ![f z, g z, h z] i) x := fun i => by
    fin_cases i <;> assumption
  rw [contMDiffAt_iff_target]
  refine ⟨continuousAt_pi.2 fun i => (h3 i).continuousAt, ?_⟩
  exact contMDiffAt_pi_space.2 fun i => (contMDiffAt_iff_target.1 (h3 i)).2

/-- The map to the torus is continuous. -/
theorem continuous_torusPoint :
    Continuous fun q : Circle × Circle × Circle => torusPoint q.1 q.2.1 q.2.2 :=
  Manifold.FlatTorus.piCircle.symm.contMDiff.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

/-- The direction of a complex number, `1` at zero. -/
def phase (w : ℂ) : Circle := Circle.exp (Complex.arg w)

/-- The direction of a non-zero number is its quotient by its norm. -/
theorem coe_phase {w : ℂ} (hw : w ≠ 0) : (phase w : ℂ) = w / (‖w‖ : ℂ) := by
  rw [eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hw), phase, Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- The direction of a positive multiple of a point of the circle. -/
theorem phase_ofReal_mul {r : ℝ} (hr : 0 < r) (z : Circle) : phase ((r : ℂ) * z) = z := by
  refine Circle.ext ?_
  rw [coe_phase (mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero z)), norm_mul,
    Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]

/-- The direction is smooth off zero. -/
theorem contMDiffAt_phase {w : ℂ} (hw : w ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ phase w := by
  have harg : ∀ {z : ℂ}, z ∈ Complex.slitPlane → ContDiffAt ℝ ∞ Complex.arg z := fun {z} hz => by
    rw [show Complex.arg = fun z => (Complex.log z).im from
      funext fun z => (Complex.log_im z).symm]
    exact Complex.imCLM.contDiff.contDiffAt.comp z
      ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
  by_cases h : w ∈ Complex.slitPlane
  · exact contMDiff_circleExp.contMDiffAt.comp w (harg h).contMDiffAt
  · have hneg : -w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
      refine Or.inl ?_
      rw [Complex.neg_re, neg_pos]
      exact h.1.lt_of_ne fun e => hw (Complex.ext e h.2)
    have hc : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.arg (-z) + π) w :=
      ((harg hneg).comp w contDiffAt_id.neg).add contDiffAt_const
    refine (contMDiff_circleExp.contMDiffAt.comp w hc.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z (hz : z ≠ 0)
    refine Circle.ext ?_
    rw [coe_phase hz, Function.comp_apply, Circle.exp_add, Circle.coe_mul, Circle.coe_exp π,
      Complex.exp_pi_mul_I]
    show _ = (phase (-z) : ℂ) * -1
    rw [coe_phase (neg_ne_zero.2 hz), norm_neg]
    ring

/-- A point of the square in the last two coordinates of the torus. -/
def squareInTorus (p : Circle) (z : ℂ) : T3 :=
  torusPoint p (Circle.exp (π / 2 * z.re)) (Circle.exp (π * z.im))

/-- The square coordinates of a point of the torus. -/
def squareCoord (y : T3) : ℂ :=
  ⟨2 / π * Complex.arg (torusCoord 1 y : ℂ), Complex.arg (torusCoord 2 y : ℂ) / π⟩

/-- The square coordinates of the image of a point of the square below its top. -/
theorem squareCoord_squareInTorus (p : Circle) {z : ℂ} (hu : z.re ^ 2 ≤ 1)
    (hv : z.im ∈ Ioc (-1 : ℝ) 1) : squareCoord (squareInTorus p z) = z := by
  obtain ⟨hu0, hu1⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one z.re).1 hu)
  refine Complex.ext ?_ ?_
  · show 2 / π * Complex.arg (torusCoord 1 (squareInTorus p z) : ℂ) = z.re
    rw [squareInTorus, torusCoord_one, Circle.arg_exp (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])]
    field_simp
  · show Complex.arg (torusCoord 2 (squareInTorus p z) : ℂ) / π = z.im
    rw [squareInTorus, torusCoord_two, Circle.arg_exp (by nlinarith [pi_pos, hv.1])
      (by nlinarith [pi_pos, hv.2])]
    field_simp

/-- The open square in the torus. -/
def openSquare : Set T3 :=
  {y | 0 < (torusCoord 1 y : ℂ).re ∧ (torusCoord 2 y : ℂ) ∈ Complex.slitPlane}

/-- The open square is open. -/
theorem isOpen_openSquare : IsOpen openSquare :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
    (contMDiff_torusCoord 1).continuous))).inter
    (Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp
      (contMDiff_torusCoord 2).continuous))

/-- The square coordinates on the open square. -/
theorem squareCoord_mem {y : T3} (hy : y ∈ openSquare) :
    ((squareCoord y).re ^ 2 < 1 ∧ (squareCoord y).im ^ 2 < 1) ∧
      squareInTorus (torusCoord 0 y) (squareCoord y) = y := by
  obtain ⟨ha, hb⟩ := hy
  set α := Complex.arg (torusCoord 1 y : ℂ) with hα
  set β := Complex.arg (torusCoord 2 y : ℂ) with hβ
  have h1 : |α| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have h2 : β < π := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hb).1
  have h3 : -π < β := Complex.neg_pi_lt_arg _
  rw [abs_lt] at h1
  have hu : (squareCoord y).re = 2 / π * α := rfl
  have hv : (squareCoord y).im = β / π := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hu, sq_lt_one_iff_abs_lt_one, abs_lt, div_mul_eq_mul_div, lt_div_iff₀ pi_pos,
      div_lt_iff₀ pi_pos]
    constructor <;> linarith [h1.1, h1.2]
  · rw [hv, sq_lt_one_iff_abs_lt_one, abs_lt, lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
    constructor <;> linarith
  · conv_rhs => rw [← torusPoint_torusCoord y]
    rw [squareInTorus, hu, hv, mul_div_cancel₀ _ pi_pos.ne',
      show π / 2 * (2 / π * α) = α by field_simp, hα, hβ, Circle.exp_arg, Circle.exp_arg]

/-- The image of a point of the open square lies in it. -/
theorem squareInTorus_mem_openSquare (p : Circle) {z : ℂ} (hu : z.re ^ 2 < 1) (hv : z.im ^ 2 < 1) :
    squareInTorus p z ∈ openSquare := by
  obtain ⟨hu0, hu1⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one z.re).1 hu)
  obtain ⟨hv0, hv1⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one z.im).1 hv)
  refine ⟨?_, ?_⟩
  · rw [squareInTorus, torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  · rw [squareInTorus, torusCoord_two, Complex.mem_slitPlane_iff_arg,
      Circle.arg_exp (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    exact ⟨fun e => by nlinarith [pi_pos], Circle.coe_ne_zero _⟩

/-- The square coordinates are smooth on the open square. -/
theorem contMDiffAt_squareCoord {y : T3} (hy : y ∈ openSquare) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ squareCoord y := by
  have harg : ∀ {z : ℂ}, z ∈ Complex.slitPlane → ContDiffAt ℝ ∞ Complex.arg z := fun {z} hz => by
    rw [show Complex.arg = fun z => (Complex.log z).im from
      funext fun z => (Complex.log_im z).symm]
    exact Complex.imCLM.contDiff.contDiffAt.comp z
      ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
  have hc : ∀ k, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z : T3 => (torusCoord k z : ℂ)) y := fun k =>
    (contMDiff_coe_sphere.comp (contMDiff_torusCoord k)).contMDiffAt
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z : T3 => 2 / π * Complex.arg (torusCoord 1 z : ℂ)) y :=
    ContMDiffAt.comp (g := fun z : ℂ => 2 / π * z.arg) y
      (contDiffAt_const.mul (harg (Or.inl hy.1))).contMDiffAt (hc 1)
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z : T3 => Complex.arg (torusCoord 2 z : ℂ) / π) y :=
    ContMDiffAt.comp (g := fun z : ℂ => z.arg / π) y ((harg hy.2).div_const π).contMDiffAt (hc 2)
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.contMDiffAt.comp y (h1.prodMk_space h2)

/-- The square in the torus is continuous. -/
theorem continuous_squareInTorus : Continuous fun q : Circle × ℂ => squareInTorus q.1 q.2 :=
  continuous_torusPoint.comp (f := fun q : Circle × ℂ =>
    (q.1, Circle.exp (π / 2 * q.2.re), Circle.exp (π * q.2.im))) (by fun_prop)

/-- The square in the torus is smooth where its arguments are. -/
theorem contMDiffAt_squareInTorus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : N → Circle} {g : N → ℂ} {x : N} (hf : ContMDiffAt J (𝓡 1) ∞ f x)
    (hg : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g x) :
    ContMDiffAt J (𝓡 3) ∞ (fun z => squareInTorus (f z) (g z)) x :=
  contMDiffAt_torusPoint hf
    (contMDiff_circleExp.contMDiffAt.comp x
      ((contDiff_const.mul Complex.reCLM.contDiff).contDiffAt.contMDiffAt.comp x hg))
    (contMDiff_circleExp.contMDiffAt.comp x
      ((contDiff_const.mul Complex.imCLM.contDiff).contDiffAt.contMDiffAt.comp x hg))

/-- The closed core of the square that is taken out. -/
def core : Set ℂ := {z | z.re ^ 2 ≤ 1 ∧ z.im ^ 2 ≤ 1 ∧ squareLevel z ≤ 1 / 4}

/-- The core is compact. -/
theorem isCompact_core : IsCompact core := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
    (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_)
  · refine (isClosed_le (Complex.continuous_re.pow 2) continuous_const).inter
      ((isClosed_le (Complex.continuous_im.pow 2) continuous_const).inter
        (isClosed_le (f := squareLevel) ?_ continuous_const))
    unfold squareLevel
    fun_prop
  · rw [mem_closedBall_zero_iff]
    nlinarith [hz.1, hz.2.1, norm_nonneg z,
      show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by rw [← Complex.sq_norm_sub_sq_re]; ring]

/-- The part of the torus that is taken out. -/
def deleted : Set T3 := (fun q : Circle × ℂ => squareInTorus q.1 q.2) '' (univ ×ˢ core)

/-- The part taken out is closed. -/
theorem isClosed_deleted : IsClosed deleted :=
  ((isCompact_univ.prod isCompact_core).image continuous_squareInTorus).isClosed

/-- The piece of the torus that is glued. -/
def piece : TopologicalSpace.Opens T3 := ⟨deletedᶜ, isClosed_deleted.isOpen_compl⟩

/-- A point of the closed square lies in the piece when its level is above `1/4`. -/
theorem squareInTorus_mem_piece (p : Circle) {z : ℂ} (hu : z.re ^ 2 ≤ 1) (hv : z.im ^ 2 ≤ 1)
    (hL : 1 / 4 < squareLevel z) : squareInTorus p z ∈ piece := by
  rintro ⟨⟨q, w⟩, ⟨-, hwu, hwv, hwL⟩, e⟩
  obtain ⟨hwu', hwv'⟩ : w.re ^ 2 < 1 ∧ w.im ^ 2 < 1 := by
    have e1 : 1 - squareLevel w = (1 - w.re ^ 2) * (1 - w.im ^ 2) := by rw [squareLevel]; ring
    constructor <;> nlinarith
  have hmem := squareInTorus_mem_openSquare q hwu' hwv'
  simp only at e
  rw [e] at hmem
  have h1 : squareCoord (squareInTorus q w) = w := squareCoord_squareInTorus q hwu
    ⟨(abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hwv')).1,
      (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hwv)).2⟩
  rw [e] at h1
  have hb := hmem.2
  rw [squareInTorus, torusCoord_two, Complex.mem_slitPlane_iff_arg] at hb
  obtain ⟨hv0, hv1⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hv)
  rcases hv0.eq_or_lt with h | h
  · refine hb.1 ?_
    rw [← h, mul_neg_one, show Circle.exp (-π) = Circle.exp π from
      Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩, Circle.arg_exp (by linarith [pi_pos]) le_rfl]
  · rw [squareCoord_squareInTorus p hu ⟨h, hv1⟩] at h1
    rw [h1] at hL
    linarith

/-- A point of the torus off the closed half where the square is lies in the piece. -/
theorem mem_piece_of_re_nonpos {y : T3} (hy : (torusCoord 1 y : ℂ).re ≤ 0) : y ∈ piece := by
  rintro ⟨⟨q, w⟩, ⟨-, hwu, hwv, hwL⟩, rfl⟩
  have e1 : 1 - squareLevel w = (1 - w.re ^ 2) * (1 - w.im ^ 2) := by rw [squareLevel]; ring
  have h := squareInTorus_mem_openSquare q (z := w) (by nlinarith) (by nlinarith)
  exact absurd hy (not_le.2 h.1)

end GaugeAnalysis.KnotClosure

end
