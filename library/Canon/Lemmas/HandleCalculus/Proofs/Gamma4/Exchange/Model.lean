/-
The slab of a ball with two saddles of opposite signs at one height.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two saddles of opposite signs in a slab

In a thin slab around a level with two saddles of opposite signs the boundary of a ball is, up to
isotopies which keep the heights, given by a fixed model: a function of the plane which is a
multiple of `w.im ^ 2 - w.re ^ 2` near two points, changed there by bumps whose weights grow with
the height, with opposite signs and about two adjustable heights. Off the two boxes the boundary
is vertical.

A loop is a circle in the section over the slab through the left branch at the first saddle,
bounding a disc free of the right branch and of the second box.

## Main definitions

* `HandleCalculus.Gamma4.SaddlePair`: the model.
* `HandleCalculus.Gamma4.SaddlePair.IsBandBall`: a ball given by the model in the slab.
* `HandleCalculus.Gamma4.SaddlePair.IsLoop`: loops at the first saddle.
* `HandleCalculus.Gamma4.SaddlePair.IsCappedBall`: a ball given by the model with a loop capped.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

open Canon.Alexander (capProfile)

namespace HandleCalculus.Gamma4

/-- The standard saddle. -/
def saddleForm (w : ℂ) : ℝ :=
  w.im ^ 2 - w.re ^ 2

/-- One on the disc of radius one half, zero off the unit disc. -/
def saddleBump (w : ℂ) : ℝ :=
  Real.smoothTransition (4 / 3 * (1 - ‖w‖ ^ 2))

/-- The weight of the bump at relative height `t`: negative below zero, positive above, constant
below `-1/2` and above `1/2`. -/
def saddleWeight (t : ℝ) : ℝ :=
  1 / 100 * (2 * Real.smoothTransition (t + 1 / 2) - 1)

theorem contDiff_saddleForm : ContDiff ℝ ∞ saddleForm :=
  (Complex.imCLM.contDiff.pow 2).sub (Complex.reCLM.contDiff.pow 2)

theorem contDiff_saddleBump : ContDiff ℝ ∞ saddleBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

theorem contDiff_saddleWeight : ContDiff ℝ ∞ saddleWeight :=
  contDiff_const.mul ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).sub contDiff_const)

theorem saddleBump_eq_one {w : ℂ} (h : ‖w‖ ≤ 1 / 2) : saddleBump w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])

theorem saddleBump_eq_zero {w : ℂ} (h : 1 ≤ ‖w‖) : saddleBump w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])

theorem saddleBump_mem_Icc (w : ℂ) : saddleBump w ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem saddleWeight_of_le {t : ℝ} (h : t ≤ -1 / 2) : saddleWeight t = -(1 / 100) := by
  rw [saddleWeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem saddleWeight_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : saddleWeight t = 1 / 100 := by
  rw [saddleWeight, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem saddleWeight_mem_Icc (t : ℝ) : saddleWeight t ∈ Icc (-(1 / 100) : ℝ) (1 / 100) := by
  have h0 := Real.smoothTransition.nonneg (t + 1 / 2)
  have h1 := Real.smoothTransition.le_one (t + 1 / 2)
  rw [saddleWeight, mem_Icc]
  constructor <;> linarith

theorem monotone_saddleWeight : Monotone saddleWeight := fun s t h => by
  have h' : Real.smoothTransition (s + 1 / 2) ≤ Real.smoothTransition (t + 1 / 2) :=
    Real.smoothTransition.monotone (by linarith)
  rw [saddleWeight, saddleWeight]
  linarith

/-- The data of two saddles in a slab: the side of the inside, the level, the unit of height, a
function of the plane and charts in which it is a positive multiple of the standard saddle. -/
structure SaddlePair where
  /-- Positive if the inside of the ball is where the function is negative. -/
  side : ℝ
  /-- The middle level. -/
  level : ℝ
  /-- The unit of height; negative if the slab is turned over. -/
  unit : ℝ
  /-- The function whose zeros are the boundary off the boxes. -/
  planeFun : ℂ → ℝ
  /-- The charts at the saddles. -/
  chart : Fin 2 → ℂ ≃ₘ[ℝ] ℂ
  /-- The multiples. -/
  factor : Fin 2 → ℝ
  side_ne_zero : side ≠ 0
  unit_ne_zero : unit ≠ 0
  factor_pos : ∀ i, 0 < factor i
  contDiff_planeFun : ContDiff ℝ ∞ planeFun
  planeFun_chart : ∀ i w, ‖w‖ ≤ 2 → planeFun (chart i w) = factor i * saddleForm w
  disjoint_chart : Disjoint (chart 0 '' closedBall 0 2) (chart 1 '' closedBall 0 2)
  eq_centre_of_critical : ∀ v, planeFun v = 0 → fderiv ℝ planeFun v = 0 →
    v = chart 0 0 ∨ v = chart 1 0
  exists_outside : ∃ R : ℝ, ∀ v, R ≤ ‖v‖ → 0 < side * planeFun v

namespace SaddlePair

variable (X : SaddlePair)

/-- The height of a point in units of the slab. -/
def relHeight (p : ℂ × ℝ) : ℝ :=
  (p.2 - X.level) / X.unit

/-- The section with given weights of the two bumps. -/
def sectionFun (s t : ℝ) (v : ℂ) : ℝ :=
  X.planeFun v + s * (X.factor 0 * saddleBump ((X.chart 0).symm v)) +
    t * (X.factor 1 * saddleBump ((X.chart 1).symm v))

/-- The function of the slab in which the saddles have relative heights `r` and `r'`; their signs
are opposite. -/
def slabFun (r r' : ℝ) (p : ℂ × ℝ) : ℝ :=
  X.side * X.sectionFun (saddleWeight (X.relHeight p - r)) (-saddleWeight (X.relHeight p - r')) p.1

/-- In the slab of relative half width four the set is given by the model. -/
def IsBandBall (r r' : ℝ) (B : Set (ℂ × ℝ)) : Prop :=
  IsBall B ∧ ∀ p, |X.relHeight p| ≤ 4 → (p ∈ B ↔ X.slabFun r r' p ≤ 0)

/-- A circle in the section over the slab through the left branch at the first saddle, with a
disc free of the right branch and of the second box. -/
structure IsLoop (ψ : ℂ ≃ₘ[ℝ] ℂ) : Prop where
  sectionFun_eq_zero : ∀ v ∈ ψ '' sphere 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v = 0
  left_mem : X.chart 0 ((-(1 / 10) : ℝ) : ℂ) ∈ ψ '' sphere 0 1
  right_notMem : X.chart 0 ((1 / 10 : ℝ) : ℂ) ∉ ψ '' closedBall 0 1
  disjoint_box : Disjoint (ψ '' closedBall 0 1) (X.chart 1 '' closedBall 0 1)

/-- In the slab the set is given by the model with the circle of the cut closed off by the cap
of the cut just inside the slab. -/
structure IsCappedBall (r r' : ℝ) (c : Cut) (P : Set (ℂ × ℝ)) : Prop where
  isBall : IsBall P
  height_eq : c.height = X.level + 3 * X.unit
  scale_pos : 0 < c.scale / X.unit
  scale_le : c.scale / X.unit ≤ 1 / 20
  mem_iff_cap : ∀ w : ℂ × ℝ, ‖w.1‖ ≤ 1 → -2 ≤ w.2 → |X.relHeight (c.map w)| ≤ 7 / 2 →
    (c.map w ∈ P ↔ X.side * (‖w.1‖ ^ 2 - capProfile (w.2 + 2)) ≤ 0)
  mem_iff : ∀ p, |X.relHeight p| ≤ 7 / 2 →
    ¬(‖(c.map.symm p).1‖ ≤ 1 ∧ -2 ≤ (c.map.symm p).2) →
    (p ∈ P ↔ X.slabFun r r' p ≤ 0)

/-- The levels at which the slab is cut: its middle and its two sides. -/
def levels : Finset ℝ :=
  {X.level - 3 * X.unit, X.level, X.level + 3 * X.unit}

theorem contDiff_relHeight : ContDiff ℝ ∞ X.relHeight :=
  (contDiff_snd.sub contDiff_const).div_const _

theorem contDiff_chartBump (i : Fin 2) :
    ContDiff ℝ ∞ fun v => saddleBump ((X.chart i).symm v) :=
  contDiff_saddleBump.comp (X.chart i).symm.contDiff

theorem contDiff_sectionFun (s t : ℝ) : ContDiff ℝ ∞ (X.sectionFun s t) :=
  (X.contDiff_planeFun.add (contDiff_const.mul (contDiff_const.mul (X.contDiff_chartBump 0)))).add
    (contDiff_const.mul (contDiff_const.mul (X.contDiff_chartBump 1)))

theorem contDiff_slabFun (r r' : ℝ) : ContDiff ℝ ∞ (X.slabFun r r') := by
  have hw : ∀ a : ℝ, ContDiff ℝ ∞ fun p : ℂ × ℝ => saddleWeight (X.relHeight p - a) := fun a =>
    contDiff_saddleWeight.comp (X.contDiff_relHeight.sub contDiff_const)
  exact contDiff_const.mul (((X.contDiff_planeFun.comp contDiff_fst).add
    ((hw r).mul (contDiff_const.mul ((X.contDiff_chartBump 0).comp contDiff_fst)))).add
    ((hw r').neg.mul (contDiff_const.mul ((X.contDiff_chartBump 1).comp contDiff_fst))))

/-- Off the boxes the sections are the plane function. -/
theorem sectionFun_of_notMem {v : ℂ} (h0 : v ∉ X.chart 0 '' closedBall 0 1)
    (h1 : v ∉ X.chart 1 '' closedBall 0 1) (s t : ℝ) : X.sectionFun s t v = X.planeFun v := by
  have hb : ∀ i, v ∉ X.chart i '' closedBall 0 1 → saddleBump ((X.chart i).symm v) = 0 := by
    intro i hi
    refine saddleBump_eq_zero (not_lt.1 fun h => hi ⟨(X.chart i).symm v, ?_, ?_⟩)
    · exact mem_closedBall_zero_iff.2 h.le
    · exact (X.chart i).apply_symm_apply v
  simp [sectionFun, hb 0 h0, hb 1 h1]

/-- Where the weights are constant the section is the same at all heights. -/
theorem slabFun_eq_of_weights {r r' : ℝ} {v : ℂ} {z z' : ℝ}
    (h : saddleWeight ((z - X.level) / X.unit - r) = saddleWeight ((z' - X.level) / X.unit - r'))
    {q q' : ℝ}
    (h' : saddleWeight ((z - X.level) / X.unit - q) = saddleWeight ((z' - X.level) / X.unit - q')) :
    X.slabFun r q (v, z) = X.slabFun r' q' (v, z') := by
  simp [slabFun, relHeight, h, h']

end SaddlePair

end HandleCalculus.Gamma4

end
