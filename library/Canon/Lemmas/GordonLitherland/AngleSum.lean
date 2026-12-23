/-
Integral combinations of solid angles of closed curves.
-/
import Canon.Lemmas.GordonLitherland.Potential
import Canon.Lemmas.GordonLitherland.QuadrantJump

/-!
# Weighted sums of solid angles

For a finite family of closed curves with integer weights the weighted sum of their solid angles
is a circle-valued function off the curves; along a closed curve it increases by the weighted sum
of the linking integrals.

## Main definitions

* `Knot.GordonLitherland.curveSupport`, `Knot.GordonLitherland.angleSum`.

## Main results

* `Knot.GordonLitherland.liftIncrease_angleSum`.
* `Knot.GordonLitherland.exists_isPotentialOn_angleSum`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Knot.GordonLitherland

variable {J : Type*}

/-- The points of a family of curves. -/
def curveSupport (a : J → ℝ → E3) : Set E3 :=
  ⋃ j, range (a j)

variable [Fintype J]

/-- The sum of the solid angles of the curves `a j` with the weights `w j`. -/
def angleSum (w : J → ℤ) (a : J → ℝ → E3) (z : E3) : AddCircle (4 * Real.pi) :=
  ∑ j, w j • solidAngleAt (a j) z

variable {w : J → ℤ} {a : J → ℝ → E3}

/-- The support of finitely many closed curves is closed. -/
theorem isClosed_curveSupport (ha : ∀ j, Continuous (a j))
    (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi)) : IsClosed (curveSupport a) :=
  isClosed_iUnion_of_finite fun j => by
    have : range (a j) = a j '' Icc 0 (0 + 2 * Real.pi) :=
      ((hp j).image_Icc Real.two_pi_pos 0).symm
    rw [this]
    exact (isCompact_Icc.image (ha j)).isClosed

/-- The weighted sum of solid angles is continuous off the curves. -/
theorem continuousOn_angleSum (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi)) :
    ContinuousOn (angleSum w a) (curveSupport a)ᶜ :=
  continuousOn_finsetSum _ fun j _ => ((continuousOn_solidAngleAt (ha j) (hp j)).mono
    (compl_subset_compl.2 (subset_iUnion (fun j => range (a j)) j))).zsmul (w j)

/-- Along a closed curve off the support the sum increases by the weighted linking integrals. -/
theorem liftIncrease_angleSum (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi)) {z : ℝ → E3} (hz : ContDiff ℝ 1 z)
    (hoff : ∀ t, z t ∉ curveSupport a) :
    AddCircle.liftIncrease (fun t => angleSum w a (z t)) 0 (2 * Real.pi) =
      ∑ j, w j * linkingIntegral (a j) z := by
  have hne : ∀ j u t, a j u ≠ z t := fun j u t h => hoff t (mem_iUnion.2 ⟨j, u, h⟩)
  have hc : ∀ j, ContinuousOn (fun t => solidAngleAt (a j) (z t)) (uIcc 0 (2 * Real.pi)) :=
    fun j => (continuousOn_solidAngleAt (ha j) (hp j)).comp hz.continuous.continuousOn
      fun t _ ⟨u, hu⟩ => hne j u t hu
  rw [show (fun t => angleSum w a (z t)) = fun t => ∑ j, w j • solidAngleAt (a j) (z t) from rfl,
    AddCircle.liftIncrease_finsetSum Finset.univ (Φ := fun j t => w j • solidAngleAt (a j) (z t))
      fun j _ => (hc j).zsmul (w j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddCircle.liftIncrease_zsmul (w j) (hc j),
    liftIncrease_solidAngleAt (ha j) (hp j) hz (hne j)]

/-- In multiples of `4π` the increase is the weighted sum of linking numbers. -/
theorem liftIncrease_angleSum_eq_mul (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi)) {z : ℝ → E3} (hz : ContDiff ℝ 1 z)
    (hzp : Function.Periodic z (2 * Real.pi)) (hoff : ∀ t, z t ∉ curveSupport a) :
    AddCircle.liftIncrease (fun t => angleSum w a (z t)) 0 (2 * Real.pi) =
      4 * Real.pi * ∑ j, (w j : ℝ) * curveLinkingNumber (a j) z := by
  rw [liftIncrease_angleSum ha hp hz hoff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← liftIncrease_solidAngleAt (ha j) (hp j) hz fun u t h => hoff t (mem_iUnion.2 ⟨j, u, h⟩),
    liftIncrease_solidAngleAt_eq_mul (ha j) (hp j) hz hzp
      fun u t h => hoff t (mem_iUnion.2 ⟨j, u, h⟩)]
  ring

/-- **A potential.**  If the weighted curves link every smooth closed curve of an open set in
zero, their weighted solid angle has a potential there. -/
theorem exists_isPotentialOn_angleSum (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi)) {C : Set E3} (hC : IsOpen C)
    (hdisj : Disjoint C (curveSupport a))
    (h : ∀ z, IsLoopIn C z → ∑ j, w j * curveLinkingNumber (a j) z = 0) :
    ∃ f, IsPotentialOn C (angleSum w a) f := by
  refine AddCircle.exists_continuousOn_lift_of_isOpen hC
    ((continuousOn_angleSum ha hp).mono fun q hq => disjoint_left.1 hdisj hq)
    fun z hz hzp hzC => ?_
  rw [liftIncrease_angleSum_eq_mul ha hp (hz.of_le ENat.LEInfty.out) hzp
    fun t => disjoint_left.1 hdisj (hzC t)]
  have h0 := congrArg (fun k : ℤ => (k : ℝ)) (h z ⟨hz, hzp, hzC⟩)
  push_cast at h0
  rw [h0, mul_zero]

end Knot.GordonLitherland
