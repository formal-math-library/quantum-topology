/-
The full twist of two strands that run in opposite directions, and a diagram of its closure.
-/
import Canon.Diagram.AnnularPresents
import Canon.Knot.BalancedTangle
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Knot.AnnularIsotopy

/-!
# The full twist of two antiparallel strands

Of the two strands of a full twist one runs upwards and the other downwards.  The two circles to
which they close run around the axis in opposite directions and cross twice, positively.

## Main definitions

* `FurtherTheory.TangleClosure.antiparallelTwist`: the tangle.
* `FurtherTheory.TangleClosure.twistLink`: the two circles in the thickened annulus.
* `FurtherTheory.TangleClosure.annularTwist`: the code of their projection.

## Main result

* `FurtherTheory.TangleClosure.isDiagramOf_twistLink`: the code is a diagram of the two circles.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Diagram Diagram.Example

/-- The sense in which a component runs around the axis: the component `0` counterclockwise, the
component `1` clockwise. -/
def twistSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem twistSign_sq (i : Fin 2) : twistSign i * twistSign i = 1 := by
  fin_cases i <;> simp [twistSign]

theorem twistSign_of_ne {i j : Fin 2} (h : i ≠ j) : twistSign j = -twistSign i := by
  fin_cases i <;> fin_cases j <;> simp_all [twistSign]

/-- The distance from the axis along a component. -/
def twistRadius (i : Fin 2) (t : ℝ) : ℝ := 3 / 2 + twistSign i * cos t / 4

theorem twistRadius_mem (i : Fin 2) (t : ℝ) :
    5 / 4 ≤ twistRadius i t ∧ twistRadius i t ≤ 7 / 4 := by
  fin_cases i <;> simp only [twistRadius, twistSign] <;> constructor <;> simp <;>
    linarith [cos_le_one t, neg_one_le_cos t]

/-- The projections of the two components to the plane. -/
def twistCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[twistRadius i t * cos t, twistSign i * (twistRadius i t * sin t)]

theorem twistCurve_apply (i : Fin 2) (t : ℝ) : twistCurve i t 0 = twistRadius i t * cos t ∧
    twistCurve i t 1 = twistSign i * (twistRadius i t * sin t) :=
  ⟨rfl, rfl⟩

/-- The velocities of the two curves. -/
def twistVelocity (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(twistSign i * sin t / 4) * cos t - twistRadius i t * sin t,
    -(sin t ^ 2 / 4) + twistSign i * (twistRadius i t * cos t)]

theorem hasDerivAt_twistCurve (i : Fin 2) (t : ℝ) :
    HasDerivAt (twistCurve i) (twistVelocity i t) t := by
  have hr : HasDerivAt (twistRadius i) (-(twistSign i * sin t / 4)) t :=
    ((((hasDerivAt_cos t).const_mul (twistSign i)).div_const 4).const_add (3 / 2)).congr_deriv
      (by ring)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro a
  fin_cases a
  · exact (hr.mul (hasDerivAt_cos t)).congr_deriv (by simp [twistVelocity]; ring)
  · refine ((hr.mul (hasDerivAt_sin t)).const_mul (twistSign i)).congr_deriv ?_
    simp only [twistVelocity, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -(sin t ^ 2 / 4) * twistSign_sq i

/-- Velocity and position of the component `0` make a negative pair, those of the component `1` a
positive one. -/
theorem planeDet_twistCurve (i : Fin 2) (t : ℝ) :
    planeDet (deriv (twistCurve i) t) (twistCurve i t) = -(twistSign i * twistRadius i t ^ 2) := by
  rw [(hasDerivAt_twistCurve i t).deriv]
  simp only [planeDet, twistVelocity, twistCurve, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination -(sin t ^ 2 * twistRadius i t * cos t / 4) * twistSign_sq i -
    twistSign i * twistRadius i t ^ 2 * sin_sq_add_cos_sq t

theorem planeDet_twistCurve_ne_zero (i : Fin 2) (t : ℝ) :
    planeDet (deriv (twistCurve i) t) (twistCurve i t) ≠ 0 := by
  rw [planeDet_twistCurve, neg_ne_zero]
  refine mul_ne_zero (fun h => ?_) (pow_ne_zero 2 (by linarith [(twistRadius_mem i t).1]))
  have := twistSign_sq i
  rw [h] at this
  norm_num at this

theorem twistCurve_ne_zero (i : Fin 2) (t : ℝ) : twistCurve i t ≠ 0 := fun h =>
  planeDet_twistCurve_ne_zero i t (by rw [h]; simp [planeDet])

theorem deriv_twistCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (twistCurve i) t ≠ 0 := fun h =>
  planeDet_twistCurve_ne_zero i t (by rw [h]; simp [planeDet])

/-- Two branches meet only where both components are on the middle radius. -/
theorem twistCurve_double_point {i j : Fin 2} {s t : ℝ} (h : twistCurve i s = twistCurve j t)
    (hne : ¬ SameParam i j s t) :
    i ≠ j ∧ cos s = 0 ∧ cos t = 0 ∧ sin s = -sin t ∧ (sin t = 1 ∨ sin t = -1) := by
  have e0 : twistRadius i s * cos s = twistRadius j t * cos t :=
    congrFun (congrArg WithLp.ofLp h) 0
  have e1 : twistSign i * (twistRadius i s * sin s) = twistSign j * (twistRadius j t * sin t) :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hsq : twistRadius i s ^ 2 = twistRadius j t ^ 2 := by
    have e1' : (twistRadius i s * sin s) ^ 2 = (twistRadius j t * sin t) ^ 2 := by
      have := congrArg (· ^ 2) e1
      simp only [mul_pow, sq (twistSign _), twistSign_sq, one_mul] at this
      linarith
    linear_combination (twistRadius i s * cos s + twistRadius j t * cos t) * e0 + e1' -
      twistRadius i s ^ 2 * sin_sq_add_cos_sq s + twistRadius j t ^ 2 * sin_sq_add_cos_sq t
  have hr : twistRadius i s = twistRadius j t :=
    (pow_left_inj₀ (by linarith [(twistRadius_mem i s).1]) (by linarith [(twistRadius_mem j t).1])
      two_ne_zero).1 hsq
  have hr0 : twistRadius j t ≠ 0 := by linarith [(twistRadius_mem j t).1]
  rw [hr] at e0 e1
  have hc : cos s = cos t := mul_left_cancel₀ hr0 e0
  have hs : twistSign i * sin s = twistSign j * sin t := mul_left_cancel₀ hr0 (by linarith)
  have hij : i ≠ j := by
    rintro rfl
    have hsin : sin s = sin t := by
      have := congrArg (twistSign i * ·) hs
      simpa only [← mul_assoc, twistSign_sq, one_mul] using this
    exact hne ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hsin⟩
  rw [twistSign_of_ne hij] at hs
  have hsin : sin s = -sin t := by
    have := congrArg (twistSign i * ·) hs
    simpa only [mul_neg, neg_mul, ← mul_assoc, twistSign_sq, one_mul] using this
  have h0 : cos t = 0 := by
    have h1 := hr
    simp only [twistRadius, twistSign_of_ne hij, hc] at h1
    have h2 : twistSign i * cos t = 0 := by linarith
    have := congrArg (twistSign i * ·) h2
    simpa only [← mul_assoc, twistSign_sq, one_mul, mul_zero] using this
  exact ⟨hij, hc.trans h0, h0, hsin, sq_eq_one_iff.1 (by nlinarith [sin_sq_add_cos_sq t])⟩

/-- At a crossing the two velocities make a pair whose sign is that of `sin s`. -/
theorem planeDet_twistCurve_double {i j : Fin 2} {s t : ℝ} (hs : cos s = 0) (ht : cos t = 0)
    (hst : sin s = -sin t) :
    planeDet (deriv (twistCurve i) s) (deriv (twistCurve j) t) = 3 / 4 * sin s := by
  have h1 : sin t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
  rw [(hasDerivAt_twistCurve i s).deriv, (hasDerivAt_twistCurve j t).deriv]
  simp only [planeDet, twistVelocity, twistRadius, hs, ht, hst, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -(3 / 4 * sin t) * h1

theorem contDiff_twistRadius (i : Fin 2) : ContDiff ℝ ∞ (twistRadius i) :=
  contDiff_const.add ((contDiff_const.mul contDiff_cos).div_const 4)

theorem contDiff_twistCurve (i : Fin 2) : ContDiff ℝ ∞ (twistCurve i) := by
  rw [contDiff_euclidean]
  intro a
  fin_cases a
  · exact (contDiff_twistRadius i).mul contDiff_cos
  · exact contDiff_const.mul ((contDiff_twistRadius i).mul contDiff_sin)

theorem periodic_twistCurve (i : Fin 2) : Function.Periodic (twistCurve i) (2 * π) := fun t => by
  simp only [twistCurve, twistRadius, cos_add_two_pi, sin_add_two_pi]

/-- The other component passes through each point on the middle radius. -/
theorem twistCurve_neg {i j : Fin 2} (h : i ≠ j) {t : ℝ} (ht : cos t = 0) :
    twistCurve i t = twistCurve j (-t) := by
  simp [twistCurve, twistRadius, twistSign_of_ne h, ht]

/-- The two curves as a plane diagram: at each crossing the branch with `sin t = 1` is over. -/
def twistPlane : PlaneDiagram 2 where
  toFun := twistCurve
  contDiff' := contDiff_twistCurve
  periodic' := periodic_twistCurve
  deriv_ne_zero' := deriv_twistCurve_ne_zero
  transversal' i j s t h hne := by
    obtain ⟨-, hs, ht, hst, h1⟩ := twistCurve_double_point h hne
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [planeDet_twistCurve_double hs ht hst, hst]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  no_triple' i j k s t u h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    obtain ⟨hij, hs, -, hst, -⟩ := twistCurve_double_point h h1
    obtain ⟨hjk, -, hu, htu, -⟩ := twistCurve_double_point h' h2
    exact h3 ⟨by omega,
      Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (hs.trans hu.symm) (by rw [hst, htu, neg_neg])⟩
  IsOver _ t := sin t = 1
  isOver_periodic' _ t := by rw [sin_add_two_pi]
  isOver_crossing' i s h := by
    have hs : cos s = 0 := by nlinarith [sin_sq_add_cos_sq s]
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    exact ⟨i + 1, -s, twistCurve_neg hne hs, fun h => hne h.1⟩
  isOver_xor' i j s t h hne := by
    obtain ⟨-, -, -, hst, h1⟩ := twistCurve_double_point h hne
    rcases h1 with h1 | h1 <;> rw [hst, h1] <;> norm_num

theorem twistPlane_apply (i : Fin 2) (t : ℝ) : twistPlane i t = twistCurve i t := rfl

/-- The crossings are the points on the middle radius. -/
theorem twistPlane_mem_crossings_iff (i : Fin 2) (t : ℝ) :
    twistPlane i t ∈ twistPlane.crossings ↔ cos t = 0 := by
  constructor
  · rintro ⟨j, k, s, u, h1, h2, hne⟩
    obtain ⟨hjk, hs, hu, -⟩ := twistCurve_double_point (h1.trans h2.symm) hne
    have hi : SameParam j i s t ∨ SameParam k i u t := by
      rcases twistPlane.no_triple (h1.trans h2.symm) h2 with h | h | h
      · exact absurd h hne
      · exact Or.inr h
      · exact Or.inl h
    rcases hi with ⟨-, m, hm⟩ | ⟨-, m, hm⟩
    · rw [show t = s - m * (2 * π) by linarith, cos_sub_int_mul_two_pi, hs]
    · rw [show t = u - m * (2 * π) by linarith, cos_sub_int_mul_two_pi, hu]
  · intro h
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    exact ⟨i, i + 1, t, -t, rfl, (twistCurve_neg hne h).symm, fun h => hne h.1⟩

theorem twistPlane_not_mem_crossings (i : Fin 2) {x : ℝ} (hx : cos x = 0) :
    ∀ θ ∈ Ioo 0 π, twistPlane i (x + θ) ∉ twistPlane.crossings := by
  intro θ hθ h
  rw [twistPlane_mem_crossings_iff, cos_add, hx, zero_mul, zero_sub, neg_eq_zero] at h
  have h1 := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h2 := sin_sq_add_cos_sq x
  rw [(mul_eq_zero.1 h).resolve_right h1.ne', hx] at h2
  norm_num at h2

/-- The two circles of the closed full twist, in the thickened annulus. -/
def twistLink : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff (fun i t => !₂[twistCurve i t 0, twistCurve i t 1, 1 / 2 + sin t / 4])
    (fun i => by
      have h := contDiff_euclidean.1 (contDiff_twistCurve i)
      rw [contDiff_euclidean]
      intro a
      fin_cases a
      · exact h 0
      · exact h 1
      · exact contDiff_const.add (contDiff_sin.div_const 4))
    (fun i t => by simp only [periodic_twistCurve i t, sin_add_two_pi])
    (fun i t h => by
      refine deriv_twistCurve_ne_zero i t ?_
      have hd : HasDerivAt (fun u => (!₂[twistCurve i u 0, twistCurve i u 1, 1 / 2 + sin u / 4] :
          EuclideanSpace ℝ (Fin 3))) !₂[twistVelocity i t 0, twistVelocity i t 1, cos t / 4] t := by
        have hb := hasDerivAt_twistCurve i t
        rw [Knot.hasDerivAt_euclidean_iff] at hb ⊢
        intro a
        fin_cases a
        · exact hb 0
        · exact hb 1
        · exact ((hasDerivAt_sin t).div_const 4).const_add (1 / 2)
      rw [hd.deriv] at h
      rw [(hasDerivAt_twistCurve i t).deriv]
      ext a
      fin_cases a
      · simpa using congrFun (congrArg WithLp.ofLp h) 0
      · simpa using congrFun (congrArg WithLp.ofLp h) 1)
    (fun i j s t h => by
      by_contra hne
      have h01 : twistCurve i s = twistCurve j t := by
        ext a
        fin_cases a
        · simpa using congrFun (congrArg WithLp.ofLp h) 0
        · simpa using congrFun (congrArg WithLp.ofLp h) 1
      obtain ⟨-, -, -, hst, h1⟩ := twistCurve_double_point h01 hne
      have h2 : sin s / 4 = sin t / 4 := by
        simpa using congrFun (congrArg WithLp.ofLp h) 2
      rcases h1 with h1 | h1 <;> linarith)

theorem isAnnular_twistLink : twistLink.IsAnnular := by
  intro i t
  have hr := twistRadius_mem i t
  show (1 < twistCurve i t 0 ^ 2 + twistCurve i t 1 ^ 2 ∧
    twistCurve i t 0 ^ 2 + twistCurve i t 1 ^ 2 < 4) ∧
    0 < 1 / 2 + sin t / 4 ∧ 1 / 2 + sin t / 4 < 1
  have hsq : twistCurve i t 0 ^ 2 + twistCurve i t 1 ^ 2 = twistRadius i t ^ 2 := by
    rw [(twistCurve_apply i t).1, (twistCurve_apply i t).2]
    linear_combination twistRadius i t ^ 2 * sin_sq_add_cos_sq t +
      twistRadius i t ^ 2 * sin t ^ 2 * twistSign_sq i
  rw [hsq]
  exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith [neg_one_le_sin t], by linarith [sin_le_one t]⟩

theorem isProjectionOf_twistLink : twistPlane.IsProjectionOf twistLink := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · ext a
    fin_cases a <;> rfl
  · obtain ⟨-, -, -, hst, h1⟩ := twistCurve_double_point h hne
    show sin s = 1 ↔ 1 / 2 + sin t / 4 < 1 / 2 + sin s / 4
    rcases h1 with h1 | h1 <;> rw [hst, h1] <;> norm_num

/-- The code of the two circles: the Hopf link around the puncture, the path from the puncture
meeting first the component `1`. -/
def annularTwist : AnnularPD :=
  ⟨⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩,
    [Sum.inl ((0 : Fin 2), (2 : ZMod 4)), Sum.inl ((0 : Fin 2), (3 : ZMod 4))], by decide⟩

/-- The orientation of the code, for which both crossings are positive. -/
def twistOrientation : annularTwist.toPD.Orientation :=
  ⟨fun d => if d.1.1 = 0 then decide (d.2 = 1 ∨ d.2 = 2) else decide (d.2 = 3 ∨ d.2 = 0),
    by decide, by decide, fun i => i.elim0⟩

/-- The component through a dart of the code. -/
def twistComp (d : Fin 2 × ZMod 4) : Fin 2 := if d.2 = 1 ∨ d.2 = 3 then d.1 else d.1 + 1

/-- The parameter of a dart of the code. -/
def twistPar (d : Fin 2 × ZMod 4) : ℝ := if d.2 = 1 ∨ d.2 = 3 then π / 2 else 3 * π / 2

theorem cos_twistPar (d : Fin 2 × ZMod 4) : cos (twistPar d) = 0 := by
  unfold twistPar
  split_ifs
  · exact cos_pi_div_two
  · rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]

theorem sin_three_half_pi : sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]

/-- The code is read off the projection of the two circles. -/
theorem presents_twistPlane : annularTwist.Presents twistOrientation twistPlane := by
  have hpi := pi_pos
  have hodd : ∀ c : Fin 2, twistComp (c, 1) = c ∧ twistPar (c, 1) = π / 2 := fun c => by
    simp [twistComp, twistPar]
  have heven : ∀ c : Fin 2, twistComp (c, 0) = c + 1 ∧ twistPar (c, 0) = 3 * π / 2 := fun c => by
    have h : ¬ ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) := by decide
    simp [twistComp, twistPar, h]
  have hne : ∀ c : Fin 2, c + 1 ≠ c := by decide
  have hmeet : ∀ c : Fin 2, twistPlane (twistComp (c, 0)) (twistPar (c, 0)) =
      twistPlane (twistComp (c, 1)) (twistPar (c, 1)) := fun c => by
    rw [(heven c).1, (heven c).2, (hodd c).1, (hodd c).2, twistPlane_apply, twistPlane_apply,
      twistCurve_neg (hne c) (by simpa [heven c] using cos_twistPar (c, 0)),
      show π / 2 = -(3 * π / 2) + 2 * π by ring, periodic_twistCurve]
  refine ⟨twistCurve_ne_zero, twistComp, twistPar, fun l => Fin.elim0 l,
    ⟨fun d => ?_, fun c => ⟨hmeet c, fun h => hne c ?_⟩, fun c => ?_, fun c => ?_, ⟨?_, ?_, ?_⟩,
      fun d hd => ?_, ?_⟩,
    ⟨fun a => Fin.elim0 a, fun l => Fin.elim0 l⟩,
    0, fun m => if m.1 = 0 then 1 else 0, fun _ => 0, fun a b hab => ?_, fun m => ?_,
    fun i t ⟨r, hr0, hit⟩ => ?_, fun m => planeDet_twistCurve_ne_zero _ _, fun m => ?_⟩
  · have h : ∀ j : ZMod 4, (j + 2 = 1 ∨ j + 2 = 3) ↔ (j = 1 ∨ j = 3) := by decide
    have h' := h d.2
    constructor <;> simp only [PD.opp, twistComp, twistPar] <;> simp only [h']
  · rw [← (heven c).1, ← (hodd c).1]
    exact h.1
  · refine iff_of_true rfl ?_
    show sin (twistPar (c, 1)) = 1
    rw [(hodd c).2, sin_pi_div_two]
  · refine iff_of_false (by revert c; decide) ?_
    show ¬ 0 < planeDet (deriv (twistCurve _) (twistPar (c, 0)))
      (deriv (twistCurve _) (twistPar (c, 1)))
    rw [planeDet_twistCurve_double (cos_twistPar _) (cos_twistPar _) (by
      rw [(heven c).2, (hodd c).2, sin_three_half_pi, sin_pi_div_two]), (heven c).2,
      sin_three_half_pi]
    norm_num
  · exact fun c _ => (twistPlane_mem_crossings_iff _ _).2 (cos_twistPar (c, 0))
  · intro c _ c' _ h
    have hpt : ∀ k : Fin 2, twistPlane (twistComp (k, 0)) (twistPar (k, 0)) 1 =
        twistSign k * (3 / 2) := fun k => by
      rw [hmeet, (hodd k).1, (hodd k).2]
      simp [twistPlane_apply, twistCurve, twistRadius]
    have h1 := (hpt c).symm.trans ((congrFun (congrArg WithLp.ofLp h) 1).trans (hpt c'))
    by_contra hcc
    rw [twistSign_of_ne hcc] at h1
    have h2 := twistSign_sq c
    rw [show twistSign c = 0 by linarith] at h2
    norm_num at h2
  · rintro p ⟨i, j, s, t, rfl, h2, hst⟩
    obtain ⟨hij, hs, ht, hsin, h1⟩ := twistCurve_double_point h2.symm hst
    have key : ∀ (k : Fin 2) (u : ℝ), cos u = 0 → sin u = 1 →
        twistPlane (twistComp (k, 0)) (twistPar (k, 0)) = twistPlane k u := fun k u hu hu' => by
      rw [hmeet, (hodd k).1, (hodd k).2]
      simp [twistPlane_apply, twistCurve, twistRadius, hu, hu']
    rcases h1 with h1 | h1
    · exact ⟨j, mem_univ _, (key j t ht h1).trans h2⟩
    · exact ⟨i, mem_univ _, key i s hs (by rw [hsin, h1, neg_neg])⟩
  · have hc : ∀ e : Fin 2 × ZMod 4, twistComp (hopfEdge e) = twistComp e := by decide
    have hp : ∀ e : Fin 2 × ZMod 4, ((hopfEdge e).2 = 1 ∨ (hopfEdge e).2 = 3) ↔
        ¬ (e.2 = 1 ∨ e.2 = 3) := by decide
    refine ⟨π, hpi, ⟨hc d, ?_⟩, twistPlane_not_mem_crossings _ (cos_twistPar d)⟩
    show ∃ k : ℤ, twistPar (hopfEdge d) - (twistPar d + π) = k * (2 * π)
    by_cases h : d.2 = 1 ∨ d.2 = 3
    · refine ⟨0, ?_⟩
      simp only [twistPar, hp d, h, not_true_eq_false, if_true, if_false]
      push_cast
      ring
    · refine ⟨-1, ?_⟩
      simp only [twistPar, hp d, h, not_false_eq_true, if_true, if_false]
      push_cast
      ring
  · have : IsEmpty {i : Fin 2 // ∀ t, twistPlane i t ∉ twistPlane.crossings} :=
      ⟨fun ⟨i, hi⟩ => hi (π / 2) ((twistPlane_mem_crossings_iff _ _).2 cos_pi_div_two)⟩
    exact (Nat.card_of_isEmpty).symm
  · have hb : b.1 < 2 := b.2
    have hlt := Fin.lt_def.1 hab
    have ha : a.1 = 0 := by omega
    have hb1 : b.1 = 1 := by omega
    simp [ha, hb1, twistPlane_apply, twistCurve, twistRadius, twistSign, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · refine ⟨twistRadius (if m.1 = 0 then 1 else 0) 0, by
      linarith [(twistRadius_mem (if m.1 = 0 then 1 else 0) 0).1], ?_⟩
    ext a
    fin_cases a <;> simp [twistPlane_apply, AnnularPD.rayPoint, twistCurve]
  · have e0 := congrFun (congrArg WithLp.ofLp hit) 0
    have e1 := congrFun (congrArg WithLp.ofLp hit) 1
    simp only [twistPlane_apply, twistCurve, AnnularPD.rayPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, cos_zero, sin_zero, mul_one, mul_zero] at e0 e1
    have hR : 0 < twistRadius i t := by linarith [(twistRadius_mem i t).1]
    have hs : sin t = 0 := by
      have := congrArg (twistSign i * ·) e1
      simp only [← mul_assoc, twistSign_sq, one_mul, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hR.ne'
    have hc : cos t = 1 := by
      rcases sin_eq_zero_iff_cos_eq.1 hs with h' | h'
      · exact h'
      · rw [h'] at e0
        linarith
    obtain ⟨k, hk⟩ := (cos_eq_one_iff t).1 hc
    fin_cases i
    · exact ⟨(1 : Fin 2), rfl, k, by linarith⟩
    · exact ⟨(0 : Fin 2), rfl, k, by linarith⟩
  · have hθ : ∀ i, ∀ τ ∈ Ioc (0 : ℝ) (π / 2),
        twistPlane i (3 * π / 2 + τ) ∉ twistPlane.crossings := fun i τ hτ =>
      twistPlane_not_mem_crossings i (by simpa [heven] using cos_twistPar (0, 0)) τ
        ⟨hτ.1, by linarith [hτ.2]⟩
    have hmem : ∀ (i : Fin 2) (d : Fin 2 × ZMod 4), twistComp d = i → twistPar d = 3 * π / 2 →
        ∃ θ > 0, SameParam i (twistComp d) 0 (twistPar d + θ) ∧ ∀ τ ∈ Ioc 0 θ,
          twistPlane (twistComp d) (twistPar d + τ) ∉ twistPlane.crossings := fun i d hd hd' => by
      rw [hd, hd']
      exact ⟨π / 2, by positivity, ⟨rfl, -1, by push_cast; ring⟩, hθ i⟩
    have h1 : 0 < planeDet (deriv (twistPlane 1) 0) (twistPlane 1 0) := by
      show 0 < planeDet (deriv (twistCurve 1) 0) (twistCurve 1 0)
      rw [planeDet_twistCurve]
      norm_num [twistSign, twistRadius]
    have h0 : ¬ 0 < planeDet (deriv (twistPlane 0) 0) (twistPlane 0 0) := by
      show ¬ 0 < planeDet (deriv (twistCurve 0) 0) (twistCurve 0 0)
      rw [planeDet_twistCurve]
      norm_num [twistSign, twistRadius]
    have h02 : twistPar (0, 2) = 3 * π / 2 := if_neg (by decide)
    have hm : m = (0 : Fin 2) ∨ m = (1 : Fin 2) := (by decide : ∀ m : Fin 2, m = 0 ∨ m = 1) m
    rcases hm with rfl | rfl
    · show AnnularPD.IsMeeting annularTwist _ _ _ _ _ 1 0
        (Sum.inl (((0 : Fin 2), (2 : ZMod 4)) : annularTwist.toPD.Dart))
      simp only [AnnularPD.IsMeeting]
      rw [if_pos h1]
      exact ⟨by decide, by decide, hmem 1 (0, 2) (by decide) h02⟩
    · show AnnularPD.IsMeeting annularTwist _ _ _ _ _ 0 0
        (Sum.inl (((0 : Fin 2), (3 : ZMod 4)) : annularTwist.toPD.Dart))
      simp only [AnnularPD.IsMeeting]
      rw [if_neg h0]
      exact ⟨by decide, by decide, hmem 0 (1, 0) (by decide) (heven 1).2⟩

/-- **The closed full twist of two antiparallel strands has this code.** -/
theorem isDiagramOf_twistLink : annularTwist.IsDiagramOf twistOrientation twistLink :=
  ⟨twistLink, twistPlane, ⟨1, fun _ => twistLink,
    fun i => (twistLink.contMDiff i).comp contMDiff_snd, Knot.Link.ext fun _ _ => rfl, rfl,
    fun _ => isAnnular_twistLink⟩,
    isProjectionOf_twistLink, presents_twistPlane⟩

/-- The point of the disc below a point of the `i`-th strand. -/
def twistPoint (i : Fin 2) (t : ℝ) : ℂ :=
  (twistSign i * cos (2 * π * t) / 2) • (1 : ℂ) + (-(sin (2 * π * t) / 2)) • Complex.I

theorem twistPoint_re_im (i : Fin 2) (t : ℝ) :
    (twistPoint i t).re = twistSign i * cos (2 * π * t) / 2 ∧
      (twistPoint i t).im = -(sin (2 * π * t) / 2) := by
  constructor <;> simp [twistPoint, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem norm_twistPoint_lt (i : Fin 2) (t : ℝ) : ‖twistPoint i t‖ < 1 := by
  obtain ⟨hre, him⟩ := twistPoint_re_im i t
  rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply, hre, him]
  have h : twistSign i * cos (2 * π * t) / 2 * (twistSign i * cos (2 * π * t) / 2) =
      cos (2 * π * t) ^ 2 / 4 := by
    linear_combination cos (2 * π * t) ^ 2 / 4 * twistSign_sq i
  rw [h]
  nlinarith [sin_sq_add_cos_sq (2 * π * t)]

/-- The height of a point of the `i`-th strand: the strand `0` runs upwards, the strand `1`
downwards. -/
def twistHeight (i : Fin 2) (t : ℝ) : ℝ := (1 - twistSign i) / 2 + twistSign i * t

theorem twistHeight_eq (t : ℝ) : twistHeight 0 t = t ∧ twistHeight 1 t = 1 - t := by
  constructor <;> simp [twistHeight, twistSign]
  ring

/-- The vertical velocity of a strand. -/
theorem deriv_twist_snd (i : Fin 2) (t : ℝ) :
    (deriv (fun u : ℝ => (twistPoint i u, twistHeight i u)) t).2 = twistSign i := by
  have hz : DifferentiableAt ℝ (twistPoint i) t := by unfold twistPoint; fun_prop
  have hh : HasDerivAt (twistHeight i) (twistSign i) t :=
    (((hasDerivAt_id' t).const_mul (twistSign i)).const_add ((1 - twistSign i) / 2)).congr_deriv
      (mul_one _)
  rw [(hz.hasDerivAt.prodMk hh).deriv]

theorem twistSign_ne_zero (i : Fin 2) : twistSign i ≠ 0 := fun h => by
  have := twistSign_sq i
  rw [h] at this
  norm_num at this

/-- The full twist of two strands, the strand `0` run upwards and the strand `1` downwards. -/
def antiparallelTwist : Knot.BalancedTangle 2 0 where
  arc i t := (twistPoint i t, twistHeight i t)
  circle j := j.elim0
  arc_contDiff i := by unfold twistPoint twistHeight; fun_prop
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h := twistSign_ne_zero i (by rw [← deriv_twist_snd i t, h]; rfl)
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    rw [(twistPoint_re_im _ _).1, (twistPoint_re_im _ _).1] at hre
    rw [(twistPoint_re_im _ _).2, (twistPoint_re_im _ _).2] at him
    by_cases hi : i = i'
    · subst hi
      exact ⟨rfl, mul_left_cancel₀ (twistSign_ne_zero i) (by simpa [twistHeight] using h2)⟩
    · exfalso
      have ht : t' = 1 - t := by
        simp only [twistHeight, twistSign_of_ne hi] at h2
        refine mul_left_cancel₀ (twistSign_ne_zero i) ?_
        linarith
      have harg : 2 * π * (1 - t) = 2 * π - 2 * π * t := by ring
      rw [ht, harg, cos_two_pi_sub, twistSign_of_ne hi] at hre
      rw [ht, harg, sin_two_pi_sub] at him
      have hc : cos (2 * π * t) = 0 :=
        mul_left_cancel₀ (twistSign_ne_zero i) (by linarith)
      have hs : sin (2 * π * t) = 0 := by linarith
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [hc, hs] at this
      norm_num at this
  circle_injective j := j.elim0
  arc_ne_circle i j := j.elim0
  arc_mem_openCylinder i t ht := by
    refine ⟨mem_ball_zero_iff.2 (norm_twistPoint_lt i t), ?_⟩
    fin_cases i
    · show twistHeight 0 t ∈ _
      rw [(twistHeight_eq t).1]
      exact ht
    · show twistHeight 1 t ∈ _
      rw [(twistHeight_eq t).2]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem i := by
    refine ⟨mem_ball_zero_iff.2 (norm_twistPoint_lt i 0), ?_⟩
    fin_cases i <;> simp [twistHeight, twistSign]
  arc_one_mem i := by
    refine ⟨mem_ball_zero_iff.2 (norm_twistPoint_lt i 1), ?_⟩
    fin_cases i <;> simp [twistHeight, twistSign]
  arc_zero_transverse i := by rw [deriv_twist_snd i 0]; exact twistSign_ne_zero i
  arc_one_transverse i := by rw [deriv_twist_snd i 1]; exact twistSign_ne_zero i
  balanced := by
    have h : {p : Fin 2 × Bool | twistHeight p.1 (bif p.2 then 1 else 0) = 0} =
        {((0 : Fin 2), false), ((1 : Fin 2), true)} := by
      ext ⟨i, b⟩
      fin_cases i <;> cases b <;> simp [twistHeight, twistSign]
    rw [h, ncard_pair (by decide)]

/-- The two circles are the closed strands: over the point `x + y i` at the height `h` they have the
radius `3/2 + x/2`, the angle `2 π h` and the height `1/2 - y/2`. -/
theorem twistLink_two_pi_mul (i : Fin 2) (t : ℝ) : twistLink i (2 * π * t) =
    !₂[(3 / 2 + (antiparallelTwist.arc i t).1.re / 2) * cos (2 * π * (antiparallelTwist.arc i t).2),
      (3 / 2 + (antiparallelTwist.arc i t).1.re / 2) * sin (2 * π * (antiparallelTwist.arc i t).2),
      1 / 2 - (antiparallelTwist.arc i t).1.im / 2] := by
  show !₂[twistCurve i (2 * π * t) 0, twistCurve i (2 * π * t) 1, 1 / 2 + sin (2 * π * t) / 4] = _
  have h : cos (2 * π * twistHeight i t) = cos (2 * π * t) ∧
      sin (2 * π * twistHeight i t) = twistSign i * sin (2 * π * t) := by
    fin_cases i
    · simp [(twistHeight_eq t).1, twistSign]
    · simp [(twistHeight_eq t).2, twistSign, mul_sub]
  simp only [antiparallelTwist, twistPoint_re_im, h, twistCurve, twistRadius]
  ext a
  fin_cases a <;> simp [-mul_eq_mul_right_iff] <;> ring

end TangleClosure

end FurtherTheory

end
