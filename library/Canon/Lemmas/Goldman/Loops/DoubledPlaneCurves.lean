/-
Two circles that cross once in the plane with a doubled half-plane.
-/
import Canon.Goldman.LoopBracket
import Canon.Lemmas.Goldman.Torus.Orientation
import Canon.Lemmas.Manifold.DoubledHalfPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A single crossing in a contractible surface

The unit circle in one sheet of the plane with a doubled half-plane and its translate by `(1, 0)`
in the other sheet meet once, transversally: below the axis they lie in different sheets.

## Main results

* `Goldman.DoubledPlane.meetsInGeneralPosition`: they are in general position.
* `Goldman.DoubledPlane.exists_unique_crossing`: they cross once, with nonzero sign.
-/

open scoped Manifold ContDiff
open Manifold DoubledHalfPlane

noncomputable section

namespace Goldman.DoubledPlane

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-- A complex number as a point of the plane. -/
def toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap

/-- The coordinates of a complex number. -/
theorem toPlane_apply (z : ℂ) : toPlane z 0 = z.re ∧ toPlane z 1 = z.im :=
  ⟨rfl, rfl⟩

/-- The circle of radius one about `c` in the sheet `k`. -/
def round (k : Bool) (c : ℂ) : C^∞⟮𝓡 1, Circle; 𝓡 2, DoubledHalfPlane⟯ :=
  ⟨fun z => copy k (toPlane (c + (z : ℂ))),
    (contMDiff_copy k).comp ((toPlane.contDiff.comp
      (contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun w : ℂ => c + w)).contMDiff.comp
        contMDiff_coe_sphere)⟩

/-- The velocity of the circle at `s` is `i s`. -/
theorem circleVelocity_round (k : Bool) (c : ℂ) (s : Circle) :
    circleVelocity (round k c) s = toPlane ((s : ℂ) * Complex.I) := by
  have hd : HasDerivAt (fun u : ℝ => toPlane (c + (s : ℂ) * Complex.exp (u * Complex.I)))
      (toPlane ((s : ℂ) * Complex.I)) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => Complex.exp (u * Complex.I)) Complex.I 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp
    exact toPlane.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((h1.const_mul (s : ℂ)).const_add c)
  have hfun : (fun u : ℝ => round k c (s * Circle.exp u)) =
      copy k ∘ fun u : ℝ => toPlane (c + (s : ℂ) * Complex.exp (u * Complex.I)) :=
    funext fun u => rfl
  show (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u : ℝ => round k c (s * Circle.exp u)) 0) (1 : ℝ) = _
  rw [hfun, mfderiv_comp (0 : ℝ) ((contMDiff_copy k).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt, mfderiv_copy, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  show (1 : ℝ) • toPlane ((s : ℂ) * Complex.I) = _
  rw [one_smul]

/-- The first circle. -/
abbrev first : C^∞⟮𝓡 1, Circle; 𝓡 2, DoubledHalfPlane⟯ := round false 0

/-- The second circle. -/
abbrev second : C^∞⟮𝓡 1, Circle; 𝓡 2, DoubledHalfPlane⟯ := round true 1

/-- A circle has no self crossing. -/
theorem round_injective (k : Bool) (c : ℂ) : Function.Injective (round k c) := fun z w h => by
  have h1 := Complex.orthonormalBasisOneI.repr.injective (copy_injective k h)
  exact Circle.ext (add_left_cancel h1)

/-- At a common point the parameters are `(1 + i √3)/2` and `(-1 + i √3)/2`. -/
theorem of_first_eq_second {s t : Circle} (h : first s = second t) :
    (s : ℂ).re = 1 / 2 ∧ (t : ℂ).re = -1 / 2 ∧ (s : ℂ).im = (t : ℂ).im ∧ 0 < (s : ℂ).im := by
  obtain ⟨h1, h2⟩ := copy_eq_copy_iff.1 h
  have e : (0 : ℂ) + (s : ℂ) = 1 + (t : ℂ) := Complex.orthonormalBasisOneI.repr.injective h1
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  have ns := Circle.normSq_coe s
  have nt := Circle.normSq_coe t
  simp [Complex.normSq_apply] at er ei ns nt
  have hp : 0 < toPlane ((0 : ℂ) + (s : ℂ)) 1 := h2.resolve_left Bool.false_ne_true
  rw [zero_add, (toPlane_apply _).2] at hp
  refine ⟨?_, ?_, ei, hp⟩ <;> nlinarith

/-- There is a common point. -/
theorem exists_first_eq_second : ∃ s t, first s = second t := by
  have hre : ∀ θ : ℝ, (Circle.exp θ : ℂ).re = Real.cos θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ θ : ℝ, (Circle.exp θ : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine ⟨Circle.exp (Real.pi / 3), Circle.exp (Real.pi - Real.pi / 3),
    copy_eq_copy_iff.2 ⟨congrArg toPlane (Complex.ext ?_ ?_), Or.inr ?_⟩⟩
  · rw [Complex.add_re, Complex.add_re, hre, hre, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [Complex.add_im, Complex.add_im, him, him, Real.sin_pi_sub, Complex.zero_im, Complex.one_im]
  · rw [(toPlane_apply _).2, Complex.add_im, him, Complex.zero_im, zero_add,
      Real.sin_pi_div_three]
    positivity

/-- Common points are unique. -/
theorem first_eq_second_unique {s t s' t' : Circle} (h : first s = second t)
    (h' : first s' = second t') : s = s' ∧ t = t' := by
  obtain ⟨a, b, c, d⟩ := of_first_eq_second h
  obtain ⟨a', b', c', d'⟩ := of_first_eq_second h'
  have ns := Circle.normSq_coe s
  have ns' := Circle.normSq_coe s'
  simp [Complex.normSq_apply, a, a'] at ns ns'
  have hi : (s : ℂ).im = (s' : ℂ).im := by nlinarith
  exact ⟨Circle.ext (Complex.ext (a.trans a'.symm) hi),
    Circle.ext (Complex.ext (b.trans b'.symm) (c.symm.trans (hi.trans c')))⟩

/-- The velocities at the common point have nonzero determinant. -/
theorem det_ne_zero {s t : Circle} (h : first s = second t) :
    circleVelocity first s 0 * circleVelocity second t 1 -
      circleVelocity first s 1 * circleVelocity second t 0 ≠ 0 := by
  obtain ⟨a, b, c, d⟩ := of_first_eq_second h
  rw [circleVelocity_round, circleVelocity_round, (toPlane_apply _).1, (toPlane_apply _).2,
    (toPlane_apply _).1, (toPlane_apply _).2]
  simp [a, b, ← c]
  intro h0
  linarith

/-- The circles are immersions. -/
theorem circleVelocity_round_ne_zero (k : Bool) (c : ℂ) (s : Circle) :
    circleVelocity (round k c) s ≠ 0 := by
  rw [circleVelocity_round]
  exact fun h => mul_ne_zero (Circle.coe_ne_zero s) Complex.I_ne_zero
    (Complex.orthonormalBasisOneI.repr.injective (h.trans (map_zero _).symm))

/-- The two circles are in general position. -/
theorem meetsInGeneralPosition : MeetsInGeneralPosition first second := by
  refine ⟨circleVelocity_round_ne_zero _ _, circleVelocity_round_ne_zero _ _,
    Set.Subsingleton.finite fun p hp q hq =>
      Prod.ext (first_eq_second_unique hp hq).1 (first_eq_second_unique hp hq).2,
    fun s t h => ⟨?_, fun s' hs => round_injective _ _ hs, fun t' ht => round_injective _ _ ht⟩⟩
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
  simp at h0 h1
  have hd := det_ne_zero h
  constructor
  · refine (mul_eq_zero.1 (?_ : a * (circleVelocity first s 0 * circleVelocity second t 1 -
      circleVelocity first s 1 * circleVelocity second t 0) = 0)).resolve_right hd
    linear_combination circleVelocity second t 1 * h0 - circleVelocity second t 0 * h1
  · refine (mul_eq_zero.1 (?_ : b * (circleVelocity first s 0 * circleVelocity second t 1 -
      circleVelocity first s 1 * circleVelocity second t 0) = 0)).resolve_right hd
    linear_combination circleVelocity first s 0 * h1 - circleVelocity first s 1 * h0

/-- The two circles cross once, with nonzero sign in every orientation. -/
theorem exists_unique_crossing (o : Manifold.Orientation (𝓡 2) DoubledHalfPlane) :
    ∃ st : {st : Circle × Circle // first st.1 = second st.2},
      intersectionSign o first second st.1.1 st.1.2 ≠ 0 ∧ ∀ st', st' = st := by
  obtain ⟨s, t, h⟩ := exists_first_eq_second
  refine ⟨⟨(s, t), h⟩, fun h0 => ?_, fun st' =>
    Subtype.ext (Prod.ext (first_eq_second_unique st'.2 h).1 (first_eq_second_unique st'.2 h).2)⟩
  set f := Module.Ray.someVector (o.toFun (first s)) with hf
  have h1 : ((SignType.sign (f (Torus.pair (circleVelocity first s) (circleVelocity second t)) : ℝ) :
      SignType) : ℤ) = 0 := h0
  have hv : (f (Torus.pair (circleVelocity first s) (circleVelocity second t)) : ℝ) = 0 := by
    rcases lt_trichotomy (f (Torus.pair (circleVelocity first s) (circleVelocity second t)) : ℝ) 0
      with hc | hc | hc
    · simp [sign_neg hc] at h1
    · exact hc
    · simp [sign_pos hc] at h1
  have hd := (Torus.alternatingMap_pair f _ _).symm.trans hv
  refine (o.toFun (first s)).someVector_ne_zero (AlternatingMap.ext fun v => ?_)
  have hbase := (mul_eq_zero.1 hd).resolve_left (det_ne_zero h)
  have hv' : v = Torus.pair (v (Fin.cast finrank_euclideanSpace_fin.symm 0))
      (v (Fin.cast finrank_euclideanSpace_fin.symm 1)) := by
    funext i
    have hi : i = Fin.cast finrank_euclideanSpace_fin.symm
        (Fin.cast finrank_euclideanSpace_fin i) := by simp
    generalize Fin.cast finrank_euclideanSpace_fin i = j at hi
    subst hi
    fin_cases j <;> simp [Torus.pair]
  rw [hv']
  exact (Torus.alternatingMap_pair f _ _).trans (mul_eq_zero_of_right _ hbase)

end Goldman.DoubledPlane

end
