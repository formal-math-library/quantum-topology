/-
The velocities, products and classes of closed curves on the flat torus.
-/
import Canon.Goldman.LoopBracket
import Canon.Lemmas.Goldman.Torus.Lift

/-!
# Velocities and products of curves on the flat torus

For the curves given by lifts the velocities, and for straight lines the products at crossings and
the free homotopy classes, are computed.
-/

open scoped Manifold ContDiff
open Manifold Set Real

noncomputable section

namespace Goldman.Torus

/-- The velocity of the curve at `exp a` is the derivative of the lift at `a`. -/
theorem Lift.circleVelocity_curve (L : Lift) {a : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h : HasDerivAt L.toFun v a) : circleVelocity L.curve (Circle.exp a) = v :=
  L.mfderiv_curve h

/-- The velocity of a straight line. -/
theorem circleVelocity_line (m n : ℤ) (q : EuclideanSpace ℝ (Fin 2)) (s : Circle) :
    circleVelocity (line m n q).curve s = (1 / (2 * π)) • vec m n := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  refine (line m n q).circleVelocity_curve ?_
  exact (((hasDerivAt_id a).div_const (2 * π)).smul_const (vec m n)).const_add q

/-- A point of the loop traced by a path, at the parameter `exp (2π u)`. -/
theorem circleMapOfLoop_exp {X : Type*} [TopologicalSpace X] {p : X} (P : Path p p) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : circleMapOfLoop P (Circle.exp (2 * π * u)) = P.extend u := by
  have h : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      (Circle.exp (2 * π * u)) = (u : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  show AddCircle.liftIco 1 0 P.extend
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm _) = _
  rw [h]
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · subst h1
    rw [show ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by simp,
      AddCircle.liftIco_coe_apply (by norm_num), P.extend_zero, P.extend_one]
  · exact AddCircle.liftIco_coe_apply ⟨hu.1, by simpa using h1⟩

/-- The product of two straight lines at a crossing is freely homotopic to the line whose
direction is the sum of theirs. -/
theorem mk_productLoop_line (m n m' n' : ℤ) (q r x : EuclideanSpace ℝ (Fin 2)) (s t : Circle)
    (h : (line m n q).curve s = (line m' n' r).curve t) :
    FreeLoopClass.mk (productLoop (line m n q).curve (line m' n' r).curve s t h) =
      FreeLoopClass.mk ⟨(line (m + m') (n + n') x).curve,
        (line (m + m') (n + n') x).curve.contMDiff.continuous⟩ := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  obtain ⟨b, rfl⟩ := Circle.exp_surjective t
  have hA : ∀ (m₁ n₁ : ℤ) (q₁ : EuclideanSpace ℝ (Fin 2)) (a₁ u : ℝ),
      (line m₁ n₁ q₁).curve (Circle.exp a₁ * Circle.exp (2 * π * u)) =
        FlatTorus.proj ((q₁ + (a₁ / (2 * π)) • vec m₁ n₁) + u • vec m₁ n₁) := by
    intro m₁ n₁ q₁ a₁ u
    rw [← Circle.exp_add, Lift.curve_exp]
    simp only [line]
    rw [show (a₁ + 2 * π * u) / (2 * π) = a₁ / (2 * π) + u by field_simp, add_smul, ← add_assoc]
  set A := q + (a / (2 * π)) • vec m n with hAdef
  set B := r + (b / (2 * π)) • vec m' n' with hBdef
  have hAB : FlatTorus.proj A = FlatTorus.proj B := by
    rw [Lift.curve_exp, Lift.curve_exp] at h
    exact h
  refine Quotient.sound (homotopic_of_lifts
    (fun u => A + min (2 * u) 1 • vec m n + max (2 * u - 1) 0 • vec m' n')
    (fun u => x + u • vec (m + m') (n + n')) (by fun_prop) (by fun_prop) (fun u hu => ?_)
    (fun u _ => ?_) ?_)
  · rw [productLoop, circleMapOfLoop_exp _ hu, Path.extend_apply _ hu, Path.trans_apply]
    split_ifs with hu2
    · replace hu2 : u ≤ 1 / 2 := hu2
      refine (hA m n q a (2 * u)).trans ?_
      rw [min_eq_left (by linarith), max_eq_right (by linarith), zero_smul, add_zero, hAdef]
    · replace hu2 : 1 / 2 < u := not_le.1 hu2
      rw [Path.cast_coe]
      refine (hA m' n' r b (2 * u - 1)).trans ?_
      rw [min_eq_right (by linarith), max_eq_left (by linarith), one_smul, ← hBdef,
        FlatTorus.proj_add B, FlatTorus.proj_add (A + vec m n)]
      congr 1
      have := proj_add_smul_vec A 1 m n
      rw [Int.cast_one, one_smul] at this
      rw [this, hAB]
  · exact ((line _ _ x).curve_exp _).trans (by simp [line])
  · ext i
    fin_cases i <;> simp [vec] <;> norm_num <;> ring

/-- Straight lines are freely homotopic only if their directions agree. -/
theorem eq_of_mk_line_eq {m n m' n' : ℤ} {q r : EuclideanSpace ℝ (Fin 2)}
    (h : FreeLoopClass.mk (⟨(line m n q).curve, (line m n q).curve.contMDiff.continuous⟩ :
        C(Circle, FlatTorus 2)) =
      FreeLoopClass.mk ⟨(line m' n' r).curve, (line m' n' r).curve.contMDiff.continuous⟩) :
    m = m' ∧ n = n' :=
  eq_of_homotopic_line (Quotient.exact h)

end Goldman.Torus

end
