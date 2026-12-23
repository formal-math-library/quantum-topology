/-
Hitchin's connection in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveSections
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SecondOrder

/-!
# Hitchin's connection in homogeneous coordinates of the moduli space

In homogeneous coordinates a holomorphic section is a homogeneous polynomial.  Where the moduli
space is rigid every family of operators with the properties of Hitchin's gives, up to scalars, the
connection that differentiates the coefficients of the polynomials and corrects this by a
differential operator of order two with quadratic coefficients.

## Main result

* `FurtherTheory.Faithful.IsHitchinFrame.exists_deriv_eval_sub_eq`
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace FurtherTheory.Faithful.IsHitchinFrame

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The operators on the homogeneous polynomials in the coordinates, in terms of the derivatives of
their values in the parameter. -/
theorem frameOperator_eval_eq_deriv (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ W) (hm : moduliDim g n + 2 = 2 * m) {k : ℕ+} (l : ℕ) (i : Fin N)
    {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k) {s : IrrTotal Q → ℂ}
    (hs : ∀ p, s p = MvPolynomial.eval (Z y p.1) P) (p : IrrTotal Q) :
    frameOperator Z q k l y i s p =
      deriv (fun t : ℝ => MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0 -
        MvPolynomial.eval (Z y p.1) (SecondOrder.operator (q y i) P) / (2 * ((k : ℕ) + l)) := by
  have h1 : HasDerivAt
      (fun t : ℝ => MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P)
      (∑ a, MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a P) * frameVelocity Z y i p a) 0 := by
    have h2 := hasDerivAt_pi.2 (hF.hasDerivAt_frame hy i p)
    have h3 := ((hasFDerivAt_eval P (Z y p.1)).restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h2
      (by simp)
    simpa [Function.comp_def] using h3
  rw [hF.frameOperator_eval hy hm l i hP hs p, h1.deriv, SecondOrder.operator_apply,
    div_eq_inv_mul]

/-- **Hitchin's connection in homogeneous coordinates** is, up to scalars, given by the differential
operators of order two with the coefficients `q`. -/
theorem exists_deriv_eval_sub_eq (hF : IsHitchinFrame Q C W Z q) (hm : moduliDim g n + 2 = 2 * m)
    (hm' : m = 2 * Nat.gcd n d.val)
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
    {k : ℕ+} (hQ : IsRigid Q k)
    {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hU : IsCoordinateFamily Q C k U) : ∃ c : EuclideanSpace ℝ (Fin N) → Fin N → ℂ,
      ∀ y ∈ W, ∀ i, ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k → ∀ p : IrrTotal Q,
        deriv (fun t : ℝ => MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0 -
          U y i (fun p => MvPolynomial.eval (Z y p.1) P) p =
        MvPolynomial.eval (Z y p.1) (SecondOrder.operator (q y i) P) / (2 * (k : ℕ) + m) +
          c y i * MvPolynomial.eval (Z y p.1) P := by
  have h1 : ∀ y i, ∃ a : ℂ, y ∈ W →
      ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y),
        frameOperator Z q k (Nat.gcd n d.val) y i s = U y i s + a • s := fun y i => by
    by_cases hy : y ∈ W
    · obtain ⟨a, ha⟩ := (hU.isCoordinateOperator y i).exists_eq_add_smul hQ
        (hF.isCoordinateOperator hm hD hy k i)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose c hc using h1
  refine ⟨c, fun y hy i P hP p => ?_⟩
  have h2 : (fun p : IrrTotal Q => MvPolynomial.eval (Z y p.1) P) ∈
      Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y) := by
    have h3 := aeval_mem_verlindeFibre (hF.mem_verlindeFibre y hy) hP
    rwa [funext (aeval_function_apply _ P)] at h3
  have h3 := congrFun (hc y i hy _ h2) p
  rw [hF.frameOperator_eval_eq_deriv hy hm _ i hP (fun _ => rfl) p, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h3
  have h4 : (2 * ((k : ℕ) + Nat.gcd n d.val : ℂ)) = 2 * (k : ℕ) + m := by
    rw [hm']
    push_cast
    ring
  rw [← h4]
  linear_combination h3

end FurtherTheory.Faithful.IsHitchinFrame
