/-
The HOMFLY polynomial on skein triples in a ball: a crossing change that changes the polynomial.
-/
import Canon.Lemmas.Diagram.HopfSkeinTriple
import Canon.Lemmas.Homfly.PolynomialSkein
import Canon.Lemmas.SkeinInduction.Ball
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The HOMFLY polynomial on skein triples in a ball

The HOMFLY polynomial `Homfly.polynomial` satisfies `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` on the skein
triples in the balls of the 3-sphere.  The two links `L₊` and `L₋` of such a triple need not have
the same polynomial: if they always had, the polynomial of a link would depend on the number of
its components only, by skein induction, whereas the Hopf link and the trivial link with two
components have different polynomials.

## Main results

* `Homfly.polynomial_hopfLink_ne_unlink_two`: the Hopf link and the trivial link with two
  components have different HOMFLY polynomials.
* `Homfly.exists_isSkeinTriple_polynomial_ne`: there is a skein triple in a ball whose links `L₊`
  and `L₋` have different HOMFLY polynomials.
-/

open scoped Manifold

namespace Homfly

open Knot LaurentPolynomial

/-- The Hopf link and the trivial link with two components have different HOMFLY polynomials. -/
theorem polynomial_hopfLink_ne_unlink_two :
    polynomial hopfLink.toSphere ≠ polynomial (unlink 2).toSphere := by
  intro h
  obtain ⟨P, M, Z, hT, hP, hM, hZ⟩ := Diagram.exists_isSkeinTriple_unlink_hopfLink
  have h1 := polynomial_skein_diagram (n := 1) (m := 0) ⟨P, M, Z, hT, hP, hM, hZ⟩
  rw [h, polynomial_unknot, polynomial_unlink_two] at h1
  have h2 := congrArg laurentEval h1
  simp only [map_sub, map_mul, map_one, laurentEval_C_T, laurentEval_T] at h2
  norm_num at h2

/-- **A crossing change that changes the HOMFLY polynomial.**  There is a skein triple
`(L₊, L₋, L₀)` in a ball of the 3-sphere whose links `L₊` and `L₋` have different HOMFLY
polynomials: otherwise, by skein induction, every link would have the polynomial of the trivial
link with the same number of components. -/
theorem exists_isSkeinTriple_polynomial_ne :
    ∃ (n m : ℕ) (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 ∧
        polynomial Kp ≠ polynomial Km := by
  by_contra hcon
  have hall : ∀ (n m : ℕ)
      (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
        polynomial Kp = polynomial Km := fun n m Kp Km K0 hT => by
    by_contra hne
    exact hcon ⟨n, m, Kp, Km, K0, hT, hne⟩
  have key := Knot.skein_induction_ball_toSphere
    (Q := fun n K => polynomial K = polynomial (unlink (n + 1)).toSphere)
    (fun n K K' hK => by rw [polynomial_eq_of_equivalent hK.equivalent])
    (fun n => rfl)
    (fun n m Kp Km K0 hT _ => by rw [hall n m Kp Km K0 hT])
  exact polynomial_hopfLink_ne_unlink_two (key 1 hopfLink.toSphere)

end Homfly
