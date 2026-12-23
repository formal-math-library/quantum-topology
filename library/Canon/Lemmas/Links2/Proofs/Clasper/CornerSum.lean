import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Published2.BooleanCube.AlternatingSum

/-!
# Signed sums over the resolutions of an unfolding

The members of an unfolding of a singular link at the vertices of the cube `[-1, 1]^k` are its
resolutions. The proofs take the sum of a function over them, with the sign that changes when one
double point is resolved in the other way. It is the official alternating sum over the vertices of a
cube.

## Main results

* `Published2.Links.Clasper.cornerSum_eq_alternatingSum`
-/

open Finset Clasper Clasper.TreeSurgery

namespace Published2.Links.Clasper

/-- **Signed sums over the resolutions.** The signed sum of a function `h` over the members of the
family `F` at the vertices of the cube is the official alternating sum of the function that takes a
vertex to the value of `h` at the member. -/
theorem cornerSum_eq_alternatingSum {M G : Type*} [AddCommGroup G] {a c k : ℕ}
    (h : (CurveParam a c → M) → G) (F : (Fin k → ℝ) → CurveParam a c → M) :
    cornerSum h F = BooleanCube.alternatingSum fun ε => h (F (corner ε)) := by
  refine sum_congr rfl fun ε _ => congrArg (· • _) ?_
  simp [cornerSign, prod_ite]

end Published2.Links.Clasper
