/-
The cup product on a listed triangle is the official cup product of cochains.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

/-!
# The cup product on a listed triangle

In the proofs on listed complexes the vertices are natural numbers, a triangle is a list of three
of them, and a cochain of degree one is a function of pairs of vertices.  The tuples of natural
numbers are the simplices of the nerve of the codiscrete category on `ℕ`, the functions of pairs
are its integral cochains of degree one, and the value of the proofs on a triangle is the value of
the official cup product `AlgebraicTopology.cochainCup` on it.

## Main results

* `Published2.Links.SimplicialCochain.edgeCochain`: functions of pairs as cochains.
* `Published2.Links.SimplicialCochain.cupValue_eq`: the two cup products agree.
-/

open AlgebraicTopology CategoryTheory Simplicial

namespace Published2.Links.SimplicialCochain

/-- The functions of pairs of natural numbers are the integral cochains of degree one on the
simplicial set of all tuples of natural numbers. -/
def edgeCochain : (ℕ → ℕ → ℤ) ≃ₗ[ℤ] (nerve (Codiscrete ℕ) _⦋1⦌ → ℤ) where
  toFun c σ := c (Codiscrete.equivFun σ 0) (Codiscrete.equivFun σ 1)
  invFun φ x y := φ (Codiscrete.equivFun.symm ![x, y])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := by
    funext x y
    simp only [Equiv.apply_symm_apply]
    rfl
  right_inv φ := funext fun σ => congrArg φ <| Codiscrete.equivFun.symm_apply_eq.2 <|
    funext fun i => by fin_cases i <;> rfl

/-- The simplex of a list of vertices: a missing vertex is the vertex `0`, as in the proofs. -/
def listedTriangle (u : List ℕ) : nerve (Codiscrete ℕ) _⦋2⦌ :=
  Codiscrete.equivFun.symm fun i => u.getD i 0

/-- The cup product of the proofs on a listed triangle is the official cup product of the two
cochains at that triangle, for all functions of pairs and all lists. -/
theorem cupValue_eq (c e : ℕ → ℕ → ℤ) (u : List ℕ) :
    LowDimensionalTopology.ListedGroup.cupValue c e u =
      cochainCup (LinearMap.mul ℤ ℤ) 1 1 (edgeCochain c) (edgeCochain e) (listedTriangle u) :=
  rfl

end Published2.Links.SimplicialCochain
