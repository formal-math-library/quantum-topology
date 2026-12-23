/-
The truncated algebras of trivalent graphs of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Trivalent
import Canon.Published2.TrivalentGraphs

/-!
# The truncated algebras of trivalent graphs

The isomorphism of the algebra of trivalent graphs of the proofs with the official one takes the
empty graph to the empty graph and the ideal of the graphs of degree greater than `n` onto the
official one.  So it descends to the quotients by these ideals.

## Main statements

* `Published2.Links.Jacobi.trivalentSpaceEquiv_emptyGraphClass`: the empty graph.
* `Published2.Links.Jacobi.map_degreeGTIdeal`: the graphs of degree greater than `n`.
* `Published2.Links.Jacobi.truncatedTrivalentEquiv`: the truncated algebras.
-/

noncomputable section

open Jacobi Canon.FiniteType

namespace Published2.Links.Jacobi

variable (R : Type) [CommRing R]

/-- **The empty graph.**  The class of the empty graph in the algebra of trivalent graphs of the
proofs is the official class of the empty graph. -/
theorem trivalentSpaceEquiv_emptyGraphClass :
    trivalentSpaceEquiv R TrivalentSpace.emptyGraphClass = TrivalentGraphs.emptyGraph R :=
  (map_one (trivalentSpaceEquiv R)).trans (Diagram.cls_fin 0 _)

/-- **The graphs of degree greater than `n`** span the same ideal in the algebra of trivalent graphs
of the proofs and in the official one. -/
theorem map_degreeGTIdeal (n : ℕ) :
    (degreeGTIdeal R n).map (trivalentSpaceEquiv R) = TrivalentGraphs.degreeIdeal R n := by
  rw [← Space.map_degreeGT]
  exact Ideal.map_of_equiv (Space.trivalentEquiv R).toRingEquiv

/-- **The truncated algebra.**  For every commutative ring `R` and every `n`, the algebra of
trivalent graphs of the proofs modulo the graphs of degree greater than `n` is the official one. -/
def truncatedTrivalentEquiv (n : ℕ) : TruncatedTrivalentAlgebra R n ≃ₐ[R] Space.Truncated R n :=
  (Space.truncatedEquiv R n).symm

/-- The isomorphism of the truncated algebras takes the class of each combination of graphs to the
class of the same combination. -/
theorem truncatedTrivalentEquiv_mk (n : ℕ) (x : TrivalentSpace R) :
    truncatedTrivalentEquiv R n (Ideal.Quotient.mk _ x) =
      Space.Truncated.mk R n (trivalentSpaceEquiv R x) :=
  rfl

end Published2.Links.Jacobi
