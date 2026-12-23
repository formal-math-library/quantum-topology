/-
Gluings of triangles and their Chekhov–Fock algebras in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.Skein.EdgeFormGluing
import Canon.Skein.QuantumTrace.ChekhovFock

/-!
# Gluings of triangles and Chekhov–Fock algebras

The proofs on quantum traces describe an ideal triangulation by its gluing data
`Canon.TriangleGluing`: the edge on each of the three sides of every face, listed anticlockwise,
every edge being one or two sides.  For finitely many edges and faces this is the official
`CombinatorialTriangulation`.  Their Chekhov–Fock algebra and its balanced subalgebra are the
official `Skein.ChekhovFock` and `Skein.ChekhovFock.balanced` of the same sides, monomials
corresponding to monomials.

## Main definitions

* `Published2.Links.TriangleGluing.equivCombinatorialTriangulation`: the gluing data agree.
* `Published2.Links.TriangleGluing.chekhovFockEquiv`: the Chekhov–Fock algebras agree.

## Main statements

* `Published2.Links.TriangleGluing.chekhovFockEquiv_monomial`: monomials go to monomials.
* `Published2.Links.TriangleGluing.map_balancedAlgebra`: the balanced subalgebras agree.
-/

noncomputable section

namespace Published2.Links.TriangleGluing

/-- **The gluing data agree**: a gluing of finitely many triangles along finitely many edges is the
same thing as an official combinatorial triangulation, with the same edges, faces and sides.  The
gluings of the proofs allow infinitely many triangles as well. -/
def equivCombinatorialTriangulation :
    (Σ (E F : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Fintype F),
      Canon.TriangleGluing E F) ≃ CombinatorialTriangulation where
  toFun G :=
    { Edge := G.1
      Face := G.2.1
      fintypeEdge := G.2.2.1
      decidableEqEdge := G.2.2.2.1
      fintypeFace := G.2.2.2.2.1
      side := G.2.2.2.2.2.side
      card_side := fun e => List.mem_pair.2 (G.2.2.2.2.2.ncard_incidences e) }
  invFun Δ := ⟨Δ.Edge, Δ.Face, Δ.fintypeEdge, Δ.decidableEqEdge, Δ.fintypeFace, Δ.side,
    fun e => List.mem_pair.1 (Δ.card_side e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {E F : Type*} [Fintype E] [Fintype F] {R : Type*} [CommRing R]
  (G : Canon.TriangleGluing E F) (q : Rˣ)

/-- The official edge form of the sides is the pairing by the skew adjacency matrix of the gluing:
both count the corners of the faces with the same signs. -/
theorem edgeForm_side (a b : E → ℤ) :
    Surface.edgeForm G.side a b = dotProduct a (G.skewAdjacency.mulVec b) :=
  Export.edgeForm_eq_dotProduct_skewAdjacency G (.refl E) (.refl F) (fun _ _ => rfl) a b

/-- **The Chekhov–Fock algebras agree**: the Chekhov–Fock algebra of a gluing of finitely many
triangles is the official one of its sides with the same parameter, by an isomorphism that takes
monomials to monomials. -/
def chekhovFockEquiv : G.ChekhovFockAlgebra q ≃ₐ[R] Skein.ChekhovFock R q G.side :=
  AlgEquiv.ofAlgHom
    (Canon.BasedQuantumTorus.lift (u := q) (L := G.skewAdjacency)
      (Skein.QuantumTorus.e q (Surface.edgeForm G.side)) Skein.QuantumTorus.e_zero fun a b => by
        rw [Skein.QuantumTorus.e_mul_e, edgeForm_side])
    (Skein.QuantumTorus.lift (Canon.BasedQuantumTorus.monomial q G.skewAdjacency)
      (fun a b => by rw [Canon.BasedQuantumTorus.monomial_mul_monomial, edgeForm_side])
      (Canon.BasedQuantumTorus.monomial_zero _ _))
    (Skein.QuantumTorus.algHom_ext fun a =>
      (congrArg _ (Skein.QuantumTorus.lift_e _ _ _ a)).trans
        (Canon.BasedQuantumTorus.lift_monomial _ _ _ a))
    (Canon.BasedQuantumTorus.algHom_ext fun a =>
      (congrArg _ (Canon.BasedQuantumTorus.lift_monomial _ _ _ a)).trans
        (Skein.QuantumTorus.lift_e _ _ _ a))

/-- The isomorphism of the Chekhov–Fock algebras takes the Weyl ordered monomial with a given
exponent to the official one with the same exponent. -/
@[simp] theorem chekhovFockEquiv_monomial (k : E → ℤ) :
    chekhovFockEquiv G q (Canon.BasedQuantumTorus.monomial q _ k) =
      Skein.ChekhovFock.monomial q G.side k := by
  rw [Skein.ChekhovFock.monomial_eq_e]
  exact Canon.BasedQuantumTorus.lift_monomial _ _ _ k

/-- The isomorphism of the Chekhov–Fock algebras takes the generator of an edge to the official
one. -/
theorem chekhovFockEquiv_gen [DecidableEq E] (i : E) :
    chekhovFockEquiv G q (Canon.BasedQuantumTorus.gen q _ i) = Skein.ChekhovFock.gen q G.side i :=
  Canon.BasedQuantumTorus.lift_monomial _ _ _ _

/-- **The balanced Chekhov–Fock algebras agree**: the isomorphism of the Chekhov–Fock algebras takes
the balanced subalgebra of a gluing onto the official one of its sides. -/
theorem map_balancedAlgebra :
    (G.balancedAlgebra q).map (chekhovFockEquiv G q).toAlgHom =
      Skein.ChekhovFock.balanced q G.side := by
  refine Subalgebra.toSubmodule_injective ?_
  rw [Subalgebra.map_toSubmodule]
  refine (Submodule.map_span (chekhovFockEquiv G q).toAlgHom.toLinearMap _).trans
    (congrArg (Submodule.span R) ?_)
  rw [Set.image_image]
  exact Set.image_congr fun k _ => Canon.BasedQuantumTorus.lift_monomial _ _ _ k

end Published2.Links.TriangleGluing

end
