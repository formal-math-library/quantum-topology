import Canon.Bridge.Proofs.Export.Skein.EdgeFormGluing
import Canon.Lemmas.Links2.Proofs.QuantumTorus.Based
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra

/-!
# Chekhov–Fock algebras: the proofs' version and the official one

For the gluing data of an ideal triangulation the proofs define the Chekhov–Fock algebra as the
quantum torus of the skew adjacency matrix. The official version is the quantum torus of the edge
form of the labelling of sides by edges. The two are isomorphic, monomials going to monomials, and
the isomorphism carries the embeddings that square the generators into each other.
-/

noncomputable section

namespace Published2.Links.ChekhovFock

variable {E F : Type*} [Fintype E] [Fintype F] {R : Type*} [CommRing R]
  (G : Canon.TriangleGluing E F)

/-- The official Chekhov–Fock algebra of the labelling of the sides by edges is isomorphic to the
one that the proofs attach to the gluing data. -/
def algebraEquiv (q : Rˣ) : Skein.ChekhovFock R q G.side ≃ₐ[R] G.ChekhovFockAlgebra q :=
  QuantumTorus.equivOfBasis (Canon.BasedQuantumTorus.basis q G.skewAdjacency)
    (fun a b => by
      have h : Surface.edgeForm G.side a b = dotProduct a (G.skewAdjacency.mulVec b) :=
        Export.edgeForm_eq_dotProduct_skewAdjacency G (Equiv.refl E) (Equiv.refl F)
          (fun _ _ => rfl) a b
      simp only [h, Canon.BasedQuantumTorus.basis_apply,
        Canon.BasedQuantumTorus.monomial_mul_monomial])
    (by simp)

/-- The official monomials are those of the proofs. -/
@[simp] theorem algebraEquiv_monomial (q : Rˣ) (k : E → ℤ) :
    algebraEquiv G q (Skein.ChekhovFock.monomial q G.side k) =
      Canon.BasedQuantumTorus.monomial q G.skewAdjacency k := by
  rw [Skein.ChekhovFock.monomial_eq_e]
  exact (QuantumTorus.equivOfBasis_e _ _ _ k).trans (Canon.BasedQuantumTorus.basis_apply q _ k)

/-- The official embedding that sends every generator to the square of the generator of the same
edge is the inclusion of the proofs. -/
theorem algebraEquiv_squareHom (ω : Rˣ) (x : Skein.ChekhovFock R (ω ^ 4) G.side) :
    algebraEquiv G ω (Skein.ChekhovFock.squareHom ω G.side x) =
      G.squareInclusion ω (algebraEquiv G (ω ^ 4) x) := by
  have h : (algebraEquiv G ω).toAlgHom.comp (Skein.ChekhovFock.squareHom ω G.side) =
      (G.squareInclusion ω).comp (algebraEquiv G (ω ^ 4)).toAlgHom :=
    Skein.QuantumTorus.algHom_ext fun k => by
      change algebraEquiv G ω (Skein.ChekhovFock.squareHom ω G.side _) =
        G.squareInclusion ω (algebraEquiv G (ω ^ 4) _)
      rw [← Skein.ChekhovFock.monomial_eq_e, Skein.ChekhovFock.squareHom_monomial,
        algebraEquiv_monomial, algebraEquiv_monomial, Canon.TriangleGluing.squareInclusion,
        Canon.BasedQuantumTorus.map_monomial, nsmulAddMonoidHom_apply]
  exact DFunLike.congr_fun h x

end Published2.Links.ChekhovFock
