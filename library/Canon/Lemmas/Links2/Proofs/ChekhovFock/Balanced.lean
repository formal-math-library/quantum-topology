import Canon.Bridge.Proofs.Export.Skein.EdgeFormGluing
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Surface
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.BalancedSimple
import Canon.Published2.QuantumTorus.Commutation
import Canon.Published3.QuantumTrace.WeilPeterssonForm

/-!
# Balanced exponents and their pairing: the proofs' version and the official one

For the gluing data of an ideal triangulation the proofs define the group of balanced exponents and
the scalar by which two balanced monomials fail to commute. The official versions belong to the ideal
triangulation `TriangleGluing.toSurface G` of the surface that is glued from the data `G`: the
balanced exponents are `Surface.balancedExponents` of its sides, and the scalar is the commutation
factor of the quantum torus of its Weil–Petersson form.
-/

namespace Published2.Links.ChekhovFock

variable {E F : Type*} (G : Canon.TriangleGluing E F)

/-- The balanced exponents of gluing data in the sense of the proofs are the official ones of its
labelling of sides by edges. -/
theorem balancedSubgroup_eq : G.balancedSubgroup = Surface.balancedExponents G.side :=
  rfl

include G in
/-- A gluing with finitely many edges has finitely many faces, so the official form and algebras,
which need finitely many faces, are defined for it. -/
theorem finite_faces [Finite E] : Finite F := by
  have h : (Set.univ : Set (F × Fin 3)) = ⋃ e, {p | G.side p.1 p.2 = e} := by
    ext p
    simp
  have hf : (Set.univ : Set (F × Fin 3)).Finite := h ▸ Set.finite_iUnion fun e =>
    Set.finite_of_ncard_ne_zero (by have := G.ncard_incidences e; omega)
  have := Set.finite_univ_iff.1 hf
  exact Finite.of_injective (fun f : F => (f, (0 : Fin 3))) fun _ _ h => congrArg Prod.fst h

variable [Fintype E] [Fintype F] {k : Type*} [Field k] (ω : kˣ)

/-- On balanced exponents the official Weil–Petersson form of the glued surface is the pairing by the
skew adjacency matrix of the proofs. -/
theorem weilPeterssonForm_eq (a b : G.balancedSubgroup) :
    Published3.weilPeterssonForm (TriangleGluing.toSurface G) a b =
      dotProduct a.1 (G.skewAdjacency.mulVec b.1) :=
  Export.edgeForm_eq_dotProduct_skewAdjacency G (Equiv.refl E) (Equiv.refl F) (fun _ _ => rfl) a b

/-- The scalar by which two balanced monomials fail to commute in the sense of the proofs is the
official commutation factor of the quantum torus of the Weil–Petersson form. -/
theorem balancedPairing_eq (a b : G.balancedSubgroup) :
    G.balancedPairing ω a b =
      (Published2.QuantumTorus.commutationFactor ω
        (Published3.weilPeterssonForm (TriangleGluing.toSurface G)) a b : k) := by
  change _ = ((ω ^ (Published3.weilPeterssonForm (TriangleGluing.toSurface G) a b -
    Published3.weilPeterssonForm (TriangleGluing.toSurface G) b a) : kˣ) : k)
  rw [weilPeterssonForm_eq, weilPeterssonForm_eq]
  rfl

end Published2.Links.ChekhovFock
