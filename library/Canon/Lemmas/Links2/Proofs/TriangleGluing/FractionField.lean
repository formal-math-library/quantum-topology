import Canon.Lemmas.Links2.Proofs.ChekhovFock.Algebra
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Farey
import Canon.Lemmas.QuantumTeichmuller.InnerEdges
import Canon.Other.Proofs.Skein.ChekhovFock.Flip
import Canon.Other.Proofs.Skein.ChekhovFock.Inner

/-!
# Skew fields of fractions of Chekhov–Fock algebras

For a triangle gluing the proofs use the skew field of fractions of the Chekhov–Fock algebra on all
edges, with a generator for each edge, and that of Lê's algebra on the interior edges. Officially
these are attached to an ideal triangulation on a Farey set. Every such triangulation lies over a
gluing, and every connected gluing lies under one; then the skew fields are isomorphic and the
generators of the edges correspond. Lê's algebra with parameter `q` is the official algebra on the
inner edges with parameter `q ^ 2`.

## Main results

* `Published2.Links.TriangleGluing.fractionEquiv_gen`: the skew field on all edges of a gluing is
  that of the official Chekhov–Fock algebra of its labelling of sides, generators included.
* `Published2.Links.TriangleGluing.fareyFractionEquiv_fractionGen`,
  `Published2.Links.TriangleGluing.fareyFractionEquiv_innerFractionGen`: the skew field on all edges
  and its generators for a triangulation on a Farey set.
* `Published2.Links.TriangleGluing.markedFractionEquiv_markedFractionGen`,
  `Published2.Links.TriangleGluing.innerFractionEquiv_innerFractionGen`: the skew field on the inner
  edges and its generators.
-/

noncomputable section

open FareySet.IdealTriangulation Canon

namespace Published2.Links.TriangleGluing

variable {R : Type*} [CommRing R] [IsDomain R]

section Gluing

variable {E F : Type*} [Fintype E] [Fintype F] (G : TriangleGluing E F) (q : Rˣ)

/-- The official skew field of fractions of the Chekhov–Fock algebra of the labelling of the sides
of a triangle gluing is that of the proofs. -/
def fractionEquiv : Skein.QuantumTorus.FractionField R q (Surface.edgeForm G.side) ≃ₐ[R]
    G.ChekhovFockField q :=
  OreLocalization.congrAlgEquiv (ChekhovFock.algebraEquiv G q)

/-- The official generator of an edge in the skew field of fractions is that of the proofs. -/
theorem fractionEquiv_gen [DecidableEq E] (a : E) :
    fractionEquiv G q (Skein.QuantumTorus.toFractionField q (Surface.edgeForm G.side)
      (Skein.ChekhovFock.gen q G.side a : Skein.ChekhovFock R q G.side)) = G.fractionGen q a :=
  (OreLocalization.congrAlgEquiv_numeratorHom _ _).trans <| congrArg _ <| by
    refine Eq.trans ?_ (ChekhovFock.algebraEquiv_monomial G q (Pi.single a 1))
    rw [Skein.ChekhovFock.monomial_eq_e]
    rfl

end Gluing

section Farey

variable {C Γ ι F : Type*} [Group Γ] [CircularOrder C] [MulAction Γ C] {S E : Type*}
  [TopologicalSpace S] [TopologicalSpace E] [MulAction Γ E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} [Fintype ι] {T : FareySet.IdealTriangulation Γ p cusp ι}
  {G : TriangleGluing ι F} (h : LiesOver Γ T.label G.side) (q : Rˣ)

include h in
/-- The official edge form of an ideal triangulation on a Farey set is the pairing by the skew
adjacency matrix of the triangle gluing under it. -/
theorem edgeForm_eq (a b : ι → ℤ) : T.edgeForm a b = dotProduct a (G.skewAdjacency.mulVec b) := by
  simp only [edgeForm, AddMonoidHom.mk'_apply, dotProduct, Matrix.mulVec, skewAdjacency_eq h,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The official Chekhov–Fock algebra of an ideal triangulation on a Farey set is that of the
triangle gluing under it. -/
def fareyEquiv : T.ChekhovFock R q ≃ₐ[R] G.ChekhovFockAlgebra q :=
  QuantumTorus.equivOfBasis (BasedQuantumTorus.basis q G.skewAdjacency)
    (fun a b => by
      simp only [edgeForm_eq h, BasedQuantumTorus.basis_apply,
        BasedQuantumTorus.monomial_mul_monomial])
    (by simp)

/-- The official skew field of fractions of the Chekhov–Fock algebra of an ideal triangulation on a
Farey set is that of the triangle gluing under it. -/
def fareyFractionEquiv : T.FractionAlgebra R q ≃ₐ[R] G.ChekhovFockField q :=
  OreLocalization.congrAlgEquiv (fareyEquiv h q)

/-- The official generator of an edge in the skew field of fractions is that of the triangle gluing
under the triangulation. -/
theorem fareyFractionEquiv_fractionGen [DecidableEq ι] (i : ι) :
    fareyFractionEquiv h q (T.fractionGen q i) = G.fractionGen q i :=
  (OreLocalization.congrAlgEquiv_numeratorHom _ _).trans <| congrArg _ <|
    (QuantumTorus.equivOfBasis_e _ _ _ _).trans (BasedQuantumTorus.basis_apply _ _ _)

/-- The official generator of an inner edge, taken from the skew field on the inner edges to that on
all edges, is the generator of the edge of the triangle gluing under the triangulation. -/
theorem fareyFractionEquiv_innerFractionGen [DecidableEq ι] (i : ι) (hi : T.IsInnerEdge i) :
    fareyFractionEquiv h q (innerHom q T (T.innerFractionGen q i hi)) = G.fractionGen q i := by
  rw [innerHom_innerFractionGen]
  exact fareyFractionEquiv_fractionGen h q i

/-- The inner edges of an ideal triangulation on a Farey set are the interior edges of the triangle
gluing under it. -/
def innerEdgeEquiv : {i // T.IsInnerEdge i} ≃ G.interiorEdges :=
  Equiv.subtypeEquivRight fun i => by
    simp [TriangleGluing.interiorEdges, isInteriorEdge_iff h]

include h in
/-- The official edge form on the inner edges is the negative of the pairing by the face matrix on
the interior edges of the triangle gluing under the triangulation. -/
theorem edgeFormInner_eq (a b : {i // T.IsInnerEdge i} → ℤ) :
    T.edgeFormInner a b = -(dotProduct (a ∘ (innerEdgeEquiv h).symm)
      (G.innerFaceMatrix.mulVec (b ∘ (innerEdgeEquiv h).symm))) := by
  classical
  have hM : T.edgeFormInner =
      QuantumTorus.matrixForm (Matrix.of fun i j : {i // T.IsInnerEdge i} => T.adjacency i j) := by
    ext i j
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.single_apply,
      edgeFormInner_apply, QuantumTorus.matrixForm_apply]
    rw [T.innerExtend_single i.1 i.2, T.innerExtend_single j.1 j.2]
    simp [edgeForm, Pi.single_apply]
  have hL : (Matrix.of fun i j : {i // T.IsInnerEdge i} => T.adjacency i j) =
      -(G.innerFaceMatrix.submatrix (innerEdgeEquiv h) (innerEdgeEquiv h)) := by
    ext i j
    exact (skewAdjacency_eq h i j).symm.trans (neg_neg _).symm
  rw [hM, QuantumTorus.matrixForm_apply, hL, Matrix.neg_mulVec, dotProduct_neg,
    Matrix.submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]

/-- The monomials of the algebra on the interior edges, indexed by weights on the inner edges. -/
def innerBasis : Module.Basis ({i // T.IsInnerEdge i} → ℤ) R
    (BasedQuantumTorus (q ^ 2)⁻¹ G.innerFaceMatrix) :=
  (BasedQuantumTorus.basis (q ^ 2)⁻¹ G.innerFaceMatrix).reindex
    ((innerEdgeEquiv h).arrowCongr (Equiv.refl ℤ)).symm

omit [IsDomain R] in
/-- The monomial of a weight on the inner edges. -/
theorem innerBasis_apply (a : {i // T.IsInnerEdge i} → ℤ) :
    innerBasis h q a = BasedQuantumTorus.monomial (q ^ 2)⁻¹ G.innerFaceMatrix
      (a ∘ (innerEdgeEquiv h).symm) := by
  rw [innerBasis, Module.Basis.reindex_apply, BasedQuantumTorus.basis_apply]
  rfl

/-- The official Chekhov–Fock algebra on the inner edges of an ideal triangulation on a Farey set is
Lê's algebra of the proofs on the interior edges of the triangle gluing under it. -/
def innerEquiv : T.InnerChekhovFock R (q ^ 2) ≃ₐ[R]
    BasedQuantumTorus (q ^ 2)⁻¹ G.innerFaceMatrix :=
  QuantumTorus.equivOfBasis (innerBasis h q)
    (fun a b => by
      rw [innerBasis_apply, innerBasis_apply, innerBasis_apply,
        BasedQuantumTorus.monomial_mul_monomial, edgeFormInner_eq h, zpow_neg, ← inv_zpow]
      rfl)
    ((innerBasis_apply h q 0).trans (BasedQuantumTorus.monomial_zero _ _))

/-- The official skew field of fractions on the inner edges of an ideal triangulation on a Farey
set, at the square of the parameter, is that of the proofs on the interior edges of the triangle
gluing under it. -/
def innerFractionEquiv : T.InnerFractionAlgebra R (q ^ 2) ≃ₐ[R] G.InnerChekhovFockField q :=
  OreLocalization.congrAlgEquiv (innerEquiv h q)

/-- The official generator of an inner edge in the skew field on the inner edges is the generator of
the same edge in the skew field of the proofs on the interior edges. -/
theorem innerFractionEquiv_innerFractionGen [DecidableEq ι] (i : ι) (hi : T.IsInnerEdge i) :
    innerFractionEquiv h q (T.innerFractionGen (q ^ 2) i hi) =
      G.innerFractionGen q (innerEdgeEquiv h ⟨i, hi⟩) :=
  (OreLocalization.congrAlgEquiv_numeratorHom _ _).trans <| congrArg _ <|
    (QuantumTorus.equivOfBasis_e _ _ _ _).trans <| (innerBasis_apply h q _).trans <| by
      rw [BasedQuantumTorus.gen]
      congr 1
      ext j
      simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- The official skew field of fractions of Lê's algebra of an ideal triangulation on a Farey set is
that of the proofs for the triangle gluing under it. -/
def markedFractionEquiv : T.MarkedFractionAlgebra R q ≃ₐ[R] G.InnerChekhovFockField q :=
  OreLocalization.congrAlgEquiv (innerEquiv h q)

/-- The official generator `Y a` of an inner edge in the skew field of fractions of Lê's algebra is
that of the proofs. -/
theorem markedFractionEquiv_markedFractionGen [DecidableEq ι] (i : ι) (hi : T.IsInnerEdge i) :
    markedFractionEquiv h q (T.markedFractionGen q i hi) =
      G.innerFractionGen q (innerEdgeEquiv h ⟨i, hi⟩) :=
  innerFractionEquiv_innerFractionGen h q i hi

end Farey

end Published2.Links.TriangleGluing
