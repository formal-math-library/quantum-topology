import Canon.Lemmas.Links.Proofs.QuantumTeichmuller.TriangleGluing
import Canon.Lemmas.QuantumTeichmuller.InnerEdges
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionHom
import Canon.Other.Proofs.Skein.ChekhovFock.Inner

/-!
# The Chekhov–Fock variables of the inner edges in two versions

A triangulated surface has one Chekhov–Fock variable for every inner edge. It is an element of the
skew field of fractions of a quantum torus, and the library defines it twice.

* `Canon.TriangleGluing.innerFractionGen` belongs to the table of the sides of the triangles. The
  relations of Lê at the parameter `q` hold: `Y a * Y b = q ^ (4 * σ a b) • (Y b * Y a)`.
* `FareySet.IdealTriangulation.innerFractionGen` belongs to an ideal triangulation on a Farey set,
  with the relations `X a * X b = q ^ (2 * σ a b) • (X b * X a)`.

So the first at `q` is the second at `q ^ 2`, which is also
`FareySet.IdealTriangulation.markedFractionGen` at `q`. A table and a triangulation are compared by
`Published.Links.TriangleGluing.IsTableOf`: every triangulation has a table, and every table of a
connected surface belongs to a triangulation.

## Main results

* `Published.Links.InnerChekhovFock.existsUnique_algEquiv`: exactly one isomorphism of the two skew
  fields carries the variable of every inner edge to the variable of this edge.
* `Published.Links.InnerChekhovFock.existsUnique_algEquiv_marked`: the same for the variables in the
  normalisation of Lê.
-/

namespace Published.Links.InnerChekhovFock

open FareySet FareySet.IdealTriangulation TriangleGluing Canon.BasedQuantumTorus

variable {S E G C ι F : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} [Fintype ι] {A : Canon.TriangleGluing ι F}
  {T : IdealTriangulation G p cusp ι} {R : Type*} [CommRing R] (q : Rˣ)

/-- The interior edges of the table are the inner edges of the triangulation. -/
def edgeEquiv (h : IsTableOf A T) : A.interiorEdges ≃ {i // T.IsInnerEdge i} :=
  Equiv.subtypeEquivRight h.mem_interiorEdges_iff

/-- The edge form on the inner edges is the negative of the pairing by the face matrix. -/
theorem edgeFormInner_comp (h : IsTableOf A T) (a b : A.interiorEdges → ℤ) :
    T.edgeFormInner (a ∘ (edgeEquiv h).symm) (b ∘ (edgeEquiv h).symm) =
      -(a ⬝ᵥ A.innerFaceMatrix.mulVec b) := by
  have hin : ∀ (c : A.interiorEdges → ℤ) (i : A.interiorEdges),
      T.innerExtend (c ∘ (edgeEquiv h).symm) i = c i := fun c i =>
    T.innerExtend_apply _ i ((h.mem_interiorEdges_iff i).1 i.2)
  have hout : ∀ (c : A.interiorEdges → ℤ) (i : ι), i ∉ A.interiorEdges →
      T.innerExtend (c ∘ (edgeEquiv h).symm) i = 0 := fun c i hi =>
    T.innerExtend_apply_of_not _ (mt (h.mem_interiorEdges_iff i).2 hi)
  rw [edgeFormInner_apply]
  change ∑ i, ∑ j, T.adjacency i j * (T.innerExtend _ i * T.innerExtend _ j) = _
  rw [← Finset.sum_subset (Finset.subset_univ A.interiorEdges) fun i _ hi =>
    Finset.sum_eq_zero fun j _ => by rw [hout a i hi, zero_mul, mul_zero],
    ← Finset.sum_coe_sort, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ A.interiorEdges) fun j _ hj => by
    rw [hout b j hj, mul_zero, mul_zero], ← Finset.sum_coe_sort, Matrix.mulVec, dotProduct,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hin, hin, Canon.TriangleGluing.innerFaceMatrix, Matrix.submatrix_apply, Matrix.neg_apply,
    h.skewAdjacency_eq]
  ring

/-- The quantum torus of the face matrix on the interior edges at `(q ^ 2)⁻¹` is the Chekhov–Fock
algebra on the inner edges at `q ^ 2`. -/
noncomputable def torusEquiv (h : IsTableOf A T) :
    Canon.BasedQuantumTorus (q ^ 2)⁻¹ A.innerFaceMatrix ≃ₐ[R] T.InnerChekhovFock R (q ^ 2) :=
  AlgEquiv.ofAlgHom
    (lift (fun a => Skein.QuantumTorus.e _ _ (a ∘ (edgeEquiv h).symm)) Skein.QuantumTorus.e_zero
      fun a b => by
        rw [Skein.QuantumTorus.e_mul_e, edgeFormInner_comp, zpow_neg, inv_zpow]
        rfl)
    (Skein.QuantumTorus.lift (fun a => monomial _ _ (a ∘ edgeEquiv h)) (fun a b => by
        rw [monomial_mul_monomial, inv_zpow, ← zpow_neg, ← edgeFormInner_comp h]
        simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
        rfl) (monomial_zero _ _))
    (Skein.QuantumTorus.algHom_ext fun a => by
      rw [AlgHom.comp_apply, Skein.QuantumTorus.lift_e, lift_monomial, Function.comp_assoc,
        Equiv.self_comp_symm, Function.comp_id, AlgHom.id_apply])
    (algHom_ext fun a => by
      rw [AlgHom.comp_apply, lift_monomial, Skein.QuantumTorus.lift_e, Function.comp_assoc,
        Equiv.symm_comp_self, Function.comp_id, AlgHom.id_apply])

variable [DecidableEq ι]

/-- The isomorphism of the quantum tori carries generators to generators. -/
theorem torusEquiv_gen (h : IsTableOf A T) (i : A.interiorEdges) :
    torusEquiv q h (gen _ _ i) =
      InnerChekhovFock.gen (q ^ 2) T i ((h.mem_interiorEdges_iff i).1 i.2) := by
  refine (lift_monomial _ _ _ _).trans (congrArg _ (funext fun j => ?_))
  simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]
  rfl

variable [IsDomain R]

/-- **The Chekhov–Fock variables of the inner edges agree.** Let `A` be the table of sides of the
ideal triangulation `T`. There is exactly one isomorphism of algebras between the two skew fields of
fractions that carries the variable `Canon.TriangleGluing.innerFractionGen` of every inner edge, at
the parameter `q`, to its variable `FareySet.IdealTriangulation.innerFractionGen` at `q ^ 2`. -/
theorem existsUnique_algEquiv (h : IsTableOf A T) :
    ∃! θ : A.InnerChekhovFockField q ≃ₐ[R] T.InnerFractionAlgebra R (q ^ 2),
      ∀ i : A.interiorEdges, θ (A.innerFractionGen q i) =
        T.innerFractionGen (q ^ 2) i ((h.mem_interiorEdges_iff i).1 i.2) := by
  refine ⟨OreLocalization.congrAlgEquiv (torusEquiv q h), fun i => ?_, fun φ hφ => ?_⟩
  · exact (OreLocalization.congrAlgEquiv_numeratorHom _ _).trans
      (congrArg _ (torusEquiv_gen q h i))
  · have key : (φ : A.InnerChekhovFockField q →ₐ[R] T.InnerFractionAlgebra R (q ^ 2)) =
        (OreLocalization.congrAlgEquiv (torusEquiv q h)).toAlgHom :=
      fractionAlgHom_ext_gen fun i => (hφ i).trans
        ((OreLocalization.congrAlgEquiv_numeratorHom _ _).trans
          (congrArg _ (torusEquiv_gen q h i))).symm
    exact AlgEquiv.ext fun x => DFunLike.congr_fun key x

/-- In the normalisation of Lê the parameters are equal: exactly one isomorphism carries the
variables `Canon.TriangleGluing.innerFractionGen` at `q` to the variables
`FareySet.IdealTriangulation.markedFractionGen` at `q`. -/
theorem existsUnique_algEquiv_marked (h : IsTableOf A T) :
    ∃! θ : A.InnerChekhovFockField q ≃ₐ[R] T.MarkedFractionAlgebra R q,
      ∀ i : A.interiorEdges, θ (A.innerFractionGen q i) =
        T.markedFractionGen q i ((h.mem_interiorEdges_iff i).1 i.2) :=
  existsUnique_algEquiv q h

end Published.Links.InnerChekhovFock
