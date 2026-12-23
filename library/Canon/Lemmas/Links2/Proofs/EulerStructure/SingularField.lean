/-
The singular vector field of a triangulation: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.EulerStructure.CarrierDeriv
import Canon.Lemmas.Links2.Proofs.Triangulation.Simplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldContinuous
import Canon.Published2.EulerStructure.StiefelField

/-!
# The singular vector field of a triangulation

A `C¹` triangulation carries the field `y i * (∑ j, y j ^ 2 - y i)` of the standard simplices to the
triangulated manifold.  The proofs use the resulting field `Canon.SmoothTriangulation.stiefelField`;
officially it is `Published2.EulerStructure.stiefelField`, and
`TriangulationB.IsCanonicalFieldOn` says of a field that it is this image on a set.

## Main results

* `Published2.Links.SingularField.simplexField_eq`: the fields of the standard simplices are equal.
* `Published2.Links.SingularField.stiefelField_eq`: the fields on the manifold are equal.
* `Published2.Links.SingularField.isCanonicalFieldOn_iff`: the official condition says that a field
  is the singular field of the proofs on the set.
-/

noncomputable section

open Set Topology TriangulationB
open AbstractSimplicialComplex (closedFace)
open scoped Manifold

namespace Published2.Links.SingularField

/-- **The field of the standard simplices.**  For every finite set of vertices the vector field of
the proofs and the official one are given by the same formula at every point. -/
theorem simplexField_eq {V : Type*} [Fintype V] :
    (Canon.simplexField : (V → ℝ) → V → ℝ) = EulerStructure.simplexField :=
  rfl

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T : Canon.SmoothTriangulation n M)

/-- The singular field of the proofs at a point of a closed simplex, from any derivative of any
extension of the triangulation of this simplex. -/
private theorem stiefelField_homeo_eq {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    {g : (Fin T.numVertices → ℝ) → M}
    (hg : ∀ y : Canon.geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.homeo y)
    (y : Canon.geometricRealization T.complex) (hy : (y : Fin T.numVertices → ℝ) ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin T.numVertices → ℝ) (y : Fin T.numVertices → ℝ) →L[ℝ]
      TangentSpace (𝓡 n) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) g (closedFace s) y L) :
    (T.stiefelField (T.homeo y) : EuclideanSpace ℝ (Fin n)) =
      L (barycentreField (y : Fin T.numVertices → ℝ)) := by
  have hgT : ∀ z ∈ closedFace s, g z = T.extend z := fun z hz =>
    (hg ⟨z, mem_biUnion hs hz⟩ hz).trans (T.extend_apply ⟨z, mem_biUnion hs hz⟩).symm
  have h1 := ((((T.contMDiffOn s hs y hy).mdifferentiableWithinAt
    one_ne_zero).hasMFDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin hgT) (hgT y hy)).2
  have h2 := hL.2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2
  exact (T.stiefelField_homeo hs y hy).trans (Canon.hasFDerivWithinAt_closedSimplex_unique hy h1 h2
    (Canon.sum_simplexField_eq_zero hy) fun v hv => by simp [Canon.simplexField, hy.2 v hv])

/-- **The singular field of a triangulation.**  For every `C¹` triangulation the singular vector
field of the proofs is the official Stiefel vector field. -/
theorem stiefelField_eq :
    T.stiefelField =
      EulerStructure.stiefelField (𝓡 n) (Triangulation.equiv T.toTriangulation) := by
  funext p
  obtain ⟨y, rfl⟩ := T.homeo.surjective p
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  have h1 := ((T.contMDiffOn s hs y hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have h2 (i : Fin T.numVertices) (hi : (y : Fin T.numVertices → ℝ) i = 0) :
      barycentreField (y : Fin T.numVertices → ℝ) i = 0 := by simp [barycentreField, hi]
  refine (stiefelField_homeo_eq T hs (fun z _ => T.extend_apply z) y hy h1).trans
    (Eq.trans (EulerStructure.mfderivWithin_carrier (Triangulation.equiv T.toTriangulation) hs
      (fun z _ => T.extend_apply z) y hy h1 h2 (Canon.sum_simplexField_eq_zero hy)).symm ?_)
  have h : (Triangulation.equiv T.toTriangulation).toHomeomorph.symm (T.homeo y) = y :=
    T.homeo.symm_apply_apply y
  unfold EulerStructure.stiefelField
  rw [h]
  rfl

/-- **The singular field on a set.**  For every `C¹` triangulation, every vector field `u`
and every set `A` of points of the manifold, `u` is the singular field on `A` in the official sense
exactly when it agrees on `A` with the singular field of the proofs. -/
theorem isCanonicalFieldOn_iff {u : ∀ x : M, TangentSpace (𝓡 n) x} {A : Set M} :
    (Triangulation.equiv T.toTriangulation).IsCanonicalFieldOn (𝓡 n) u A ↔
      ∀ p ∈ A, u p = T.stiefelField p := by
  refine ⟨fun h p hp => ?_, fun h s hs g hg y hy hyA L hL =>
    (h _ hyA).trans (stiefelField_homeo_eq T hs hg y hy hL)⟩
  obtain ⟨y, rfl⟩ := T.homeo.surjective p
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  have h1 := ((T.contMDiffOn s hs y hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  exact (h s hs T.extend (fun z _ => T.extend_apply z) y hy hp _ h1).trans
    (stiefelField_homeo_eq T hs (fun z _ => T.extend_apply z) y hy h1).symm

end Published2.Links.SingularField
