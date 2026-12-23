/-
The plaquette curves of the cellulation dual to a triangulation of a three-manifold.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCellulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualSpace

/-!
# The dual cellulation of a triangulated three-manifold

## Main results

* `LatticeConjectures.exists_cellulation_of_triangulation`: the two-cells of the cellulation dual to
  a triangulation of a closed oriented three-manifold are plaquette curves, and the space that they
  cellulate is the manifold.
-/

open TriangulationB
open scoped Manifold

namespace LatticeConjectures

/-- **The dual cellulation of a triangulation.** Every triangulation of a closed oriented
three-manifold `Y` has plaquette curves whose cellulated space is `Y`: the resolved one-skeleton has
two vertices in every tetrahedron, there is one two-cell for every edge of the triangulation, and
one three-cell for every vertex. -/
theorem exists_cellulation_of_triangulation {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (o : Manifold.Orientation (𝓡 3) Y) (τ : TriangulationB Y) (hτ : τ.IsOfClass (𝓡 3) 1) :
    ∃ (D V E F P : Type) (_ : Finite D) (_ : DecidableEq D) (Γ : CombinatorialMapB D V E F)
      (L : PlaquetteCurves Γ P), L.IsCellulation ∧ Nonempty (Y ≃ₜ L.cellulatedSpace) ∧
        Nonempty (V ≃ τ.Simplex 3 × Bool) ∧ Nonempty (P ≃ τ.Simplex 1) ∧
        Nonempty (Quot L.AreAdjacent ≃ Fin τ.numVertices) := by
  classical
  obtain ⟨oτ, -⟩ := hτ.exists_orientation_isFundamental o (d := 2) finrank_euclideanSpace_fin
  obtain ⟨G, hG⟩ := exists_isGluingOf.{0} τ hτ o oτ
  let φ : Tet.{0} τ ≃ τ.Simplex 3 := Equiv.ulift.trans τ.ordTetrahedronEquiv
  have : Finite (Tet.{0} τ) := Finite.of_equiv _ φ.symm
  refine ⟨_, _, _, _, _, inferInstance, inferInstance, _, ofSystem G.dualSystem,
    hG.isCellulation_dualSystem hτ o, hG.nonempty_homeomorph_cellulatedSpace hτ,
    ⟨φ.prodCongr (Equiv.refl _)⟩,
    ⟨(Equiv.ofBijective _ (IsGluingOf.plaquetteEdge_bijective hτ hG)).trans τ.ordEdgeEquiv⟩, ?_⟩
  have : Finite (Quot (ofSystem G.dualSystem).AreAdjacent) :=
    Finite.of_surjective _ Quot.mk_surjective
  refine ⟨Finite.equivFinOfCardEq (natCard_pieces_eq_numVertices hG fun v χ hχ s₁ s₂ h₁ h₂ => ?_)⟩
  exact eq_of_eq_across_triangles hτ
    (⟨{v}, τ.complex.singleton_mem v, Finset.card_singleton v⟩ : τ.Simplex 0) χ
    (fun s s' i i' h hm => hχ s s' i i' h (Finset.singleton_subset_iff.1 hm)) s₁ s₂
    (Finset.singleton_subset_iff.2 h₁) (Finset.singleton_subset_iff.2 h₂)

end LatticeConjectures
