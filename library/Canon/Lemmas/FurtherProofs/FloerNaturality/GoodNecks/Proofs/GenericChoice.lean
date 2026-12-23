/-
A generic path of a diagram in countably many dense sets.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty

/-!
# Generic paths with generic properties

The generic paths of a diagram with analytic data meet every countable intersection of dense `G_δ`
sets of paths.

## Main results

* `FurtherProofs.FloerNaturality.exists_mem_genericPaths_forall_mem`: the theorem.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (data holdsForGenericPath_and_data exists_of_holdsForGenericPath)
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- **Generic paths with generic properties**: a generic path in countably many dense sets. -/
theorem exists_mem_genericPaths_forall_mem (hd : 0 < D.genus + 1 - 1) {ι : Type*} [Countable ι]
    {G : ι → Set (data D hd).PathsOf} (hG : ∀ i, IsGδ (G i)) (hG' : ∀ i, Dense (G i)) :
    ∃ J : (data D hd).PathsOf, J.1 ∈ GenericPaths D ∧ ∀ i, J ∈ G i := by
  let e := Homeomorph.setCongr (data D hd).nearlySymmetricPaths_eq
  have hQ : ∀ i, (data D hd).HoldsForGenericPath fun J => ∃ h, ⟨J, h⟩ ∈ G i := fun i =>
    ⟨e ⁻¹' G i, (hG i).preimage e.continuous, (hG' i).preimage e.isOpenMap, fun J hJ => ⟨_, hJ⟩⟩
  obtain ⟨U, hU⟩ := FloerTheory.GenericPaths.exists_isNeighbourhoodFor D
  obtain ⟨W, hW, rfl⟩ := hU.1
  have hP : D.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ W :=
    ⟨W, hW, hU.2.1.2, univ, IsGδ.univ, dense_univ, fun J _ => ⟨J.2.1, fun s hs => (J.2.2 s hs).2⟩⟩
  obtain ⟨J, ⟨⟨hJ, hJW⟩, hJT⟩, hJG⟩ := exists_of_holdsForGenericPath
    (holdsForGenericPath_and_data hd (holdsForGenericPath_and_data hd hP
      (FloerTheory.GenericPaths.holdsForGenericPath_isTransverse (data D hd)))
        ((data D hd).holdsForGenericPath_forall hQ))
  have hmem := (HoldsForGenericPath.nearlySymmetricPaths_eq_setOf D.exists_isNearlySymmetric).ge hJ
  exact ⟨⟨J, hJ⟩, ⟨hJ, ⟨_, hU, fun r hr => ⟨hmem.2 r hr, hJW r hr⟩⟩, hJT⟩, fun i => (hJG i).2⟩

end FurtherProofs.FloerNaturality
