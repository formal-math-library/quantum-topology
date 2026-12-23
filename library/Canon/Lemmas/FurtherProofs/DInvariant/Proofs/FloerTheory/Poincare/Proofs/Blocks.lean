import Canon.Lemmas.FloerTheory.Poincare.LowImage
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.BoundedMember

/-!
# The blocks of the total complex

On a diagram of a rational homology sphere the generators of each structure form a block of the
counts at generic paths, and its bottom is the correction term.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.holdsForGenericPath_isBlockBottom`: the bottoms of
  all blocks at once. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

open _root_.FloerTheory.Poincare

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The blocks of a labelling of the generators by their structures. -/
theorem preimage_eq_spinGenerators (D : AnalyticDiagram o)
    {σ : D.Generator → Manifold.VectorFieldClass (𝓡 3) Y} (hσ : ∀ x, x ∈ D.spinGenerators (σ x))
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : σ ⁻¹' {t} = D.spinGenerators t :=
  Set.ext fun x => ⟨fun h => (show σ x = t from h) ▸ hσ x, fun h =>
    (SpinClass.existsUnique_mem_spinGenerators D x).unique (hσ x) h⟩

/-- A lifted bottom of a structure is the bottom of its block. -/
theorem isBlockBottom_of_hasBottom (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : DegreeFamily} (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {σ : D.Generator → Manifold.VectorFieldClass (𝓡 3) Y} (hσ : ∀ x, x ∈ D.spinGenerators (σ x))
    {J : D.StructurePath} {t : Manifold.VectorFieldClass (𝓡 3) Y} {d : ℚ}
    (h : CorrectionTerm.HasTowerBottom deg D t J d) :
        IsBlockBottom (totalCount D J) σ (deg D) t d := by
  obtain ⟨M, a, hM, hb⟩ := h
  unfold IsBlockBottom
  rw [preimage_eq_spinGenerators D hσ t]
  exact ⟨fun x => M x.1, a, fun x => hM.2 x.1 x.2,
    isGradedBy_levelCount J hM.1 (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _), hb⟩

/-- **The bottoms of all blocks** at generic paths are the correction terms. -/
theorem holdsForGenericPath_isBlockBottom (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {σ : D.Generator → Manifold.VectorFieldClass (𝓡 3) Y} (hσ : ∀ x, x ∈ D.spinGenerators (σ x))
    {d : Manifold.VectorFieldClass (𝓡 3) Y → ℚ}
    (hd : ∀ t, IsCorrectionTermModTwo o t (d t)) :
    D.HoldsForGenericPath fun J => ∀ t, IsBlockBottom (totalCount D J) σ (deg D) t (d t) := by
  classical
  have := finite_vectorFieldClass hY D hg
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) Y)
  refine holdsForGenericPath_imp D (holdsForGenericPath_finset D
    (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D hg (isAdmissible hY D))
    (fun t => CorrectionTerm.holdsForGenericPath_bottom hY hdeg D hg (hd t)) Finset.univ)
    fun J hJ t => ?_
  exact isBlockBottom_of_hasBottom hY D hg hσ (hJ.2 t (Finset.mem_univ t))

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
