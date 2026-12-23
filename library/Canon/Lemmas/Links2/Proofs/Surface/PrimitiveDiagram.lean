/-
Simple diagrams with parameters and the official smooth multicurves and primitive diagrams.
-/
import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Lemmas.Links2.Proofs.Surface.SmoothAnnulus

/-!
# Simple diagrams

`Canon.SimpleDiagram I F` is a finite family of pairwise disjoint smooth simple closed curves with
parameters, none of which bounds a disc.  The official notions are predicates on the subset formed
by the points of the diagram, its support.

## Main results

* `Published2.Links.Surface.isSmoothMulticurve_iff`: the supports of the simple diagrams in the
  interior of a surface are the official smooth multicurves.
* `Published2.Links.Surface.isPrimitive_iff`: primitive diagrams, with smooth annuli.
* `Published2.Links.Surface.isPrimitive_iff_isPrimitiveDiagram`: primitive diagrams, with
  topological annuli.
-/

open scoped Manifold ContDiff
open Set Function

namespace Published2.Links.Surface

section Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F]

/-- A simple diagram is primitive exactly when its set of points is a primitive diagram in the
official topological sense. -/
theorem isPrimitive_iff_isPrimitiveDiagram (D : Canon.SimpleDiagram I F) :
    D.IsPrimitive ↔ Surface.IsPrimitiveDiagram D.support := by
  have hc : ∀ i, Surface.IsSimpleClosedCurve (D.component i).range ∧
      ¬ Surface.BoundsDisk (D.component i).range := fun i =>
    ⟨isSimpleClosedCurve_range _, D.not_boundsDisc i⟩
  constructor
  · refine fun h => (Surface.isPrimitiveDiagram_iff_exists_family _).2
      ⟨_, _, hc, D.disjoint, rfl, fun i j hij => ?_⟩
    by_cases e : i = j
    · exact Surface.not_coboundAnnulus_self _ (e ▸ hij)
    · exact h e hij
  · have hsub : ∀ i, (D.component i).range ⊆ D.support :=
      subset_iUnion fun i => (D.component i).range
    exact fun h i j _ => h.2 _ _ (hsub i) (hsub j) (hc i).1 (hc j).1

end Topological

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A smooth simple closed curve of a surface, orientable or not, bounds a smooth disc exactly
when it bounds a topological disc. -/
theorem boundsSmoothDisk_iff {S : Set F} (hS : Surface.IsSmoothSimpleClosedCurve S) :
    Surface.BoundsSmoothDisk S ↔ Surface.BoundsDisk S :=
  (Checks.boundsSmoothDisk_iff_isContractibleCurve hS).trans
    Checks.boundsDisk_iff_isContractibleCurve.symm

/-- A subset of a surface is a smooth multicurve, in the official sense, exactly when it is the
set of points of a simple diagram of `Canon.SimpleDiagram` that runs in the interior. -/
theorem isSmoothMulticurve_iff {C : Set F} :
    Surface.IsSmoothMulticurve C ↔
      ∃ D : Canon.SimpleDiagram (𝓡∂ 2) F, D.support = C ∧ C ⊆ (𝓡∂ 2).interior F := by
  constructor
  · rintro ⟨n, c, hc, hd, rfl⟩
    choose γ hγ hint using fun i => isSmoothSimpleClosedCurve_iff.1 (hc i).1
    refine ⟨⟨n, γ, fun i j hij => ?_, fun i => ?_⟩, iUnion_congr hγ, iUnion_subset hint⟩
    · simpa only [hγ] using hd hij
    · rw [boundsDisc_iff, hγ, ← boundsSmoothDisk_iff (hc i).1]
      exact (hc i).2
  · rintro ⟨D, rfl, hint⟩
    have hs : ∀ i, Surface.IsSmoothSimpleClosedCurve (D.component i).range := fun i =>
      isSmoothSimpleClosedCurve_iff.2
        ⟨_, rfl, (subset_iUnion (fun i => (D.component i).range) i).trans hint⟩
    exact ⟨_, _, fun i => ⟨hs i, (boundsSmoothDisk_iff (hs i)).not.2 (D.not_boundsDisc i)⟩,
      D.disjoint, rfl⟩

/-- A simple diagram that runs in the interior of a surface, orientable or not, is primitive
exactly when its set of points is a smooth primitive diagram in the official sense. -/
theorem isPrimitive_iff (D : Canon.SimpleDiagram (𝓡∂ 2) F)
    (hD : D.support ⊆ (𝓡∂ 2).interior F) :
    D.IsPrimitive ↔ Surface.IsSmoothPrimitiveDiagram D.support := by
  have hC := isSmoothMulticurve_iff.2 ⟨D, rfl, hD⟩
  refine ⟨fun h => ((isPrimitive_iff_isPrimitiveDiagram D).1 h).isSmoothPrimitiveDiagram hC,
    fun h i j _ hij => ?_⟩
  have hsub : ∀ i, (D.component i).range ⊆ D.support :=
    subset_iUnion fun i => (D.component i).range
  have hs : ∀ i, Surface.IsSmoothSimpleClosedCurve (D.component i).range := fun i =>
    isSmoothSimpleClosedCurve_iff.2 ⟨_, rfl, (hsub i).trans hD⟩
  exact h.2 _ _ (hsub i) (hsub j) (hs i) (hs j)
    ((coboundSmoothAnnulus_iff (hs i) (hs j)
      ((boundsSmoothDisk_iff (hs i)).not.2 (D.not_boundsDisc i))).2 hij)

end Published2.Links.Surface
