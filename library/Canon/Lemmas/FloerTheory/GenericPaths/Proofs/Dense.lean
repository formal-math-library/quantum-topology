/-
Generic paths are dense.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Transversality

/-!
# Generic paths are dense

Theorem 3.4 of Ozsváth and Szabó for the generic paths of a diagram with analytic data: in every
neighbourhood of the complex structure that the theorem on boundary degenerations allows, each path
of nearly symmetric structures is a limit, in the `C^∞` topology, of generic ones.

## Main result

* `FloerTheory.GenericPaths.dense_genericPaths`
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

namespace FloerTheory.GenericPaths

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **Generic paths are dense.**  In every neighbourhood `U` as in the theorem on boundary
degenerations the generic paths are dense among the paths of nearly symmetric structures. -/
theorem dense_genericPaths
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hU : FloerAnalysis.GenericPaths.IsNeighbourhoodFor D U) :
    Dense {J : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U |
      J.1 ∈ FloerAnalysis.GenericPaths D} := by
  have hmem : ∀ J : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U,
      FloerAnalysis.GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) J.1 → J.1 ∈ FloerAnalysis.GenericPaths D :=
    fun J hJ => ⟨J.2.1, ⟨U, hU, J.2.2⟩, hJ⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have : Subsingleton D.SymProduct := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
      exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)
    exact dense_univ.mono fun J _ => hmem J fun _ _ φ =>
      PointModel.isTransverseClass (d := D.genus + 1 - 1) _ _ _ hd _ φ
  obtain ⟨G, -, hGd, hGT⟩ := holdsForGenericPath_isTransverse (AnalyticBridge.data D hd)
  obtain ⟨W, hW, hUW⟩ := hU.1
  have hsub : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U ⊆
      nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
        {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
          D.metric F} :=
    fun J hJ => ⟨hJ.1, fun s hs => (hUW.le (hJ.2 s hs)).1⟩
  have he : IsOpenMap (inclusion hsub) := by
    refine (Topology.IsOpenEmbedding.mk (Topology.IsEmbedding.inclusion hsub) ?_).isOpenMap
    rw [range_inclusion]
    convert AnalyticBridge.isOpen_setOf_forall_mem (fun J (hJ : J ∈ nearlySymmetricPaths
      SymmetricProductSpace.mk D.nearDiagonal D.metric {F | IsNearlySymmetric (range ∘ D.lower)
        (range ∘ D.upper) D.marked D.nearDiagonal D.metric F}) => hJ.1.1) hW using 1
    ext J
    exact ⟨fun h s hs => (hUW.le (h.2 s hs)).2,
      fun h => ⟨J.2.1, fun s hs => hUW.ge ⟨J.2.2 s hs, h s hs⟩⟩⟩
  exact (hGd.preimage he).mono fun J hJ => hmem J (hGT _ hJ)

end FloerTheory.GenericPaths
