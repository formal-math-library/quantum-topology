/-
Cappings that link only linked generators.
-/
import Canon.Lemmas.FloerTheory.SuturedFamily.CappedGroup
import Canon.Lemmas.FloerTheory.SuturedFamily.RetractingCapOff
import Canon.Lemmas.FloerTheory.SuturedJoined.PairedComponents

/-!
# Cappings that keep the linked generators

When every lower circle shares its component with another one, every capping links only linked
generators: corners that bound a domain bound a disc.  A connected surface has cappings that
retract onto it, and these link only linked generators too: a disc on the closed surface retracts
to one on the diagram.

## Main results

* `FarFloer.Sutured.isLinkedCapping_of_retraction`: cappings that retract.
* `FarFloer.Sutured.exists_isLinkedCapping`: both kinds of diagrams have such cappings.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer Sutured FloerAnalysis

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A capping that retracts onto the surface keeps the linked generators.** -/
theorem isLinkedCapping_of_retraction {D : BalancedDiagram γ} [Nonempty D.Surface]
    {K : Set D.Surface} (C : D.Capping K) (r : C(C.Closed, D.Surface))
    (hr : ∀ p ∈ C.map.source, r (C.map p) = p) : IsLinkedCapping C := by
  rintro x y ⟨φ⟩
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep φ
  let f : C(SymmetricProductSpace C.Closed D.size, D.SymProduct) :=
    ⟨SymmetricProductSpace.map r, SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2
      (Continuous.congr (f := fun p : Fin D.size → C.Closed => SymmetricProductSpace.mk (r ∘ p))
        (SymmetricProductSpace.mk.continuous.comp (by fun_prop))
        fun p => (SymmetricProductSpace.map_mk r p).symm)⟩
  have hpoint : ∀ z : D.SymProduct, z ∈ torus (range ∘ D.lower) →
      f (Stab.mapPoints D.size C.map z) = z := fun z hz => by
    show SymmetricProductSpace.map r (SymmetricProductSpace.map C.map z) = z
    rw [SymmetricProductSpace.map_map]
    exact (SymmetricProductSpace.map_congr fun p hp => hr p (C.torus_facts.1.2.2.1 hz p hp)).trans
      (SymmetricProductSpace.map_id' z)
  have htorus : ∀ {c : Fin D.size → Circle → D.Surface}, (∀ k, range (c k) ⊆ C.map.source) →
      ∀ w ∈ torus (range ∘ fun k => C.map ∘ c k), f w ∈ torus (range ∘ c) := by
    rintro c hc _ ⟨q, hq, rfl⟩
    refine ⟨r ∘ q, fun k => ?_, (SymmetricProductSpace.map_mk r q).symm⟩
    obtain ⟨s, hs⟩ := hq k
    exact ⟨s, (hr _ (hc k (mem_range_self s))).symm.trans (congrArg r hs)⟩
  exact ⟨Quot.mk _ ⟨f.comp u, fun z hz => (congrArg f (hu.1 z hz)).trans (hpoint x.1 x.2.1),
    fun z hz => (congrArg f (hu.2.1 z hz)).trans (hpoint y.1 y.2.1),
    fun z hz hre => htorus C.lower_mem_source _ (hu.2.2.1 z hz hre),
    fun z hz hre => htorus C.upper_mem_source _ (hu.2.2.2 z hz hre)⟩⟩

/-- **Diagrams with connected surface, or with two circles in each component that has one, have
cappings that keep the linked generators**, around every compact set. -/
theorem exists_isLinkedCapping (D : BalancedDiagram γ) [Nonempty D.Surface]
    (hlink : ConnectedSpace D.Surface ∨
      ∀ k, ∃ l, l ≠ k ∧ D.lower l 1 ∈ connectedComponent (D.lower k 1))
    {K : Set D.Surface} (hK : IsCompact K) : ∃ C : D.Capping K, IsLinkedCapping C := by
  rcases hlink with hconn | hpair
  · have := D.t2Space_surface
    have := D.secondCountableTopology_surface
    have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
    have : NoncompactSpace D.Surface := ⟨fun h => D.not_isCompact_connectedComponent
      (Classical.arbitrary _) (h.of_isClosed_subset isClosed_connectedComponent (subset_univ _))⟩
    obtain ⟨Y, _, _, _, _, _, ι, r, hι, hr⟩ := exists_capOff_retraction
      (hK.union ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
        (D.isCompact_iUnion_range D.isCurveFamily_upper)))
    obtain ⟨w, hw⟩ := hι.isConnected_compl.nonempty
    exact ⟨⟨Y, ι, hι, w, hw⟩, isLinkedCapping_of_retraction _ r hr⟩
  · obtain ⟨C⟩ := D.exists_capping hK
    exact ⟨C, isLinkedCapping_of_paired hpair C⟩

end FarFloer.Sutured

end
