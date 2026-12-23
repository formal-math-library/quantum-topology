import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.MatchingFromTriangles

/-!
# The matching back along a move

The relation of systems given by one system for triangles can be read in either order, so the
isomorphisms asked for a matching along a move also give one back: each system of the moved
diagram is a twist of the given one, matched with the twist of the given system of the first.  A
birth of generators thus also gives the matching of the death (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Theorem 7.1 and Lemma 8.7).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Differences.signedMatched_back_of_triangles`: the matching
  back from one triple. -/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.HasChernPairing FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Orientation FarFloer.ContactIndependence

open FarFloer.Signs (offTriple offTriple_subset)

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Differences

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M) {P : PlacedSet M} {f : Flavour}

include o in
/-- **The matching back from one system for triangles** of a move of the upper circles to `c` on
the placed surface: the isomorphisms are those of the matching forth, and the joined set and the
Heegaard diagram are asked of the moved pair. -/
theorem signedMatched_back_of_triangles (hk : P.diagram.k = 1)
    (hι : Topology.IsEmbedding P.map) (hrange : range P.map = P.lowerBody ∩ P.upperBody)
    (hD : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
      (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
      (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
      (P.map ∘ P.diagram.w))
    {c : Fin P.diagram.d → Circle → P.diagram.Surface} (hc : IsDiagramFamily P.diagram c)
    (hx : CurveFamily.Crosses P.diagram.lower c)
    (hD' : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
      (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
      (fun i => P.map ∘ c (Fin.cast P.diagram.genus_add_k_sub_one i)) (P.map ∘ P.diagram.w))
    {G' : Set (withCircles (isDiagramFamily_lower P.diagram) hc hx).Generator}
    (hjoin' : ∀ x ∈ G', ∀ y ∈ G', Nonempty (Degeneration.Cls P.diagram.lower c x y))
    (o₀ : TamedOrientations P.diagram)
    (obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ P.diagram.upper))
      (torus (range ∘ c)) J} (torus (range ∘ P.diagram.upper)) (torus (range ∘ c)))
    (q₀ : TamedOrientations (withCircles (isDiagramFamily_lower P.diagram) hc hx))
    (hiso : ∀ (A : AnalyticData P.diagram)
      (A' : AnalyticData (withCircles (isDiagramFamily_lower P.diagram) hc hx)), ∃ Good Good',
      A.HoldsForGenericPath Good ∧ A'.HoldsForGenericPath Good' ∧
      ∀ J J', Good J → Good' J' → ∀ (m : Fin P.diagram.k) (m' : Fin P.diagram.k)
        (õ : TamedOrientations P.diagram)
        (q : TamedOrientations (withCircles (isDiagramFamily_lower P.diagram) hc hx)),
        (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
          Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) →
        Nonempty (levelHomology (tamedCount õ m J P.gens) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount q m' J' G') f.levels)) :
    SignedMatched f ⟨withCircles (isDiagramFamily_lower P.diagram) hc hx, P.lowerBody,
      P.upperBody, P.map, G'⟩ P := by
  let D := P.diagram
  let Q := withCircles (isDiagramFamily_lower D) hc hx
  have : T2Space D.Surface := hι.t2Space
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have := compactSpace_symmetricProduct D
  have hpre : PreconnectedSpace D.Surface := by
    refine ⟨hι.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hrange]
    exact hD.isHeegaardSplitting.isConnected_inter.isPreconnected
  refine signedMatched_of_relation o (P := ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩) (Q := P)
    hk hι hrange hD' hjoin'
    (fun q õ => ∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
      Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) q₀ o₀ (fun δ => ?_) fun A A' => ?_
  · obtain ⟨G, hG, hG1, hGab, hGac, hGbc⟩ := exists_tripleSign_of_eq (c := c) o hk
      D.genus_add_k_sub_one hι hrange hD (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) (fun i => (Q.isClosed_circles i).2)
      (FloerAnalysis.finite_curves_inter D.isCurveFamily_lower Q.isCurveFamily_upper hx) δ
    obtain ⟨o', q', ho, hq, hO⟩ := exists_twisted_triangleSystem D.isCurveFamily_lower
      D.isCurveFamily_upper Q.isCurveFamily_upper D.crosses hx G hG hG1 hGbc o₀ obc q₀
    exact ⟨q', o', hasTamedDifference_of_sign (P := ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩)
      (offTriple_subset (a := range ∘ D.lower) (b := range ∘ D.upper) (c := range ∘ c)).2.2
        G hGac hq, hasTamedDifference_of_sign (offTriple_subset).1 G hGab ho, hO⟩
  · obtain ⟨Good, Good', hG, hG', e⟩ := hiso A' A
    exact ⟨Good', Good, hG', hG, fun J J' hJ hJ' m m' q õ h =>
      ⟨(e J' J hJ' hJ m' m õ q h).some.symm⟩⟩

end FurtherProofs.DInvariant.FloerTheory.Differences

end
