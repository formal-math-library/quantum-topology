import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.TamedTorsor
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.TripleSign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.TwistedSystems

/-!
# Matched systems along a move

Let two placed diagrams share a relation of systems for tamed paths that holds of one pair and
with it of pairs twisted by every homomorphism of maps to the circle, and that gives isomorphic
homology.  Each system of the first is, up to an equivalence, one twist of the first of the pair,
so is matched with the twist of the second, keeping differences.  A system for triangles of a move
of the upper circles is such a relation: twisted by the sign of the triple it stays one for the
same system of the middle pair (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Theorem 7.1 and Lemma 8.7).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Differences.signedMatched_of_relation`: matched systems from
  a relation.
* `FurtherProofs.DInvariant.FloerTheory.Differences.signedMatched_of_triangles`: matched systems
  from one triple. -/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.HasChernPairing FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Orientation FarFloer.ContactIndependence

open FarFloer.Signs (offTriple offTriple_subset)

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Differences

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M) {P Q : PlacedSet M} {f : Flavour}
  (hk : P.diagram.k = 1) (hι : Topology.IsEmbedding P.map)
  (hrange : range P.map = P.lowerBody ∩ P.upperBody)
  (hD : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
    (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
    (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
    (P.map ∘ P.diagram.w))
  (hjoin : ∀ x ∈ P.gens, ∀ y ∈ P.gens,
    Nonempty (Degeneration.Cls P.diagram.lower P.diagram.upper x y))

include o hk hι hrange hD hjoin

/-- **Matched systems from a relation** that follows twists and gives isomorphic homology. -/
theorem signedMatched_of_relation
    (Rel : TamedOrientations P.diagram → TamedOrientations Q.diagram → Prop)
    (o₀ : TamedOrientations P.diagram) (q₀ : TamedOrientations Q.diagram)
    (htwist : ∀ δ : C(M, Circle) →* ℤˣ, ∃ o' q', HasTamedDifference P o₀ o' δ ∧
      HasTamedDifference Q q₀ q' δ ∧ Rel o' q')
    (hiso : ∀ (A : AnalyticData P.diagram) (A' : AnalyticData Q.diagram), ∃ Good Good',
      A.HoldsForGenericPath Good ∧ A'.HoldsForGenericPath Good' ∧
      ∀ J J', Good J → Good' J' → ∀ (m : Fin P.diagram.k) (m' : Fin Q.diagram.k) õ q,
        Rel õ q → Nonempty (levelHomology (tamedCount õ m J P.gens) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount q m' J' Q.gens) f.levels)) :
    SignedMatched f P Q := by
  classical
  choose tw qw htw hqw hrel using htwist
  let a : TamedOrientations P.diagram → C(M, Circle) →* ℤˣ := fun õ =>
    if h : P.gens.Nonempty then
      (existsUnique_hasTamedDifference o hk hι hrange hD hjoin h o₀ õ).choose else 1
  have ha : ∀ õ, HasTamedDifference P o₀ õ (a õ) := fun õ x hx => by
    have h : P.gens.Nonempty := ⟨x, hx⟩
    simp only [a, dif_pos h]
    exact (existsUnique_hasTamedDifference o hk hι hrange hD hjoin h o₀ õ).choose_spec.1 x hx
  refine ⟨fun õ => qw (a õ), fun hP _ õ õ' δ hd => ?_, fun A A' => ?_⟩
  · have e : a õ' = δ * a õ :=
      (existsUnique_hasTamedDifference o hk hι hrange hD hjoin hP o₀ õ').unique (ha õ')
        (hasTamedDifference_trans (ha õ) hd)
    exact hasTamedDifference_cancel (hqw (a õ)) (e ▸ hqw (a õ'))
  obtain ⟨Good, Good', hG, hG', hJ⟩ := hiso A A'
  refine ⟨Good, Good', hG, hG', fun J J' hgJ hgJ' m m' õ => ?_⟩
  have hone : HasTamedDifference P õ (tw (a õ)) 1 :=
    hasTamedDifference_cancel (ha õ) (by rw [one_mul]; exact htw (a õ))
  obtain ⟨e⟩ := nonempty_levelHomology_equiv_of_difference_one o hk hι hrange hD hjoin hone m J
    f.levels
  exact ⟨e.trans (hJ J J' hgJ hgJ' m m' _ _ (hrel (a õ))).some⟩

omit hjoin in
/-- **Matched systems from one system for triangles** of a move of the upper circles to `c` on
the placed surface: the isomorphism is asked for every pair of systems that carries, with the same
middle system, a system for triangles wherever the given pair does. -/
theorem signedMatched_of_triangles
    (hjoin : ∀ x ∈ P.gens, ∀ y ∈ P.gens,
      Nonempty (Degeneration.Cls P.diagram.lower P.diagram.upper x y))
    {c : Fin P.diagram.d → Circle → P.diagram.Surface} (hc : IsDiagramFamily P.diagram c)
    (hx : CurveFamily.Crosses P.diagram.lower c)
    {G' : Set (withCircles (isDiagramFamily_lower P.diagram) hc hx).Generator}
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
    SignedMatched f P ⟨withCircles (isDiagramFamily_lower P.diagram) hc hx, P.lowerBody,
      P.upperBody, P.map, G'⟩ := by
  let D := P.diagram
  let Q := withCircles (isDiagramFamily_lower D) hc hx
  have : T2Space D.Surface := hι.t2Space
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have := compactSpace_symmetricProduct D
  have hpre : PreconnectedSpace D.Surface := by
    refine ⟨hι.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hrange]
    exact hD.isHeegaardSplitting.isConnected_inter.isPreconnected
  refine signedMatched_of_relation o hk hι hrange hD hjoin
    (Q := ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩)
    (fun õ q => ∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
      Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) o₀ q₀ (fun δ => ?_) hiso
  obtain ⟨G, hG, hG1, hGab, hGac, hGbc⟩ := exists_tripleSign_of_eq (c := c) o hk
    D.genus_add_k_sub_one hι hrange hD (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) (fun i => (Q.isClosed_circles i).2)
    (FloerAnalysis.finite_curves_inter D.isCurveFamily_lower Q.isCurveFamily_upper hx) δ
  obtain ⟨o', q', ho, hq, hO⟩ := exists_twisted_triangleSystem D.isCurveFamily_lower
    D.isCurveFamily_upper Q.isCurveFamily_upper D.crosses hx G hG hG1 hGbc o₀ obc q₀
  exact ⟨o', q', hasTamedDifference_of_sign (offTriple_subset).1 G hGab ho,
    hasTamedDifference_of_sign (P := ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩)
      (offTriple_subset (a := range ∘ D.lower) (b := range ∘ D.upper) (c := range ∘ c)).2.2
      G hGac hq, hO⟩

end FurtherProofs.DInvariant.FloerTheory.Differences

end
