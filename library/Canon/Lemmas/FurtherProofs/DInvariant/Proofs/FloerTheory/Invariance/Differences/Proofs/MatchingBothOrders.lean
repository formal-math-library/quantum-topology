import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.MatchingBack
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.ModTwo.Proofs.Relation

/-!
# A move by triangles in both orders

The systems for triangles of a move of the upper circles form a relation of the systems of the two
diagrams that follows twists.  So where related systems have isomorphic homology over the integers
and modulo two at one pair of regular paths, the two sets are matched in both orders and have the
same homology modulo two: the homology of a system does not depend on the regular path (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 4.1
and Sections 7 and 8).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Differences.signedMatched_both_of_triangles`: both orders
  and modulo two. -/

open Set Function Manifold3 HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer
  HeegaardFloer.HasChernPairing FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Orientation
  FarFloer.ContactIndependence

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Differences

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M) {P : PlacedSet M} {f : Flavour}
  (hk : P.diagram.k = 1) (hι : Topology.IsEmbedding P.map)
  (hrange : range P.map = P.lowerBody ∩ P.upperBody)
  (hD : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
    (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
    (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
    (P.map ∘ P.diagram.w))
  {c : Fin P.diagram.d → Circle → P.diagram.Surface} (hc : IsDiagramFamily P.diagram c)
  (hx : CurveFamily.Crosses P.diagram.lower c)
  {G' : Set (withCircles (isDiagramFamily_lower P.diagram) hc hx).Generator}
  (o₀ : TamedOrientations P.diagram)
  (obc : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin P.diagram.d → ℂ)
    (SymmetricProductSpace P.diagram.Surface
      P.diagram.d) | IsTamedPath (torus (range ∘ P.diagram.upper))
    (torus (range ∘ c)) J} (torus (range ∘ P.diagram.upper)) (torus (range ∘ c)))
  (q₀ : TamedOrientations (withCircles (isDiagramFamily_lower P.diagram) hc hx))

include o hk hι hrange hD

/-- **A move by triangles in both orders.**  It is enough that each related pair of systems has
isomorphic homology, over the integers and reduced modulo two, at one pair of regular paths. -/
theorem signedMatched_both_of_triangles
    (hjoin : ∀ x ∈ P.gens, ∀ y ∈ P.gens,
      Nonempty (Degeneration.Cls P.diagram.lower P.diagram.upper x y))
    (hD' : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
      (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
      (fun i => P.map ∘ c (Fin.cast P.diagram.genus_add_k_sub_one i))
      (P.map ∘ P.diagram.w))
    (hjoin' : ∀ x ∈ G', ∀ y ∈ G', Nonempty (Degeneration.Cls P.diagram.lower c x y))
    (hS : FlavourLevels.IsClassClosed P.diagram P.gens)
    (hS' : FlavourLevels.IsClassClosed (withCircles (isDiagramFamily_lower P.diagram) hc hx) G')
    (ha : AdmitsFlavour P.diagram P.gens f)
    (ha' : AdmitsFlavour (withCircles (isDiagramFamily_lower P.diagram) hc hx) G' f)
    (hone : ∀ (õ : TamedOrientations P.diagram)
      (q : TamedOrientations (withCircles (isDiagramFamily_lower P.diagram) hc hx)),
      (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
        Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) →
      ∃ (A : AnalyticData P.diagram)
        (A' : AnalyticData (withCircles (isDiagramFamily_lower P.diagram) hc hx))
        (J : FlavourLevels.PlusPath P.diagram)
        (J' : FlavourLevels.PlusPath (withCircles (isDiagramFamily_lower P.diagram) hc hx))
        (m : Fin P.diagram.k) (m' : Fin P.diagram.k),
        FlavourLevels.IsPlusRegular A J ∧ FlavourLevels.IsPlusRegular A' J' ∧
        Nonempty (levelHomology (tamedCount õ m J P.gens) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount q m' J' G') f.levels) ∧
        Nonempty (levelHomology
            (fun a b n => Int.castRingHom (ZMod 2) (tamedCount õ m J P.gens a b n))
              f.levels ≃ₗ[(ZMod 2)[X]]
          levelHomology (fun a b n => Int.castRingHom (ZMod 2) (tamedCount q m' J' G' a b n))
            f.levels)) :
    SignedMatched f P ⟨withCircles (isDiagramFamily_lower P.diagram) hc hx, P.lowerBody,
      P.upperBody, P.map, G'⟩ ∧
    SignedMatched f ⟨withCircles (isDiagramFamily_lower P.diagram) hc hx, P.lowerBody,
      P.upperBody, P.map, G'⟩ P ∧
    FlavourLevels.AreLevelEquivalentOn f P.diagram P.gens
      (withCircles (isDiagramFamily_lower P.diagram) hc hx)
      G' := by
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  have : Subsingleton (Fin P.diagram.k) := by rw [hk]; infer_instance
  let Rel : TamedOrientations P.diagram →
      TamedOrientations (withCircles (isDiagramFamily_lower P.diagram) hc hx) → Prop :=
    fun õ q => ∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
      Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)
  -- the homology of related systems, at all regular paths
  have hall : ∀ (A : AnalyticData P.diagram)
      (A' : AnalyticData (withCircles (isDiagramFamily_lower P.diagram) hc hx)) J J',
      FlavourLevels.IsPlusRegular A J → FlavourLevels.IsPlusRegular A' J' →
      ∀ (m m' : Fin P.diagram.k) õ q, Rel õ q →
        Nonempty (levelHomology (tamedCount õ m J P.gens) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount q m' J' G') f.levels) := by
    intro A A' J J' hJ hJ' m m' õ q hq
    obtain ⟨A₁, A₁', J₁, J₁', m₁, m₁', h₁, h₁', ⟨e⟩, -⟩ := hone õ q hq
    rw [Subsingleton.elim m₁ m] at e
    rw [Subsingleton.elim m₁' m'] at e
    obtain ⟨eJ⟩ := nonempty_tamedHomology_equiv A (by norm_num) ENNReal.ofNat_ne_top hk m hJ.1
      hJ.2 h₁.2 A₁ h₁.1 õ hS ha
    obtain ⟨eJ'⟩ := nonempty_tamedHomology_equiv
      (D := withCircles (isDiagramFamily_lower P.diagram) hc hx) A' (by norm_num)
      ENNReal.ofNat_ne_top hk m' hJ'.1 hJ'.2 h₁'.2 A₁' h₁'.1 q hS' ha'
    exact ⟨(eJ.trans e).trans eJ'.symm⟩
  have hiso : ∀ (A : AnalyticData P.diagram)
      (A' : AnalyticData (withCircles (isDiagramFamily_lower P.diagram) hc hx)), ∃ Good Good',
      A.HoldsForGenericPath Good ∧ A'.HoldsForGenericPath Good' ∧
      ∀ J J', Good J → Good' J' → ∀ (m m' : Fin P.diagram.k) õ q, Rel õ q →
        Nonempty (levelHomology (tamedCount õ m J P.gens) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount q m' J' G') f.levels) := fun A A' => ⟨_, _,
    FlavourLevels.holdsForGenericPath_isPlusRegular A,
    FlavourLevels.holdsForGenericPath_isPlusRegular A', hall A A'⟩
  refine ⟨signedMatched_of_triangles o hk hι hrange hD hjoin hc hx o₀ obc q₀ hiso,
    signedMatched_back_of_triangles o hk hι hrange hD hc hx hD' hjoin' o₀ obc q₀ hiso, ?_⟩
  obtain ⟨A, A', J, J', m, m', hJ, hJ', -, he⟩ := hone o₀ q₀ fun _ _ _ _ _ h => h
  exact ModTwo.areLevelEquivalentOn_of_castTamedCount
    (D' := withCircles (isDiagramFamily_lower P.diagram) hc hx) hk hk hS hS' ha ha' hJ hJ'
    o₀ q₀ m m' he

end FurtherProofs.DInvariant.FloerTheory.Differences

end
