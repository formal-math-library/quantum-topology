/-
The boundary groups of a geometrically atoroidal three-manifold detect stable sets.
-/
import Canon.Bridge.Proofs.Manifold3.ColourCover.DeckTorsion
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Existence
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Components
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Detection
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# Detection of stable sets in geometrically atoroidal manifolds

A compact orientable irreducible geometrically atoroidal three-manifold with boundary components
other than tori has a circle pattern over its universal cover.  So generating two-cycles of the
groups of these boundary components detect stable sets in the fundamental group.

## Main results

* `UniversalPairing.exists_isComponentSystem_of_boundary`: the components of the lifted discs.
* `UniversalPairing.detectsStableSets_of_isGeomAtoroidal`
-/

open AlgebraicTopology Canon.ProfiniteBoundary Function Manifold3 Manifold3.ColourPattern Set
  TopManifold Topology

open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal)

noncomputable section

namespace UniversalPairing

variable {V : Type} [TopologicalSpace V]

section Components

variable {I : Type} {C : I → Type} [∀ i, TopologicalSpace (C i)] {f : ∀ i, C(C i, V)}
  (hf : ∀ i, IsEmbedding (f i)) {s : ∀ i, C i}
  (hT : ∀ i, connectedComponentIn (boundary 3 V) (f i (s i)) = range (f i))
  (hC : ∀ i, IsEmpty (C i ≃ₜ Circle × Circle))

include hf hT hC in
/-- The boundary components given by embeddings are no tori. -/
theorem mem_boundary_and_isEmpty (i : I) : f i (s i) ∈ boundary 3 V ∧
    IsEmpty (connectedComponentIn (boundary 3 V) (f i (s i)) ≃ₜ Circle × Circle) :=
  ⟨connectedComponentIn_subset _ _ ((hT i).ge (mem_range_self (s i))), ⟨fun e => (hC i).false
    ((hf i).toHomeomorph.trans ((Homeomorph.setCongr (hT i).symm).trans e))⟩⟩

include hf hT hC in
/-- **The boundary components which are no tori are the components of the lifted discs**, if these
discs lie on all such components and not on tori. -/
theorem exists_isComponentSystem_of_boundary [∀ i, PathConnectedSpace (C i)]
    [∀ i, LocallyPathConnectedSpace (C i)]
    (hd : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (hall : ∀ y ∈ boundary 3 V,
      IsEmpty (connectedComponentIn (boundary 3 V) y ≃ₜ Circle × Circle) → ∃ i, y ∈ range (f i))
    {P : ColourPattern V}
    (hsh : ∀ x ∈ boundary 3 V, IsEmpty (connectedComponentIn (boundary 3 V) x ≃ₜ Circle × Circle) →
      ∃ u, P.colour u = true ∧ (connectedComponentIn (boundary 3 V) x ∩ P.face u).Nonempty)
    (hmiss : ∀ x ∈ boundary 3 V,
      Nonempty (connectedComponentIn (boundary 3 V) x ≃ₜ Circle × Circle) →
        ∀ u, Disjoint (connectedComponentIn (boundary 3 V) x) (P.face u))
    {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    {p : W → V} (hp : IsCoveringMap p) (hps : Surjective p) (e₀ : W)
    (k : ∀ i, Path (p e₀) (f i (s i))) :
    ∃ T : I → Set (P.LiftedFace p),
      IsComponentSystem (P.faceGraph p) (LiftedFace.colour P) T fun i =>
        (peripheral (f i) (k i)).range.comap (AlgebraicTopology.deckEquiv
          (Port.isQuotientCoveringMap_deckTransformations hp hps) e₀).toMonoidHom := by
  refine exists_isComponentSystem P hp hps e₀ f hf s hT hd (fun u => ?_) (fun i => ?_) k
  · obtain ⟨e, -, he⟩ := P.exists_disc u
    have hy : e ⟨0, by simp⟩ ∈ P.face u := he ▸ mem_range_self _
    have hyb := P.face_subset u hy
    obtain ⟨i, hi⟩ := hall _ hyb <| not_nonempty_iff.1 fun h =>
      disjoint_left.1 (hmiss _ hyb h u) (mem_connectedComponentIn hyb) hy
    exact ⟨i, _, hy, hi⟩
  · obtain ⟨h1, h2⟩ := mem_boundary_and_isEmpty hf hT hC i
    obtain ⟨u, hu, h⟩ := hsh _ h1 h2
    rw [hT, inter_comm] at h
    exact ⟨u, hu, h⟩

end Components

variable [CompactSpace V] [ConnectedSpace V]

/-- **Generating cycles at the boundary detect stable sets.**  Let the boundary components of a
geometrically atoroidal manifold which are no tori be given by embeddings, with arcs from the base
point.  Groups with the images of their peripheral homomorphisms, on which all two-cycles are
multiples of `c i`, detect stable sets. -/
theorem detectsStableSets_of_isGeomAtoroidal (hV : Canon.IsOrientableManifold 3 V)
    (hirr : Manifold3.IsIrreducible V) (hg : IsGeomAtoroidal V) {I : Type} [Fintype I]
    {C : I → Type} [∀ i, TopologicalSpace (C i)] [∀ i, PathConnectedSpace (C i)]
    [∀ i, LocallyPathConnectedSpace (C i)] {f : ∀ i, C(C i, V)} (hf : ∀ i, IsEmbedding (f i))
    {s : ∀ i, C i} (hT : ∀ i, connectedComponentIn (boundary 3 V) (f i (s i)) = range (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (hC : ∀ i, IsEmpty (C i ≃ₜ Circle × Circle))
    (hall : ∀ y ∈ boundary 3 V,
      IsEmpty (connectedComponentIn (boundary 3 V) y ≃ₜ Circle × Circle) → ∃ i, y ∈ range (f i))
    {x : V} (k : ∀ i, Path x (f i (s i))) {Λ : I → Type*} [∀ i, Group (Λ i)]
    {a : ∀ i, Λ i →* FundamentalGroup V x} (ha : ∀ i, Injective (a i))
    (hk : ∀ i, (a i).range = (peripheral (f i) (k i)).range)
    {c : ∀ i, Λ i × Λ i →₀ ℝ} (hc : ∀ i (d : Λ i × Λ i →₀ ℝ), (∀ h : Λ i → ℝ,
        Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) d = 0) →
      ∃ t : ℝ, ∀ f : Λ i → Λ i → ℝ, (∀ j k l, f k l + f j (k * l) = f (j * k) l + f j k) →
        Finsupp.linearCombination ℝ (fun g => f g.1 g.2) d =
          t * Finsupp.linearCombination ℝ (fun g => f g.1 g.2) (c i)) :
    DetectsStableSets a c := by
  rcases isEmpty_or_nonempty I with _ | ⟨⟨i₀⟩⟩
  · exact fun _ _ _ => Or.inl isEmptyElim
  have hM := IsTopologicalManifold.ofOther hV.1
  have := hM.t2Space
  obtain ⟨P, hsh, hmiss⟩ := exists_colourPattern V hM
  obtain ⟨W, _, p, hp, hps, _, _, _⟩ := ColourPattern.exists_simplyConnected_cover hM
  obtain ⟨e₀, rfl⟩ := hps x
  obtain ⟨D⟩ := nonempty_circlePattern hV hirr hg hsh hmiss
    ⟨_, mem_boundary_and_isEmpty hf hT hC i₀⟩ hp hps
  obtain ⟨S, hS⟩ :=
    exists_isComponentSystem_of_boundary hf hT hC hd hall hsh hmiss hp hps e₀ k
  simp only [← hk] at hS
  exact D.detectsStableSets (isTriangulation_faceGraph P hM hp) _ ha hS hc

end UniversalPairing
