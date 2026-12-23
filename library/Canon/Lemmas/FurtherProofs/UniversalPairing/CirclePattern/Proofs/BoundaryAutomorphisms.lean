/-
Automorphisms of the group of an atoroidal manifold that keep its boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.Atoroidal
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Uniqueness

/-!
# Automorphisms over the boundary of an atoroidal manifold

Let `V` be a compact orientable irreducible geometrically atoroidal 3-manifold, whose boundary is
not only tori.  An automorphism of its fundamental group which is inner on the groups of all
boundary components other than tori, and the identity on one of them, is the identity.  Annuli
between these components do not matter: a twist along an annulus is no conjugation on the groups of
the components.

## Main results

* `UniversalPairing.apply_eq_and_eq_one_of_peripheral`
-/

open Function Manifold3 Set TopManifold Topology

open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal)

noncomputable section

namespace UniversalPairing

variable {V : Type} [TopologicalSpace V] [CompactSpace V] [ConnectedSpace V]

/-- **Automorphisms over the boundary are trivial.**  Let the boundary components of a geometrically
atoroidal manifold which are no tori be given by embeddings, with arcs from the base point.  If an
automorphism of the fundamental group is on the group of each component the conjugation by some
element, and this element is the identity for one component, then it is so for all, and the
automorphism is the identity. -/
theorem apply_eq_and_eq_one_of_peripheral (hV : Canon.IsOrientableManifold 3 V)
    (hirr : Manifold3.IsIrreducible V) (hg : IsGeomAtoroidal V) {I : Type} {C : I → Type}
    [∀ i, TopologicalSpace (C i)] [∀ i, PathConnectedSpace (C i)]
    [∀ i, LocallyPathConnectedSpace (C i)] {f : ∀ i, C(C i, V)} (hf : ∀ i, IsEmbedding (f i))
    {s : ∀ i, C i} (hT : ∀ i, connectedComponentIn (boundary 3 V) (f i (s i)) = range (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (hC : ∀ i, IsEmpty (C i ≃ₜ Circle × Circle))
    (hall : ∀ y ∈ boundary 3 V,
      IsEmpty (connectedComponentIn (boundary 3 V) y ≃ₜ Circle × Circle) → ∃ i, y ∈ range (f i))
    {x : V} (k : ∀ i, Path x (f i (s i))) {φ : FundamentalGroup V x ≃* FundamentalGroup V x}
    {r : I → FundamentalGroup V x}
    (hφ : ∀ i l, φ (peripheral (f i) (k i) l) = r i * peripheral (f i) (k i) l * (r i)⁻¹) {i : I}
    (hi : r i = 1) : (∀ y, φ y = y) ∧ ∀ j, r j = 1 := by
  have hM := IsTopologicalManifold.ofOther hV.1
  have := hM.t2Space
  obtain ⟨P, hsh, hmiss⟩ := exists_colourPattern V hM
  obtain ⟨W, _, p, hp, hps, _, _, _⟩ := ColourPattern.exists_simplyConnected_cover hM
  obtain ⟨e₀, rfl⟩ := hps x
  obtain ⟨ρ, hρ, hα, ho⟩ := exists_isReflectionRep hV hirr hg hsh hmiss
    ⟨_, mem_boundary_and_isEmpty hf hT hC i⟩ hp hps
  obtain ⟨S, hS⟩ :=
    exists_isComponentSystem_of_boundary hf hT hC hd hall hsh hmiss hp hps e₀ k
  set κ := AlgebraicTopology.deckEquiv
    (Port.isQuotientCoveringMap_deckTransformations hp hps) e₀
  have key := hρ.apply_eq_and_eq_one hα ho (isTriangulation_faceGraph P hM hp) hS
    (φ := κ.trans (φ.trans κ.symm)) (r := fun j => κ.symm (r j)) (fun j l hl => ?_) (i := i)
    (by rw [hi, map_one])
  · refine ⟨fun y => ?_, fun j => κ.symm.injective ((key.2 j).trans (map_one _).symm)⟩
    simpa using key.1 (κ.symm y)
  · obtain ⟨c, hc⟩ := hl
    have hc' : peripheral (f j) (k j) c = κ l := hc
    have := hφ j c
    rw [hc'] at this
    refine κ.injective ?_
    simpa using this

end UniversalPairing
