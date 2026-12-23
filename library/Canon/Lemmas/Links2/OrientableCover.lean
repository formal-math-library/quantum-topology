/-
The fundamental group of a closed surface contains that of a closed orientable surface.
-/
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Lemmas.Surface.ClosedSmoothStructure
import Canon.Lemmas.TwistedAlexander.CoveringShapiro

/-!
# Orientable surfaces and fundamental groups of closed surfaces

An infinite fundamental group of a closed surface has a subgroup that is the fundamental group of an
orientable closed surface with handles: of the surface itself or of its orientation covering.

## Main results

* `Surface.simplyConnectedSpace_of_genus_zero`: the sphere.
* `Surface.infinite_fundamentalGroup_of_one_le`: the closed orientable surfaces with handles.
* `Surface.exists_isOfType_injective`: the orientable surface for any closed surface.
-/

open scoped Manifold ContDiff

namespace Surface

/-- A closed orientable surface of genus zero is simply connected. -/
theorem simplyConnectedSpace_of_genus_zero {S : Type*} [TopologicalSpace S]
    (hS : IsOfType S 0 0 0) : SimplyConnectedSpace S := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_sphere
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- A closed orientable surface is a closed manifold. -/
theorem isClosedManifold_of_isOfType {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) : TopManifold.IsClosedManifold 2 S :=
  TopManifold.isClosedManifold_iff_isTopologicalManifold.2
    ⟨hS.isTopologicalManifold, hS.compactSpace, hS.topManifold_boundary_eq_empty_iff.2 rfl⟩

/-- A closed orientable surface with at least one handle has an infinite fundamental group. -/
theorem infinite_fundamentalGroup_of_one_le {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (hg : 1 ≤ g) (x : S) : Infinite (FundamentalGroup S x) := by
  have := hS.connectedSpace
  have := (isClosedManifold_of_isOfType hS).chartedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  by_contra hfin
  have := not_infinite_iff_finite.1 hfin
  have : Subsingleton (Bruschlinsky.H1 S) := subsingleton_of_forall_eq 0 fun h =>
    Bruschlinsky.eq_zero_of_loopPairing_eq_zero x h fun a => by
      have ha := congrArg (Bruschlinsky.loopPairing x h) (card_nsmul_eq_zero' (x := a))
      rw [map_nsmul, map_zero, smul_eq_zero] at ha
      exact ha.resolve_left Nat.card_pos.ne'
  have h0 := hS.finrank_H1.2.2 rfl
  rw [Module.finrank_zero_of_subsingleton] at h0
  omega

/-- An infinite fundamental group of a closed connected surface has a subgroup that is the
fundamental group of an orientable closed surface with at least one handle. -/
theorem exists_isOfType_injective {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : TopManifold.IsClosedManifold 2 S) (x : S) [Infinite (FundamentalGroup S x)] :
    ∃ (F : Type) (_ : TopologicalSpace F) (y : F) (g : ℕ)
      (f : FundamentalGroup F y →* FundamentalGroup S x),
      1 ≤ g ∧ IsOfType F g 0 0 ∧ Function.Injective f := by
  obtain ⟨_, _⟩ := exists_chartedSpace_isManifold_of_isClosedManifold hS
  have := hS.compactSpace
  have := hS.t2Space
  by_cases h : Manifold.IsOrientableB (𝓡 2) S
  · obtain ⟨o⟩ := h
    obtain ⟨g, ⟨Sg, -⟩, -⟩ := Checks.ClosedSurfaces.existsUnique_closedOriented o
    refine ⟨S, _, x, g, MonoidHom.id _, Nat.one_le_iff_ne_zero.2 ?_, Sg.isOfType,
      Function.injective_id⟩
    rintro rfl
    have := simplyConnectedSpace_of_genus_zero Sg.isOfType
    have : Subsingleton (FundamentalGroup S x) :=
      inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x x))
    exact not_finite (FundamentalGroup S x)
  · have := Manifold.TwistedIBundle.Cover.connectedSpace_of_not_isOrientableB h
    have : CompactSpace (Manifold.TwistedIBundle.Cover (𝓡 2) S) :=
      ⟨Manifold.TwistedIBundle.Cover.isCompact_preimage_proj isCompact_univ⟩
    obtain ⟨g, ⟨Sg, -⟩, -⟩ := Checks.ClosedSurfaces.existsUnique_closedOriented
      (Manifold.TwistedIBundle.Cover.orientation (I := 𝓡 2) (S := S))
    obtain ⟨y, rfl⟩ := Manifold.TwistedIBundle.Cover.surjective_proj (I := 𝓡 2) x
    have hp := Manifold.TwistedIBundle.Cover.isCoveringMap_proj (I := 𝓡 2) (S := S)
    refine ⟨_, _, y, g, FundamentalGroup.map ⟨_, hp.continuous⟩ y, Nat.one_le_iff_ne_zero.2 ?_,
      Sg.isOfType, AlgebraicTopology.injective_fundamentalGroup_map_of_isCoveringMap hp y⟩
    rintro rfl
    have := simplyConnectedSpace_of_genus_zero Sg.isOfType
    have : Finite (Manifold.TwistedIBundle.Cover.proj ⁻¹'
        {Manifold.TwistedIBundle.Cover.proj y} : Set (Manifold.TwistedIBundle.Cover (𝓡 2) S)) :=
      (Set.toFinite {y, Manifold.TwistedIBundle.Cover.deck y}).subset fun _ hη =>
        Manifold.TwistedIBundle.Cover.eq_or_eq_deck_of_proj_eq hη
    have : Finite (FundamentalGroup S (Manifold.TwistedIBundle.Cover.proj y)) :=
      Finite.of_injective _ (hp.monodromy_injective_of_simplyConnected ⟨y, rfl⟩)
    exact not_finite (FundamentalGroup S (Manifold.TwistedIBundle.Cover.proj y))

end Surface
