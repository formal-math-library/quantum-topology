import Canon.Lemmas.InfinityCat.LocalObjects.UniversalArrow

/-!
# Local objects and composition

In a quasicategory composition with a morphism `s : a ⟶ b` is a map `Map(b, Z) ⟶ Map(a, Z)`, unique
up to homotopy and given by a family of triangles with first edge `s`.  An object `Z` is `S`-local
exactly when these maps are homotopy equivalences for all `s` in `S`.

See more: Lurie, *Higher topos theory*, Definition 5.5.4.1.

## Main results

* `InfinityCat.isHomotopyEquivalence_precompositionMap_iff`: the restriction of cones to the source
  of `s` is a homotopy equivalence exactly when composition with `s` is one.
* `InfinityCat.isLocalObject_iff_isComparisonMap`: local objects in terms of composition.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- **Composition with an edge.**  For a morphism `s : a ⟶ b` of a quasicategory and an object `Z`
let `φ : Map(b, Z) ⟶ Map(a, Z)` be composition with `s`, by a family of triangles with first edge
`s`.  It is a homotopy equivalence exactly when the restriction of cones under `s` to `a` is. -/
theorem isHomotopyEquivalence_precompositionMap_iff {s : C _⦋1⦌} {Z : C _⦋0⦌}
    {φ : SSet.mapSpace C (C.δ 0 s) Z ⟶ SSet.mapSpace C (C.δ 1 s) Z}
    (hφ : IsComparisonMap (𝟙 C) (Edge.mk' s) Z φ) :
    InfinityFoundations.IsHomotopyEquivalence (precompositionMap s Z) ↔
      InfinityFoundations.IsHomotopyEquivalence φ := by
  have h := isLocalObject_iff_isOrth {s} Z
  simp only [IsLocalObject, Set.mem_singleton_iff, forall_eq] at h
  exact h.trans (isHomotopyEquivalence_iff_isOrth (SSet.isFullInclusion_id C) hφ).symm

/-- **Local objects.**  An object `Z` of a quasicategory is `S`-local exactly when, for every
morphism `s : a ⟶ b` in `S`, composition with `s` is a homotopy equivalence
`Map(b, Z) ⟶ Map(a, Z)`; this holds for one choice of the composition as for all of them. -/
theorem isLocalObject_iff_isComparisonMap (S : Set (C _⦋1⦌)) (Z : C _⦋0⦌) :
    IsLocalObject S Z ↔ ∀ s ∈ S, ∃ φ : SSet.mapSpace C (C.δ 0 s) Z ⟶ SSet.mapSpace C (C.δ 1 s) Z,
      IsComparisonMap (𝟙 C) (Edge.mk' s) Z φ ∧ InfinityFoundations.IsHomotopyEquivalence φ := by
  refine forall₂_congr fun s _ => ⟨fun h => ?_, fun ⟨φ, hφ, h⟩ =>
    (isHomotopyEquivalence_precompositionMap_iff hφ).2 h⟩
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap (G := 𝟙 C) (Edge.mk' s) Z
  exact ⟨φ, hφ, (isHomotopyEquivalence_precompositionMap_iff hφ).1 h⟩

end InfinityCat
