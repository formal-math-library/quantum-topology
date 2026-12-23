import Canon.Lemmas.FurtherNotions.CoverBar

/-!
# Increasing unions of Kan complexes

A Kan complex that is the union of an increasing sequence of Kan complexes is the colimit of the
sequence in the infinity-category of spaces, as each simplex has a first stage. An increasing union
of open subspaces gives such a union of the singular simplices, as simplices are compact.

## Main definitions and results

* `FurtherNotions.Steps`: the natural numbers, with objects in a larger universe.
* `FurtherNotions.IsUnion c`: the vertex of the cocone `c` is an increasing union.
* `FurtherNotions.IsUnion.isColimitCocone`, `FurtherNotions.isUnion_singularKan`
-/

open CategoryTheory Simplicial Opposite Topology InfinityCat CoherentNerve
open Limits (Cocone)

noncomputable section

namespace FurtherNotions

/-- The natural numbers, as a category with objects in a larger universe. -/
abbrev Steps : Type 1 :=
  InducedCategory ℕ ULift.down.{1}

namespace Steps

/-- The natural numbers in the larger universe. -/
def up : ℕ ⥤ Steps where
  obj k := ULift.up k
  map f := InducedCategory.homMk f

/-- The natural numbers in the smaller universe. -/
abbrev down : Steps ⥤ ℕ :=
  inducedFunctor _

instance : IsIso (StrictColimit.lowerNerve down) :=
  StrictColimit.isIso_lowerNerve _ up rfl rfl

end Steps

variable {G : Steps ⥤ Kan.{0}}

/-- The vertex of a cocone under a sequence is the increasing union of its members. -/
structure IsUnion (c : Cocone G) : Prop where
  injective (k : Steps) (l : SimplexCategoryᵒᵖ) : Function.Injective ((c.ι.app k).hom.app l)
  exists_eq {l : SimplexCategoryᵒᵖ} (y : c.pt.obj.obj l) : ∃ k z, (c.ι.app k).hom.app l z = y

/-- **An increasing union of Kan complexes is their colimit.** -/
theorem IsUnion.isColimitCocone {c : Cocone G} (hc : IsUnion c) :
    IsColimitCocone (nerveCocone c ≫ ofNerve Kan.{0}) (vertexOf c.pt) := by
  refine StrictColimit.isColimitCocone_nerveCocone Steps.down (c.whisker Steps.up)
    (StrictColimit.isWeakEquivalence_of_initialLifts (c.whisker Steps.up) ⊤ (fun _ => le_top) ?_
      fun l y _ => ?_)
  · have : IsIso (⊤ : c.pt.obj.Subcomplex).ι := inferInstance
    exact HigherCat.isWeakEquivalence_of_isIso _
  classical
  have h : ∃ k : ℕ, ∃ z, (c.ι.app (ULift.up k)).hom.app l z = y :=
    (hc.exists_eq y).imp' ULift.down fun _ => id
  obtain ⟨z, hz⟩ := Nat.find_spec h
  refine ⟨⟨Nat.find h, z⟩, hz, fun ⟨k, z'⟩ hz' => ?_⟩
  let f := homOfLE (Nat.find_min' h ⟨z', hz'⟩)
  have hf := congrArg (fun g => g.hom.app l z) (c.w (Steps.up.map f))
  exact ⟨CategoryOfElements.homMk _ _ f (hc.injective _ l (hf.trans (hz.trans hz'.symm))),
    fun _ => CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)⟩

section Singular

variable {X : Steps ⥤ TopCat.{0}} (c : Cocone X) (hι : ∀ k, IsOpenEmbedding (c.ι.app k))
  (hX : ∀ x : c.pt, ∃ k, x ∈ Set.range (c.ι.app k))

include hι hX

/-- A compact family of points of an increasing union of open subspaces lies in one of them. -/
theorem exists_range_subset {K : Type} [TopologicalSpace K] [CompactSpace K] (s : C(K, c.pt)) :
    ∃ k, ∀ x, s x ∈ Set.range (c.ι.app k) := by
  let S (k : ℕ) := s ⁻¹' Set.range (c.ι.app (ULift.up k))
  have h : Monotone S := fun k k' h x ⟨z, hz⟩ => ⟨X.map (Steps.up.map (homOfLE h)) z,
    (ConcreteCategory.congr_hom (c.w (Steps.up.map (homOfLE h))) z).trans hz⟩
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover S
    (fun k => (hι (ULift.up k)).isOpen_range.preimage s.continuous)
    (fun x _ => Set.mem_iUnion.2 ((hX (s x)).imp' ULift.down fun _ => id)) h.directed_le
  exact ⟨ULift.up k, fun x => hk (Set.mem_univ x)⟩

/-- The singular simplices of an increasing union of open subspaces are an increasing union. -/
theorem isUnion_singularKan : IsUnion (singularKan.mapCocone c) where
  injective k l g g' h := (TopCat.toSSetObjEquiv _ l).injective <| ContinuousMap.ext fun x =>
    (hι k).injective (congrArg (fun y => TopCat.toSSetObjEquiv c.pt l y x) h)
  exists_eq {l} y := by
    obtain ⟨k, hk⟩ := exists_range_subset c hι hX (TopCat.toSSetObjEquiv c.pt l y)
    choose g hg using hk
    exact ⟨k, (TopCat.toSSetObjEquiv _ l).symm ⟨g, (hι k).isEmbedding.continuous_iff.2
      ((continuous_congr hg).2 (TopCat.toSSetObjEquiv c.pt l y).continuous)⟩,
      (TopCat.toSSetObjEquiv c.pt l).injective (ContinuousMap.ext hg)⟩

end Singular

end FurtherNotions
