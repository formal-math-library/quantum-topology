import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.FurtherNotions.FreeSimplicialGroup
import Canon.Lemmas.FurtherNotions.IncreasingUnion
import Canon.Lemmas.FurtherNotions.Realisation
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SatakeTheory.IndCompletion.HomotopyEquivalenceRealisation

/-!
# The singular chains of a space as a Kan complex

The formal sums of the singular simplices of a space form a Kan complex with the homology groups of
the space as homotopy groups. In the infinity-category of spaces it inverts homotopy equivalences,
and it is the colimit of its values on the bar construction of a cover by two open sets and on an
increasing sequence of open subspaces that cover the space.

## Main definitions and results

* `FurtherNotions.chainsKan`: the functor.
* `FurtherNotions.chainsKan.isInvertibleEdge`, `FurtherNotions.chainsKan.isColimitCocone_bar`,
  `FurtherNotions.chainsKan.isUnion`.
-/

open CategoryTheory Simplicial Opposite Topology InfinityCat CoherentNerve HigherCat
  SatakeTheory.AnimatedEquivalence CobordismProgram.Bisimplicial
open Limits (Cocone)

noncomputable section

namespace FurtherNotions

/-- The formal sums of the singular simplices of a space. -/
def chainsKan : TopCat.{0} ⥤ Kan.{0} :=
  TopCat.toSSet ⋙ freeKan

namespace chainsKan

/-- The diagonal of the formal sums consists of the formal sums of the diagonal. -/
def diagonalIso (W : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    diag.obj (W ⋙ freeKan ⋙ ObjectProperty.ι _) ≅ (freeKan.obj (diag.obj W)).obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {d d'} θ =>
    ConcreteCategory.hom_ext _ _ fun _ => (Finsupp.mapDomain_comp
      (f := (W.map θ).app d) (g := (W.obj d').map θ)).symm

variable {X : Type} [TopologicalSpace X] (U : Fin 2 → Set X)

/-- **The chains of a space are the colimit of those of the bar construction of a cover.** -/
theorem isColimitCocone_bar (hU : ∀ i, IsOpen (U i)) (hX : ⋃ i, U i = Set.univ) :
    IsColimitCocone (nerveCocone ((chainsKan.mapCocone
      (CoverBar.choicesCocone U)).whisker CoverBar.ofDelta) ≫ ofNerve Kan.{0})
        (vertexOf (chainsKan.obj (TopCat.of X))) := by
  refine StrictColimit.isColimitCocone_nerveCocone CoverBar.ofDelta
    (chainsKan.mapCocone (CoverBar.choicesCocone U))
      ((Realisation.isWeakEquivalence_labelledValues_iff _).2 ?_)
  have h := (Realisation.isWeakEquivalence_labelledValues_iff _).1
    (CoverBar.isWeakEquivalence_bar U hU hX)
  exact (isWeakEquivalence_of_isIso (diagonalIso _).hom).comp (FreeKan.isWeakEquivalence_map h)

/-- Homotopy equivalences are inverted by chains. -/
theorem isInvertibleEdge {A B : TopCat.{0}} (g : A ⟶ B) (hg : g.hom.IsHomotopyEquiv) :
    IsInvertibleEdge (SSet.Edge.mk' ((nerveMap chainsKan ≫ ofNerve Kan.{0}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g))) := by
  have := (chainsKan.obj A).property
  have := (chainsKan.obj B).property
  obtain ⟨I⟩ := isInvertibleEdge_ofNerve (chainsKan.map g)
    (isHomotopyEquivalence_of_isWeakEquivalence (FreeKan.isWeakEquivalence_map
      (IsHomotopyEquivalence.isWeakEquivalence
        (SatakeTheory.HomotopyEquivalence.isHomotopyEquivalence_toSSet_map hg))))
  refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) ?_
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact congrArg ((ofNerve Kan.{0}).app _) (nerveMap_app_mk₁ chainsKan g).symm

/-- The chains of an increasing union of open subspaces are an increasing union. -/
theorem isUnion {X : Steps ⥤ TopCat.{0}} (c : Cocone X) (hι : ∀ k, IsOpenEmbedding (c.ι.app k))
    (hX : ∀ x : c.pt, ∃ k, x ∈ Set.range (c.ι.app k)) : IsUnion (chainsKan.mapCocone c) where
  injective k l := Finsupp.mapDomain_injective ((isUnion_singularKan c hι hX).injective k l)
  exists_eq {l} (y : (TopCat.toSSet.obj c.pt).obj l →₀ ℤ) := by
    have hc {k k' : Steps} (f : k ⟶ k') (z : (chainsKan.obj (X.obj k)).obj.obj l) :
        (chainsKan.map (c.ι.app k')).hom.app l ((chainsKan.map (X.map f)).hom.app l z) =
          (chainsKan.map (c.ι.app k)).hom.app l z :=
      congrArg (fun g => g.hom.app l z) ((chainsKan.mapCocone c).w f)
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨ULift.up 0, (0 : _ →₀ ℤ), Finsupp.mapDomain_zero
        (f := (TopCat.toSSet.map (c.ι.app (ULift.up 0))).app l)⟩
    | single a n =>
      obtain ⟨k, z, rfl⟩ := (isUnion_singularKan c hι hX).exists_eq a
      exact ⟨k, Finsupp.single z n, Finsupp.mapDomain_single⟩
    | add f g hf hg =>
      obtain ⟨⟨k⟩, z, hz⟩ := hf
      obtain ⟨⟨k'⟩, z', hz'⟩ := hg
      let a := Steps.up.map (homOfLE (le_max_left k k'))
      let a' := Steps.up.map (homOfLE (le_max_right k k'))
      let w : (TopCat.toSSet.obj (X.obj _)).obj l →₀ ℤ := (chainsKan.map (X.map a)).hom.app l z
      let w' : (TopCat.toSSet.obj (X.obj _)).obj l →₀ ℤ := (chainsKan.map (X.map a')).hom.app l z'
      exact ⟨_, w + w', Finsupp.mapDomain_add.trans
        (congrArg₂ (· + ·) ((hc a z).trans hz) ((hc a' z').trans hz'))⟩

end chainsKan

end FurtherNotions
