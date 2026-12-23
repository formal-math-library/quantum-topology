/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.Proofs.UliftMetComponents
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.Proofs.MonicFunctor
import Canon.Lemmas.SSet.UliftEquivalence
import Canon.Lemmas.SSet.UliftHomSpace

/-!
# Monic functors in a larger universe

The mapping spaces of a lift to a larger universe are the lifts of the mapping spaces, and its edges
have the same classes.  So a functor is monic when its lift is.

## Main results

* `InfinityCat.exists_iso_comp_mapSpaceMap_ulift`: maps of mapping spaces in a larger universe.
* `InfinityCat.IsMonic.of_ulift`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Supplements (isComponentEquivalence_iff_toMetComponents)

namespace InfinityCat

variable {X Y : SSet.{u}} {F : X ⟶ Y}

/-- The map of mapping spaces of a lifted functor is the lift of its map of mapping spaces. -/
theorem exists_iso_comp_mapSpaceMap_ulift (F : X ⟶ Y) (x y : X _⦋0⦌) :
    ∃ (a : uliftFunctor.{v}.obj (X.mapSpace x y) ≅
        (uliftFunctor.{v}.obj X).mapSpace (ULift.up x) (ULift.up y))
      (b : uliftFunctor.{v}.obj (Y.mapSpace (F.app _ x) (F.app _ y)) ≅
        (uliftFunctor.{v}.obj Y).mapSpace (ULift.up (F.app _ x)) (ULift.up (F.app _ y))),
      a.hom ≫ mapSpaceMap (uliftFunctor.{v}.map F) (ULift.up x) (ULift.up y) =
        uliftFunctor.{v}.map (mapSpaceMap F x y) ≫ b.hom := by
  obtain ⟨a, ha⟩ := Ulift.exists_homSpace_iso.{v} x y
  obtain ⟨b, hb⟩ := Ulift.exists_homSpace_iso.{v} (F.app _ x) (F.app _ y)
  have h₁ : mapSpace.arrows a.hom = (Ulift.intervalTensorIso.{v} _).inv ≫
      uliftFunctor.{v}.map (mapSpace.arrows (𝟙 (X.mapSpace x y))) :=
    (congrArg mapSpace.arrows (by rw [CategoryTheory.Functor.map_id, Category.id_comp])).trans
      (ha (𝟙 _))
  have h₂ : mapSpace.arrows (uliftFunctor.{v}.map (mapSpaceMap F x y) ≫ b.hom) =
      (Ulift.intervalTensorIso.{v} _).inv ≫
        uliftFunctor.{v}.map (mapSpace.arrows (mapSpaceMap F x y)) := hb _
  have h₃ : mapSpace.arrows (mapSpaceMap F x y) = mapSpace.arrows (𝟙 _) ≫ F :=
    (congrArg mapSpace.arrows (Category.id_comp _)).symm.trans (arrows_comp_mapSpaceMap F (𝟙 _))
  refine ⟨a, b, mapSpace.hom_ext ((arrows_comp_mapSpaceMap _ a.hom).trans (Eq.trans ?_ h₂.symm))⟩
  rw [h₁, h₃, Functor.map_comp]
  exact Category.assoc _ _ _

/-- The class of an edge does not depend on the universe. -/
theorem edgeClass_eq_of_edgeUp {x y : X _⦋0⦌} {e e' : Edge x y}
    (h : edgeClass (Ulift.edgeUp.{v} e) = edgeClass (Ulift.edgeUp.{v} e')) :
    edgeClass e = edgeClass e' := by
  let down {a b : (uliftFunctor.{v}.obj X) _⦋0⦌} (f : Edge a b) : Edge a.down b.down :=
    Edge.mk f.edge.down (congrArg ULift.down f.src_eq) (congrArg ULift.down f.tgt_eq)
  let D := Truncated.HomotopyCategory.lift (V := (truncation 2).obj (uliftFunctor.{v}.obj X))
    (D := ((truncation 2).obj X).HomotopyCategory) (fun a => .mk a.down)
    (fun f => edgeClass (down (Edge.ofTruncated f)))
    (fun a => Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) a.down)
    (fun {_ _ _ f g k} s =>
      let t : Edge.CompStruct (X := uliftFunctor.{v}.obj X) (Edge.ofTruncated f)
        (Edge.ofTruncated g) (Edge.ofTruncated k) := s
      Truncated.HomotopyCategory.homMk_comp_homMk (V := (truncation 2).obj X)
        (Edge.CompStruct.mk (e₀₁ := down (Edge.ofTruncated f)) (e₁₂ := down (Edge.ofTruncated g))
          (e₀₂ := down (Edge.ofTruncated k)) t.simplex.down (congrArg ULift.down t.d₂)
          (congrArg ULift.down t.d₀) (congrArg ULift.down t.d₁)).toTruncated)
  have hD (f : Edge x y) : D.map (edgeClass (Ulift.edgeUp.{v} f)) = edgeClass f :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _
  exact (hD e).symm.trans ((congrArg D.map h).trans (hD e'))

/-- A functor is monic when its lift to a larger universe is. -/
theorem IsMonic.of_ulift (h : IsMonic (uliftFunctor.{v}.map F)) : IsMonic F where
  isComponentEquivalence x y := by
    obtain ⟨a, b, hab⟩ := exists_iso_comp_mapSpaceMap_ulift.{u, v} F x y
    obtain ⟨V, w, j, hw, hw', hj⟩ := h.isComponentEquivalence (ULift.up x) (ULift.up y)
    have hb : Supplements.IsComponentEquivalence b.hom :=
      isComponentEquivalence_iff_toMetComponents.2
        (HigherCat.isWeakEquivalence_of_isIso b.hom).toMetComponents
    refine isComponentEquivalence_iff_toMetComponents.2
      (HigherCat.isWeakEquivalence_toMetComponents_of_ulift.{u, v}
        (isComponentEquivalence_iff_toMetComponents.1 (hb.comp_iff.1 ?_)))
    exact ⟨V, a.hom ≫ w, j,
      (Category.assoc _ _ _).trans ((congrArg (a.hom ≫ ·) hw).trans hab),
      (HigherCat.isWeakEquivalence_of_isIso a.hom).comp hw', hj⟩
  exists_edge {x y} e he := by
    obtain ⟨f, hf⟩ := h.exists_edge (x := ULift.up x) (y := ULift.up y) (Ulift.edgeUp.{v} e)
      (Ulift.isInvertibleEdge_edgeUp he)
    exact ⟨Edge.mk f.edge.down (congrArg ULift.down f.src_eq) (congrArg ULift.down f.tgt_eq),
      edgeClass_eq_of_edgeUp.{u, v} hf⟩

end InfinityCat
