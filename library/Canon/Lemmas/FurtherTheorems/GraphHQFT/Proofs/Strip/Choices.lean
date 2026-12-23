/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Maps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry

/-!
# Choices for the matrix of a coloured cobordism

A map of a coloured cobordism that is on the ends that of given frames is part of a choice for the
matrix, with any tracks of the strata, and there is such a map.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.ofTracks`: the choice of a map and of tracks.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.nonempty_choice`: there are choices.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The strips in their own coordinates. -/
def RibbonGraph.StripMap.refl {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : Γ.StripMap where
  map _ := id
  continuousOn _ := continuousOn_id
  bijOn _ := Set.bijOn_id _
  map_corner _ _ _ := rfl
  block_eq _ _ _ _ _ _ h := h

namespace ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}

section Choice

variable {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {g : P.mapClass.Rep}
  (hs : ∀ m, g.1.1 (P.source.offMarks m) = a.map.1.1 m)
  (ht : ∀ m, g.1.1 (P.target.offMarks m) = b.map.1.1 m) {p : P.graph.Stratum → P.Point}
  (t : ∀ e, P.Track (p e) e) [PathConnectedSpace X]

/-- **The choice of a map and of tracks**, where the map is on the ends that of the frames. -/
def Choice.ofTracks : P.Choice a b where
  map := g
  path w := (P.exists_path hs ht a.path b.path t w).choose
  source :=
    { map_eq := fun m _ e => (congrArg g.1.1 (Subtype.ext e)).trans (hs m)
      path_eq := fun m _ e =>
        (P.exists_path hs ht a.path b.path t _).choose_spec.1 m (Subtype.ext e.symm)
      point := fun m => P.source.point (a.point m)
      track := fun m => P.source.track (a.track m)
      mapsTrack := fun _ => P.source.mapsTrack_iff.2 rfl }
  target :=
    { map_eq := fun m _ e => (congrArg g.1.1 (Subtype.ext e)).trans (ht m)
      path_eq := fun m _ e =>
        (P.exists_path hs ht a.path b.path t _).choose_spec.2.1 m (Subtype.ext e.symm)
      point := fun m => P.target.point (b.point m)
      track := fun m => P.target.track (b.track m)
      mapsTrack := fun _ => P.target.mapsTrack_iff.2 rfl }
  point := p
  track := t
  path_copy e := ((P.exists_path hs ht a.path b.path t _).choose_spec.2.2 e rfl).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)
  strips := .refl _
  strips_eq _ _ _ := rfl
  rises _ := true

end Choice

/-- **There are choices** for the matrix of a coloured cobordism. -/
theorem nonempty_choice {T : PointedEilenbergMacLaneOne G X x}
    {M N : ColouredSurface S T.fundamentalGroupEquiv} (P : ColouredCobordism M N) (a : Frame M)
    (b : Frame N) : Nonempty (P.Choice a b) := by
  have := T.isEilenbergMacLaneOne.1
  obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
  obtain ⟨H⟩ := P.source.homotopicRel ⟨g, hg⟩ a.map
  obtain ⟨K⟩ := P.target.homotopicRel ⟨g, hg⟩ b.map
  obtain ⟨g', L, h, h'⟩ := P.exists_homotopyRel ⟨g, hg⟩ H K
  choose p t using fun e => P.toXGraph.exists_track e
  exact ⟨.ofTracks (fun m => (L.apply_one _).symm.trans ((h 1 m).trans (H.apply_one m)))
    (fun m => (L.apply_one _).symm.trans ((h' 1 m).trans (K.apply_one m))) fun e => (t e).some⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
