/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.CutColouring

/-!
# Graphs with cut arcs between coloured surfaces as upright graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism.upright`: a graph with cut arcs between coloured surfaces as an
  upright graph between them.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

namespace CutBordism

variable (P : CutBordism M N)

/-- The strand at a marked point. -/
def strandAt (i : Marks M N) : P.graph.Strand :=
  ⟨((P.mark.symm i).1, (P.mark.symm i).2), fun _ => (P.mark.symm i).1.2⟩

theorem strandAt_mark (r : P.graph.Strand) (h : r.1.1 ∈ P.graph.cut) :
    P.strandAt (P.mark (⟨r.1.1, h⟩, r.1.2)) = r :=
  Subtype.ext (congrArg (fun j : ↥P.graph.cut × Bool => ((j.1 : P.graph.Arc), j.2))
    (P.mark.symm_apply_apply (⟨r.1.1, h⟩, r.1.2)))

theorem strandAt_mem (i : Marks M N) : (P.strandAt i).1.1 ∈ P.graph.cut :=
  (P.mark.symm i).1.2

theorem mark_strandAt (i : Marks M N) :
    P.mark (⟨(P.strandAt i).1.1, P.strandAt_mem i⟩, (P.strandAt i).1.2) = i :=
  P.mark.apply_symm_apply i

theorem markEnd_eq (i : Marks M N) : markEnd i = (P.strandAt i).1.2 :=
  (congrArg markEnd (P.mark_strandAt i)).symm.trans (P.mark_end _)

/-- The upright graph between marked surfaces. -/
def uprightCobordism : UprightCobordism M N where
  space := P.space
  graph := P.graph.toUpright
  map := P.graph.uprightMap P.map
  place := P.place
  injective_place := P.injective_place
  range_place := P.range_place
  arcAt := P.strandAt
  tile_eq i q hq := by
    have h := P.tile_eq (P.mark.symm i) q hq
    rw [P.mark.apply_symm_apply] at h
    rw [h, P.markEnd_eq]
    rfl
  exists_arcAt r e hr := by
    have h := mt P.graph.exists_legStrand_iff.2 hr
    obtain ⟨h, he⟩ := Classical.not_imp.1 h
    exact ⟨_, P.strandAt_mark r h, (P.mark_end _).trans (not_not.1 he)⟩
  map_inl m h := by
    obtain ⟨h', e⟩ := CutGraph.exists_uprightMap_eq (g := P.map) ⟨_, h⟩ rfl
    exact e.trans (P.map_inl m h')
  map_inr m h := by
    obtain ⟨h', e⟩ := CutGraph.exists_uprightMap_eq (g := P.map) ⟨_, h⟩ rfl
    exact e.trans (P.map_inr m h')

theorem exists_track_eq {i : Marks M N} {r : P.graph.Strand} (h : r.1.1 ∈ P.graph.cut)
    (hi : P.mark (⟨r.1.1, h⟩, r.1.2) = i) :
    ∃ p : Path (markPoint i) (P.map (P.graph.strandBase r)),
      FieldTheoryResults.SurgeryHQFT.LiesAlong P.map
        (fun s => P.graph.thick r (1 / 2, (1 - s) * level r.1.2 + s, 1)) p ∧
      (markTrack i).trans (.mk p) = .mk (P.colouring.strandTrack r) := by
  subst hi
  exact P.track_eq r h

/-- The chosen track of a marked point gives the track of the strand there. -/
theorem markTrack_trans (i : Marks M N) : (markTrack i).trans (P.uprightCobordism.tileClass i) =
    .mk (P.colouring.strandTrack (P.strandAt i)) := by
  obtain ⟨p, hp, h⟩ := P.exists_track_eq (P.strandAt_mem i) (P.mark_strandAt i)
  refine Eq.trans (congrArg _ ?_) h
  refine (CutGraph.mk_eq_of_liesAlong (straight (unitLevel (markEnd i)) 1)
    hp (fun u => CutGraph.front_straight _ _ _ u ?_) _ _).symm
  rw [P.markEnd_eq]
  change level _ + u * (1 - level _) = _
  ring

theorem between_tileClass (i : Marks M N) : between φ (markTrack i) (P.uprightCobordism.tileClass i)
    (.mk (P.colouring.strandTrack (P.strandAt i))) = 1 := by
  rw [between, P.markTrack_trans, FurtherTheory.GraphHQFT.quot_self]

/-- **The upright graph between coloured surfaces.** -/
def upright : UprightBordism M N where
  toUprightCobordism := P.uprightCobordism
  colouring := P.colouring.toUpright
  colourIso i := eqToIso (congrArg markColour (P.mark_strandAt i).symm) ≪≫
    (P.colourIso _ (P.strandAt_mem i)).symm ≪≫ (S.action.unitIso.app _).symm ≪≫
      (S.action.congrIso (P.between_tileClass i).symm).app _

end CutBordism

end FurtherTheorems.GraphHQFT

end
