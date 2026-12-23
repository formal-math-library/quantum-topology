/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Marks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Frames
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkPieces

/-!
# The frame of a union of marks

The frame of a union of two marks consists of the frames of both marks, and its states are the pairs
of their states.

## Main results

* `FurtherTheory.GraphHQFT.Frame.isPart_ofMark_left`, `isPart_ofMark_right`: the frames of the marks
  are parts of that of the union.
* `FurtherTheory.GraphHQFT.Frame.isPair_ofMark`: its states.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum
open FurtherTheorems.GraphHQFT (markColouring unionTri)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.Frame

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (S : BraidedGCrossed k G γ.GCentre)
  (φ : FundamentalGroup.Concat X x ≃* G) {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L)
  (a : Mark x M) (b : Mark x N)

section Parts

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- The frame of the first mark is a part of that of the union. -/
theorem isPart_ofMark_left : (Frame.ofMark S φ a).IsPart
    (ColouredSurface.DisjointUnion.ofXManifold D).i (Frame.ofMark S φ (a.union D b)) where
  tile_eq := isEmptyElim
  map_eq m := D.charMap_i m.1
  path_eq m t := congrArg (fun p : Path _ _ => p t)
    (FurtherTheorems.GraphHQFT.markPath_union_inl D a b m.1)
  track_eq := isEmptyElim
  objectIso_eq := isEmptyElim
  tri_side := isEmptyElim
  side_snd := isEmptyElim

/-- The frame of the second mark is a part of that of the union. -/
theorem isPart_ofMark_right : (Frame.ofMark S φ b).IsPart
    (ColouredSurface.DisjointUnion.ofXManifold D).j (Frame.ofMark S φ (a.union D b)) where
  tile_eq := isEmptyElim
  map_eq m := D.charMap_j m.1
  path_eq m t := congrArg (fun p : Path _ _ => p t)
    (FurtherTheorems.GraphHQFT.markPath_union_inr D a b m.1)
  track_eq := isEmptyElim
  objectIso_eq := isEmptyElim
  tri_side := isEmptyElim
  side_snd := isEmptyElim

end Parts

variable [RightRigidCategory γ.GCentre] {R : Reps k γ} {S φ a}

/-- Triangles of two marks with equal labels and states. -/
theorem match_ofMark {m : Mark x L} {i : M.M → L.M} {s : (Frame.ofMark S φ a).State R}
    {r : (Frame.ofMark S φ m).State R} {u : a.T.Simplex 2} {u' : m.T.Simplex 2}
    (h : ∀ q, u'.toSingular q = i (u.toSingular q))
    (hl : ∀ j, (markColouring m φ R (stateOfMark S φ R m r)).label u' j =
      (markColouring a φ R (stateOfMark S φ R a s)).label u j)
    (hs : (markColouring m φ R (stateOfMark S φ R m r)).state u' =
      (markColouring a φ R (stateOfMark S φ R a s)).state u) :
    FurtherTheorems.GraphHQFT.Colouring.Match i s.1 r.1 u u' := by
  simp only [label_stateOfMark, state_stateOfMark] at hl hs
  exact ⟨h, funext hl, hs⟩

/-- **The states of the frame of a union of marks** are pairs. -/
theorem isPair_ofMark {b : Mark x N} {s : (Frame.ofMark S φ a).State R}
    {t : (Frame.ofMark S φ b).State R} {r : (Frame.ofMark S φ (a.union D b)).State R}
    (h : a.unionColEquiv D b φ R (stateOfMark S φ R _ r) =
      (stateOfMark S φ R a s, stateOfMark S φ R b t)) : IsPair (.ofXManifold D) s t r where
  isUnion := by
    have hi := fun u => match_ofMark (s := s) (r := r)
      (FurtherTheorems.GraphHQFT.unionTri_inl_apply D a b u)
      (fun j => (FurtherTheorems.GraphHQFT.label_unionTri_inl D a b φ R _ u j).trans (by rw [h]))
      ((FurtherTheorems.GraphHQFT.state_unionTri_inl D a b φ R _ u).trans (by rw [h]))
    have hj := fun u => match_ofMark (s := t) (r := r)
      (FurtherTheorems.GraphHQFT.unionTri_inr_apply D a b u)
      (fun j => (FurtherTheorems.GraphHQFT.label_unionTri_inr D a b φ R _ u j).trans (by rw [h]))
      ((FurtherTheorems.GraphHQFT.state_unionTri_inr D a b φ R _ u).trans (by rw [h]))
    refine ⟨fun u => ⟨_, hi u⟩, fun u => ⟨_, hj u⟩, fun u => ?_⟩
    obtain ⟨u | u, rfl⟩ := (unionTri D a b).surjective u
    exacts [.inl ⟨u, hi u⟩, .inr ⟨u, hj u⟩]
  left := isEmptyElim
  right := isEmptyElim

end FurtherTheory.GraphHQFT.Frame

end
