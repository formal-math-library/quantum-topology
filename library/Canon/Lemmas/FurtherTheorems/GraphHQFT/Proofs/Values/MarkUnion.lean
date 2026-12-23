/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkFrame
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkPieces

/-!
# Frames of unions of marks

## Main definitions

* `FurtherTheorems.GraphHQFT.markUnionState`: two states as one of the frame of a union.

## Main results

* `FurtherTheorems.GraphHQFT.isRenamed_markFrame_union`: the frame of a union of marks is the union of
  their frames.
-/

open Function Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT HQFT.StateSum
open CenterInduction TensorCat.Grading TensorCat.Grading.GCentre

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L : XManifold.{0} X x 2}
  (D : M.DisjointUnion N L) (a : Mark x M) (b : Mark x N)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (S : BraidedGCrossed k G γ.GCentre)

/-- The state of the frame of a union of marks that is given by two states. -/
def markUnionState (i : (Frame.union (LabelledSurface.DisjointUnion.ofXManifold (S := S) (φ := φ) D)
    (markFrame a φ R S) (markFrame b φ R S)).State) : (markFrame (a.union D b) φ R S).State :=
  (markState (a.union D b) φ R S).symm ((a.unionColEquiv D b φ R).symm
    ((Frame.unionState _ _ _ i).map (markState a φ R S) (markState b φ R S)))

/-- **The frame of a union of marks** is the union of their frames. -/
theorem isRenamed_markFrame_union : (markFrame (a.union D b) φ R S).IsRenamed
    (Frame.union (.ofXManifold D) (markFrame a φ R S) (markFrame b φ R S))
      (markUnionState D a b φ R S) where
  path q := by
    have hi : ∀ {p m s}, p = D.i m → markPath (a.union D b) p s = markPath a m s := by
      rintro _ m s rfl
      rw [markPath_union_inl]
      rfl
    have hj : ∀ {p m s}, p = D.j m → markPath (a.union D b) p s = markPath b m s := by
      rintro _ m s rfl
      rw [markPath_union_inr]
      rfl
    suffices h : (Frame.union (.ofXManifold D) (markFrame a φ R S) (markFrame b φ R S)).path q =
        (markFrame (a.union D b) φ R S).path q by rw [h]
    ext s
    rcases D.isCompl_range.codisjoint.top_le (mem_univ q.1) with ⟨m, h⟩ | ⟨m, h⟩
    · exact (Frame.union_path_i (.ofXManifold D) (markFrame a φ R S) (markFrame b φ R S)
        (m := ⟨m, fun a => a.elim0⟩) h.symm s).trans (hi h.symm).symm
    · exact (Frame.union_path_j (.ofXManifold D) (markFrame a φ R S) (markFrame b φ R S)
        (m := ⟨m, fun a => a.elim0⟩) h.symm s).trans (hj h.symm).symm
  graph_eq i := by
    set s := Frame.unionState _ _ _ i
    set c := (a.unionColEquiv D b φ R).symm (s.map (markState a φ R S) (markState b φ R S)) with hc
    have hc' : a.unionColEquiv D b φ R c = (markState a φ R S s.1, markState b φ R S s.2) :=
      Equiv.apply_symm_apply _ _
    have hl := label_markState (a.union D b) φ R S (markUnionState D a b φ R S i)
    have hs := state_markState (a.union D b) φ R S (markUnionState D a b φ R S i)
    rw [markUnionState, Equiv.apply_symm_apply] at hl hs
    refine (Frame.graph_union _ _ _ i id).trans (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ ((unionTri D a b).surjective.range_comp _)
      refine (Sum.elim_range _ _).symm.trans (congrArg range (funext fun t => ?_))
      have key : ∀ {f f' : stdSimplex ℝ (Fin 3) → L.M} {l l' : Fin 3 → R.Label} {n n' : ℕ},
          (∀ q, f' q = f q) → (∀ m, l' m = l m) → n' = n → (f, l, n) = (f', l', n') := by
        intro f f' l l' n n' h h' h''
        rw [funext h, funext h', h'']
      rcases t with t | t
      · refine key (unionTri_inl_apply D a b t) (fun m => ?_) ?_
        · refine (congrFun₂ hl.symm _ m).trans ((label_unionTri_inl D a b φ R c t m).trans ?_)
          rw [hc']
          exact congrFun₂ (label_markState a φ R S s.1) t m
        · refine (congrFun hs.symm _).trans ((state_unionTri_inl D a b φ R c t).trans ?_)
          rw [hc']
          exact congrFun (state_markState a φ R S s.1) t
      · refine key (unionTri_inr_apply D a b t) (fun m => ?_) ?_
        · refine (congrFun₂ hl.symm _ m).trans ((label_unionTri_inr D a b φ R c t m).trans ?_)
          rw [hc']
          exact congrFun₂ (label_markState b φ R S s.2) t m
        · refine (congrFun hs.symm _).trans ((state_unionTri_inr D a b φ R c t).trans ?_)
          rw [hc']
          exact congrFun (state_markState b φ R S s.2) t
    · change range (Frame.slit _ _ _) ∪ range (Frame.slit _ _ _) = range (Frame.slit _ _ _)
      rw [range_eq_empty, range_eq_empty, range_eq_empty, union_self]

end FurtherTheorems.GraphHQFT

end
