/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CompositeIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutStrips
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.EndTiles
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thin
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TrimGraph

/-!
# The tiles in which the boxes of a composite end

The boxes of both parts of a composite and of the whole end in the same tiles of the three surfaces,
if the surface between the parts cuts them straight.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Trim.exists_fitsTiles`: these tiles.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile)
open FurtherTheorems.GraphHQFT.Thickening
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Composite

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N} {K : P.Composite R Q}

variable (K) in
/-- The ends of arcs on the incoming surface are those of the first part. -/
theorem source_tip (m : L.marks) :
    Q.source.tip m = (K.part₀.arc (P.source.tip m).1, (P.source.tip m).2) := by
  have h₁ : Q.source.toFun m = K.j₀ (P.graph.tip (P.source.tip m)) :=
    (K.source_eq.1 m).trans (congrArg K.j₀ (P.source.toFun_mark m))
  refine Q.graph.end_injective ((Q.source.toFun_mark m).symm.trans (h₁.trans ?_))
  refine ((K.part₀.isPart.tip_eq (P.source.tip m).1 (P.source.tip m).2).resolve_right
    fun h => ?_).symm
  exact disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary h.2
    (h₁ ▸ Q.source.mem_boundary _)

variable (K) in
/-- The ends of arcs on the outgoing surface are those of the second part. -/
theorem target_tip (m : N.marks) :
    Q.target.tip m = (K.part₁.arc (R.target.tip m).1, (R.target.tip m).2) := by
  have h₁ : Q.target.toFun m = K.j₁ (R.graph.tip (R.target.tip m)) :=
    (K.target_eq.1 m).trans (congrArg K.j₁ (R.target.toFun_mark m))
  refine Q.graph.end_injective ((Q.target.toFun_mark m).symm.trans (h₁.trans ?_))
  refine ((K.part₁.isPart.tip_eq (R.target.tip m).1 (R.target.tip m).2).resolve_right
    fun h => ?_).symm
  exact disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary h.2
    (h₁ ▸ Q.target.mem_boundary _)

namespace Trim

variable (T : K.Trim)

/-- The squares in which the arcs of the first part end between both parts. -/
theorem eventually_left (a : M.marks) : ∀ᶠ q in 𝓝ˢ unitTile,
    K.j₀ (T.isSeam_left.graph.arc (P.target.tip a).1 (q.1, level (P.target.tip a).2, q.2)) =
      (T.box a).passage (if M.sign a then q.1 else 1 - q.1, 1 / 2, q.2) := by
  have hs : M.sign a = (P.target.tip a).2 := (P.target.sign_eq a).trans (by simp)
  rw [hs]
  filter_upwards [T.isSeam_left.eventually_arc_tip a
    (u := if (P.target.tip a).2 then 7 / 6 else -(1 / 6)) (by
      cases (P.target.tip a).2 <;> norm_num [FurtherTheorems.GraphHQFT.inward])] with q hq
  refine hq.trans (congrArg (T.box a).passage ?_)
  cases (P.target.tip a).2 <;> norm_num [onward, level]

/-- They are those in which the arcs of the second part end there. -/
theorem eventually_right (a : M.marks) : ∀ᶠ q in 𝓝ˢ unitTile,
    K.j₁ (T.isSeam_right.graph.arc (R.source.tip a).1 (q.1, level (R.source.tip a).2, q.2)) =
      (T.box a).passage (if M.sign a then q.1 else 1 - q.1, 1 / 2, q.2) := by
  have hs : M.sign a = !(R.source.tip a).2 := (R.source.sign_eq a).trans (by simp)
  rw [hs]
  filter_upwards [T.isSeam_right.eventually_arc_tip a
    (u := if (R.source.tip a).2 then 7 / 6 else -(1 / 6)) (by
      cases (R.source.tip a).2 <;> norm_num [FurtherTheorems.GraphHQFT.inward])] with q hq
  refine hq.trans (congrArg (T.box a).passage ?_)
  cases (R.source.tip a).2 <;> norm_num [onward, level]

/-- **The boxes end in tiles**, which are the same for the parts and for the whole. -/
theorem exists_fitsTiles {c₀ c₁ c} {s₀ : L.EndIso ⟨T.left, c₀⟩ false}
    {t₀ : M.EndIso ⟨T.left, c₀⟩ true} {s₁ : M.EndIso ⟨T.right, c₁⟩ false}
    {t₁ : N.EndIso ⟨T.right, c₁⟩ true}
    {s : L.EndIso ⟨T.whole, c⟩ false} {t : N.EndIso ⟨T.whole, c⟩ true}
    (hs₀ : ∀ m, s₀.toFun m = P.source.toFun m) (hs₀' : s₀.tip = P.source.tip)
    (ht₀ : ∀ m, t₀.toFun m = P.target.toFun m) (ht₀' : t₀.tip = P.target.tip)
    (hs₁ : ∀ m, s₁.toFun m = R.source.toFun m) (hs₁' : s₁.tip = R.source.tip)
    (ht₁ : ∀ m, t₁.toFun m = R.target.toFun m) (ht₁' : t₁.tip = R.target.tip)
    (hs : ∀ m, s.toFun m = Q.source.toFun m) (hs' : s.tip = Q.source.tip)
    (ht : ∀ m, t.toFun m = Q.target.toFun m) (ht' : t.tip = Q.target.tip) :
    ∃ (T₀ : Tiles L.toMarkedSurface) (T₁ : Tiles M.toMarkedSurface) (T₂ : Tiles N.toMarkedSurface),
      s₀.FitsTiles T₀ ∧ t₀.FitsTiles T₁ ∧ s₁.FitsTiles T₁ ∧ t₁.FitsTiles T₂ ∧ s.FitsTiles T₀ ∧
        t.FitsTiles T₂ := by
  obtain ⟨T₀, h₀⟩ := s.exists_tiles fun m q hq => by
    rw [hs', funext hs]
    exact T.source_notMem m q hq
  obtain ⟨T₂, h₂⟩ := t.exists_tiles fun m q hq => by
    rw [ht', funext ht]
    exact T.target_notMem m q hq
  obtain ⟨T₁, h₁⟩ := t₀.exists_tiles fun a q hq => by
    rw [ht₀', funext ht₀]
    rintro ⟨m, hm, h⟩
    refine T.passage_notMem a (if M.sign a then q.1 else 1 - q.1, q.2) ⟨?_, hq.2⟩
      ⟨m, hm, (congrArg K.j₀ h).trans ((T.eventually_left a).self_of_nhdsSet q hq)⟩
    obtain ⟨h₁, h₂⟩ := hq.1
    split_ifs
    exacts [hq.1, ⟨by linarith, by linarith⟩]
  have hd : ∀ a m, P.source.tip m ≠ P.target.tip a := fun a m h =>
    P.disjoint_range.ne_of_mem ⟨_, P.source.toFun_mark m⟩ ⟨_, P.target.toFun_mark a⟩ (by rw [h])
  have hd' : ∀ a m, R.source.tip a ≠ R.target.tip m := fun a m h =>
    R.disjoint_range.ne_of_mem ⟨_, R.source.toFun_mark a⟩ ⟨_, R.target.toFun_mark m⟩ (by rw [h])
  refine ⟨T₀, T₁, T₂, fun m => ?_, h₁, fun a => ?_, fun m => ?_, h₀, h₂⟩
  · filter_upwards [h₀ m, T.isSeam_left.eventually_arc_free (a := P.source.tip m)
      fun ⟨a, ha⟩ => hd a m ha.symm] with q hq hq'
    rw [hs', K.source_tip, hs] at hq
    rw [hs₀', hs₀]
    exact K.isClosedEmbedding₀.injective ((K.source_eq.1 _).symm.trans (hq.trans hq'.symm))
  · filter_upwards [h₁ a, T.eventually_left a, T.eventually_right a] with q hq hq' hq''
    rw [ht₀', ht₀] at hq
    rw [hs₁', hs₁]
    exact K.isClosedEmbedding₁.injective ((K.glue_apply _).symm.trans
      ((congrArg K.j₀ hq).trans (hq'.trans hq''.symm)))
  · filter_upwards [h₂ m, T.isSeam_right.eventually_arc_free (a := R.target.tip m)
      fun ⟨a, ha⟩ => hd' a m ha] with q hq hq'
    rw [ht', K.target_tip, ht] at hq
    rw [ht₁', ht₁]
    exact K.isClosedEmbedding₁.injective ((K.target_eq.1 _).symm.trans (hq.trans hq'.symm))

end Trim

end FurtherTheory.GraphHQFT.ColouredCobordism.Composite

end
