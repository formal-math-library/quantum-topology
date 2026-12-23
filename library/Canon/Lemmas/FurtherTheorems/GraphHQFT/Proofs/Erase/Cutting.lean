/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Strands
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.OfUpright

/-!
# Refinements between surfaces without an inserted coupon

A graph with cut arcs refines an upright graph between marked surfaces.  When an inserted coupon is
erased, the graph still refines the upright graph and ends on the boundary in the same way.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism.Cutting.erase`: the refinement without the coupon.
* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.cutting`: a graph with cut arcs between coloured
  surfaces as a refinement.
-/

open Set CategoryTheory TensorCat RibbonGraphB

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The cut strands of the graph without the coupon end on the boundary as before. -/
theorem CutGraph.IsErasable.thick_level {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}
    {D : Fin Γ.coupons} {e : Bool} (h : Γ.IsErasable D e) (r : h.erase.Strand)
    (hr : r.1.1 ∈ h.erase.cut) {q : ℝ × ℝ} (hq : q ∈ unitTile) :
    h.erase.thick r (q.1, level r.1.2, q.2) =
      Γ.thick (h.oldStrand r) (q.1, level r.1.2, q.2) := by
  obtain ⟨⟨b, i⟩, hb⟩ := r
  have he := (h.old_mem_cut_iff b).2 hr
  refine Eq.trans ?_ (congrFun (Γ.thick_strand _ _).symm _)
  change h.restArc b i _ = Γ.arc (h.old b e) i _
  have hp : (q.1, level i, q.2) ∈ column := ⟨hq.1, trivial, hq.2⟩
  by_cases hs : h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut
  · rw [h.restArc_of_mem hs.1 hs.2]
    cases i <;> cases e
    · exact (hs.2 he).elim
    · rw [h.spliced_of_le hp (by norm_num [level]), h.old_true_of_eq hs.1]
    · rw [h.spliced_of_ge hp (by norm_num [level]), hs.1]
    · exact (hs.2 he).elim
  · rw [show h.restArc b i = Γ.arc (h.old b i) i from if_neg hs, ← h.old_eq hs]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

/-- **The refinement without an inserted coupon.** -/
def UprightCobordism.Cutting.erase {P : UprightCobordism M N} (D : P.Cutting)
    {c : Fin D.graph.coupons} {e : Bool} (h : D.graph.IsErasable c e)
    (hc : c ∉ range D.refines.coupon) : P.Cutting where
  space := D.space
  toDiffeomorph := D.toDiffeomorph
  isPreserving := D.isPreserving
  graph := h.erase
  refines := h.coarsen D.refines hc
  thick_eq r hr q hq := by
    have h₁ := D.thick_eq (h.oldStrand r) ((h.oldStrand_mem_cut_iff r).2 hr) q hq
    rw [h.oldStrand_snd] at h₁
    exact (h.thick_level r hr hq).trans h₁

/-- **A graph with cut arcs between coloured surfaces**, as a refinement of the upright graph that
it refines. -/
def UprightBordism.Refinement.cutting {B : CutBordism M N} {P : UprightBordism M N}
    (F : B.upright.Refinement P) : P.toUprightCobordism.Cutting where
  space := B.space
  toDiffeomorph := F.toDiffeomorph
  isPreserving := F.isPreserving
  graph := B.graph
  refines := F.refines
  thick_eq r hr q hq := by
    have h := UprightCobordism.arc_arcAt (P' := B.uprightCobordism) F.refines F.place_eq
      (B.mark (⟨r.1.1, hr⟩, r.1.2))
    refine (B.tile_eq (⟨r.1.1, hr⟩, r.1.2) q hq).symm.trans ((F.place_eq _).symm.trans
      (congrArg F.toDiffeomorph ((P.tile_eq _ q hq).trans ?_)))
    rw [B.mark_end, ← h]
    exact congrArg (fun r' => P.graph.arc (F.refines.arc r') (q.1, level r.1.2, q.2))
      (B.strandAt_mark r hr)

end FurtherTheorems.GraphHQFT

end
