/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.OfUpright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Comp
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cut
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.InsertExists

/-!
# Every upright graph is refined by one with cut arcs

A coupon is inserted in every arc of an upright graph that meets none.  Then its arcs are those of a
graph with cut arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism.Cutting.ofTied`: the graph with cut arcs of a refinement
  each of whose arcs meets a coupon.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.exists_cutBordism`: every coloured upright graph between
  coloured surfaces is refined by one with cut arcs.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace UprightGraph.Beads

variable {W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph W} (B : Γ.Beads)

/-- The ends on the boundary are those of the graph. -/
theorem arc_level {r : B.Piece} {e : Bool} (h : r ∉ range (B.leg !e)) (q : ℝ × ℝ) :
    B.graph.arc r (q.1, level e, q.2) = Γ.arc (B.base r) (q.1, level e, q.2) :=
  congrArg (fun t => Γ.arc (B.base r) (q.1, t, q.2))
    (B.pieceHeight_of_none (by_contra fun hn => h (B.mem_range_leg.2 (.inr hn))))

/-- If there is a coupon on every arc, then every piece meets one. -/
theorem isTied (h : ∀ r, (∃ top, r ∈ range (Γ.leg top)) ∨ ∃ e, (r, e) ∈ B.tips) :
    B.graph.IsTied := by
  rintro (r | i)
  · obtain ⟨top, h⟩ | ⟨e, he⟩ := h r
    · have := B.mem_range_leg (r := .inl r) (e := !top)
      rw [Bool.not_not] at this
      exact ⟨top, this.2 (.inl h)⟩
    · exact ⟨!e, ⟨.inr ⟨(r, e), he⟩, (0 : Fin 1)⟩, if_neg (by simp)⟩
  · exact ⟨i.1.2, ⟨.inr i, (0 : Fin 1)⟩, if_pos rfl⟩

end UprightGraph.Beads

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

namespace UprightCobordism

variable (P : UprightCobordism M N)

variable {P} in
/-- A refinement each of whose arcs meets a coupon, as a graph with cut arcs. -/
def Cutting.ofTied {Γ : UprightGraph P.space} (h : Γ.IsTied) (F : Γ.Refinement P.graph id)
    (hF : ∀ r e, r ∉ range (Γ.leg !e) → ∀ q ∈ unitTile,
      Γ.arc r (q.1, level e, q.2) = P.graph.arc (F.arc r) (q.1, level e, q.2)) : P.Cutting where
  space := P.space
  toDiffeomorph := .refl _ _ _
  isPreserving := HQFT.ManifoldOrientation.isPreserving_id _
  graph := Γ.toCut
  refines := h.refinement.comp F
  thick_eq r hr q hq := hF (Γ.strandArc r) r.1.2
    (fun h => (Γ.halfArc_mem_range_iff r.1.1 r.1.2 r.1.2).1 h hr rfl) q hq

theorem nonempty_cutting : Nonempty P.Cutting := by
  obtain ⟨B, hB⟩ := P.graph.exists_beads
    {i | i.2 = true ∧ ∀ top, i.1 ∉ range (P.graph.leg top)}
  refine ⟨.ofTied (B.isTied fun r => ?_) B.refinement fun r e hr q _ => B.arc_level hr q⟩
  by_cases h : ∃ top, r ∈ range (P.graph.leg top)
  · exact .inl h
  · exact .inr ⟨true, hB ▸ ⟨rfl, not_exists.1 h⟩⟩

end UprightCobordism

namespace UprightBordism

variable (P : UprightBordism M N)

/-- A refinement by a graph with cut arcs has tracks and colours. -/
theorem exists_toCutting_eq (D : P.toUprightCobordism.Cutting) :
    ∃ D' : P.Cutting, D'.toCutting = D := by
  have h₁ : ∀ r, ∃ p : Path x (D.map (D.graph.strandBase r)),
      ∀ i (hr : D.refines.arc r = P.arcAt i), r.1.1 ∈ D.graph.cut → markEnd i = r.1.2 →
        Path.Homotopic.Quotient.trans (.mk p) (D.refines.arcClass D.agree hr) =
          (markTrack i).trans (P.tileClass i) := by
    intro r
    by_cases h : r.1.1 ∈ D.graph.cut
    · set j := D.mark (⟨r.1.1, h⟩, r.1.2)
      have hj := (D.arcAt_mark (⟨r.1.1, h⟩, r.1.2)).symm
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective
        (((markTrack j).trans (P.tileClass j)).trans (D.refines.arcClass D.agree hj).symm)
      refine ⟨p, fun i hr _ he => ?_⟩
      obtain rfl : j = i := P.mark_eq ((D.arcAt_mark _).trans hr) ((D.markEnd_mark _).trans he.symm)
      refine (congrArg (Path.Homotopic.Quotient.trans · _) hp).trans ?_
      exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
        ((congrArg _ (Path.Homotopic.Quotient.symm_trans _)).trans
          (Path.Homotopic.Quotient.trans_refl _))
    · obtain ⟨p, -⟩ := Path.Homotopic.Quotient.mk_surjective
        ((P.colouring.track (D.refines.arc r)).trans (D.refines.arcClass D.agree rfl).symm)
      exact ⟨p, fun _ _ h' => (h h').elim⟩
  choose A hA using h₁
  have h₂ : ∀ c, Nonempty (Path x (D.map (D.graph.couponBase c))) := fun c =>
    ⟨((Path.Homotopic.Quotient.mk (A _)).trans (D.graph.toUpright.legClass
      (D.graph.uprightMap D.map) false ⟨c, ⟨0, D.graph.size_pos c⟩⟩).symm).out⟩
  exact ⟨{ toCutting := D
           track := A
           couponTrack := fun c => (h₂ c).some
           track_eq := hA
           colour := fun r => _
           iso := fun r => Iso.refl _ }, rfl⟩

/-- **Every coloured upright graph between coloured surfaces is refined by one with cut arcs.** -/
theorem exists_cutBordism : ∃ B : CutBordism M N, Nonempty (B.upright.Refinement P) := by
  obtain ⟨D, -⟩ := P.exists_toCutting_eq P.nonempty_cutting.some
  exact ⟨D.bordism, ⟨D.refinement⟩⟩

end UprightBordism

end FurtherTheorems.GraphHQFT

end
