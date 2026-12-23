/-
The part of a lift to `SU(2)` over an open set of a bifold without singular points.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Bundle

/-!
# Lifts over open parts of a bifold

A lift of a bifold bundle to `SU(2)` over a subset restricts to an open part of the bifold without
singular points.

## Main definition

* `FurtherProofs.BifoldPart.spinLift`: the restriction.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb TopologicalSpace

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {O : Opens M}
  (hO : Disjoint (O : Set M) S) {P : BifoldBundle A} {R : Set M}

/-- The open subsets of pieces of charts which lie in a piece of the lift `L`. -/
def subpieces (O : Opens M) (L : SpinLift P R) : Set (Piece A O × Set (Coord n)) :=
  {q | IsOpen q.2 ∧ q.2 ⊆ q.1.domain ∧ ∃ V, (q.1.index, V) ∈ L.pieces ∧ q.2 ⊆ V}

open scoped Classical in
/-- A piece of the lift `L` which contains a given set. -/
def origin (L : SpinLift P R) (q : Piece A O × Set (Coord n)) : A.Index × Set (Coord n) :=
  (q.1.index, if h : ∃ V, (q.1.index, V) ∈ L.pieces ∧ q.2 ⊆ V then h.choose else ∅)

theorem origin_mem {L : SpinLift P R} {q : Piece A O × Set (Coord n)} (hq : q ∈ subpieces O L) :
    origin L q ∈ L.pieces := by
  rw [origin, dif_pos hq.2.2]
  exact hq.2.2.choose_spec.1

theorem subset_origin {L : SpinLift P R} {q : Piece A O × Set (Coord n)} (hq : q ∈ subpieces O L) :
    q.2 ⊆ (origin L q).2 := by
  rw [origin, dif_pos hq.2.2]
  exact hq.2.2.choose_spec.2

/-- **The restriction of a lift** to an open part without singular points. -/
def spinLift (L : SpinLift P R) {R' : Set O} (hR : R' = Subtype.val ⁻¹' R) :
    SpinLift (bundle hO P) R' where
  pieces := subpieces O L
  isOpen_piece q hq := by
    refine ⟨hq.1, fun x hx => ⟨⟨hq.2.1 hx, FlatModel.isFree_empty x⟩, ?_⟩⟩
    rw [hR, mem_preimage]
    exact (q.1.coe_chart (hq.2.1 hx)) ▸
      ((L.isOpen_piece _ (origin_mem hq)).2 x (subset_origin hq hx)).2
  exists_piece m hm := by
    rw [hR] at hm
    obtain ⟨p, hp, x, hx, h⟩ := L.exists_piece m hm
    obtain ⟨h1, h2⟩ := L.isOpen_piece p hp
    obtain ⟨q, hq, hxq, hqp⟩ := exists_piece (O := O) (h2 x hx).1 (h ▸ m.2) (h1.mem_nhds hx)
    refine ⟨(q, q.domain), ⟨q.isOpen_domain, Subset.rfl, p.2, ?_, hqp⟩, x, hxq, Subtype.ext ?_⟩
    · rw [hq]
      exact hp
    · refine (q.coe_chart hxq).trans ?_
      rw [hq, h]
  lift q r := L.lift (origin L q) (origin L r)
  liftsRotation q hq r hr x hx y hy h := L.liftsRotation _ (origin_mem hq) _ (origin_mem hr) x
    (subset_origin hq hx) y (subset_origin hr hy) (chart_eq_of_atlas (hq.2.1 hx) (hr.2.1 hy) h)
  lift_comp q hq r hr o ho x hx y hy z hz h h' := L.lift_comp _ (origin_mem hq) _ (origin_mem hr) _
    (origin_mem ho) x (subset_origin hq hx) y (subset_origin hr hy) z (subset_origin ho hz)
    (chart_eq_of_atlas (hq.2.1 hx) (hr.2.1 hy) h) (chart_eq_of_atlas (hr.2.1 hy) (ho.2.1 hz) h')
  continuousOn_lift q hq r hr U ψ h :=
    (L.continuousOn_lift _ (origin_mem hq) _ (origin_mem hr) U ψ (isLift_of_atlas hO h)).mono
      fun _ hx => ⟨⟨hx.1.1, subset_origin hq hx.1.2⟩, subset_origin hr hx.2⟩

end FurtherProofs.BifoldPart
