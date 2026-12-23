/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimPattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Meet
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.PairedPattern

/-!
# The closed pattern on the boundary of the exterior of a cut graph

The triangles on the two sheets of a coupon are glued as in the double of the standard segment, but
for the sides of the slits.  At an arc that is not cut the sides of the two slits at its ends are
glued.  At a cut arc they are glued to the sides of the tiles in a pattern on the boundary of the
manifold less these tiles.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.End`: the ends on the boundary.
* `FurtherTheorems.GraphHQFT.CutGraph.outerFace`: the triangles.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.exists_isClosedPattern`: they make a closed pattern.
* `FurtherTheorems.GraphHQFT.CutGraph.iUnion_range_outerFace`: they cover the boundary of the exterior.
-/

open Set Function Complex
open Relation (EqvGen)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.PinchCollar (Segment)
open FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- Joined points of the double of a segment are joined by any gluing that includes its gluing. -/
theorem eqvGen_of_doubleTri_eq {n : ℕ} (s : Segment n) {I : Type}
    {mate : I × Fin 3 → Option (I × Fin 3)}
    {R : I × stdSimplex ℝ (Fin 3) → I × stdSimplex ℝ (Fin 3) → Prop} {f : s.Cell × Bool → I}
    (hf : ∀ d p y, s.glueEdge d p = some y → mate (f d, p) = some (f y.1, y.2))
    (hR : ∀ z z', GlueStep mate z z' → R z z') {d d' : s.Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (h : s.doubleTri [] d q = s.doubleTri [] d' q') : EqvGen R (f d, q) (f d', q') := by
  have key : ∀ z z', EqvGen (FieldTheoryResults.PinchCollar.EdgeStep s.doubleMate) z z' →
      EqvGen R (f (s.doubleIndex.symm z.1), z.2) (f (s.doubleIndex.symm z'.1), z'.2) := by
    intro z z' hz
    induction hz with
    | rel z z' hzz =>
      obtain ⟨p, p', u, hm, hx, hy⟩ := hzz
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 hm
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      refine .rel _ _ (hR _ _ ⟨p, b.2, u, ?_, hx, hy⟩)
      refine (hf _ _ _ hb).trans ?_
      rw [← e₁, Equiv.symm_apply_apply]
    | refl z => exact .refl _
    | symm z z' _ ih => exact ih.symm _ _
    | trans z z' z'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  simpa using key _ _ (s.joined_of_eq [] h)

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- The ends on the boundary: the halves of the cut arcs. -/
abbrev End : Type :=
  Γ.cut × Bool

/-- The triangles of the doubles of the standard segments of the coupons. -/
abbrev DoubleCell : Type :=
  Σ c : Fin Γ.coupons, (wholeSegment (Γ.size_pos c)).Cell × Bool

/-- The place on the page of a point of a triangle of a double. -/
def doublePlace (x : Γ.DoubleCell) (q : stdSimplex ℝ (Fin 3)) : couponPage (Γ.size x.1) :=
  stdFace (Γ.size_pos x.1) (cellStd (Γ.size_pos x.1) x.2.1) q

/-- A triangle of a double on the sheets. -/
def doubleFace (x : Γ.DoubleCell) : C(stdSimplex ℝ (Fin 3), W.W) :=
  (Γ.sheet x.1 x.2.2).comp (stdFace (Γ.size_pos x.1) (cellStd (Γ.size_pos x.1) x.2.1))

theorem doubleFace_apply (x : Γ.DoubleCell) (q : stdSimplex ℝ (Fin 3)) :
    Γ.doubleFace x q = Γ.sheet x.1 x.2.2 (Γ.doublePlace x q) :=
  rfl

/-- One point of the double is one point on the sheets. -/
theorem doubleFace_eq_of_doubleTri {c : Fin Γ.coupons}
    {d d' : (wholeSegment (Γ.size_pos c)).Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (h : (wholeSegment (Γ.size_pos c)).doubleTri [] d q =
      (wholeSegment (Γ.size_pos c)).doubleTri [] d' q') :
    Γ.doubleFace ⟨c, d⟩ q = Γ.doubleFace ⟨c, d'⟩ q' := by
  obtain ⟨hp, he⟩ := (wholeSegment (Γ.size_pos c)).sheet_eq_iff.1 h
  have hz : Γ.doublePlace ⟨c, d⟩ q = Γ.doublePlace ⟨c, d'⟩ q' := Subtype.ext
    (congrArg (fun x => ((wholeSegment (Γ.size_pos c)).movedPoint
      (x, (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)) : ℂ)) hp)
  rw [doubleFace_apply, doubleFace_apply, ← hz]
  rcases he with he | hg
  · exact congrArg (fun b => Γ.sheet c b _) he
  · exact Γ.sheet_eq_of_ramp c _ _
      ((couponRamp_stdMoved_eq_zero_iff (Γ.size_pos c) (cellStd _ d.1) q).2 hg)

/-- One place of two sheets of a coupon on which they agree is one point of the double. -/
theorem doubleTri_eq_of_doublePlace {c : Fin Γ.coupons}
    {d d' : (wholeSegment (Γ.size_pos c)).Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (hz : (Γ.doublePlace ⟨c, d⟩ q : ℂ) = Γ.doublePlace ⟨c, d'⟩ q')
    (hb : d.2 = d'.2 ∨ couponRamp (Γ.size c) (Γ.doublePlace ⟨c, d⟩ q) = 0) :
    (wholeSegment (Γ.size_pos c)).doubleTri [] d q =
      (wholeSegment (Γ.size_pos c)).doubleTri [] d' q' :=
  (wholeSegment (Γ.size_pos c)).sheet_eq_iff.2 ⟨Subtype.ext (stdMoved_injective _ hz),
    hb.imp id fun hR => (couponRamp_stdMoved_eq_zero_iff (Γ.size_pos c) (cellStd _ d.1) q).1 hR⟩

/-- The side of the slit at an end of an arc, as an edge of a triangle of a double. -/
def slitEdge (a : (Γ.Arc × Bool) × Bool) : Γ.DoubleCell × Fin 3 :=
  (⟨(Γ.foot a.1.1 a.1.2).1, ((Γ.foot a.1.1 a.1.2).2, .inl a.2), a.1.2⟩, slitCorner a.2)

/-- The place of a point of a side of a slit. -/
theorem doublePlace_slit {c : Fin Γ.coupons} (j : Fin (Γ.size c)) (κ b : Bool)
    (u : stdSimplex ℝ (Fin 2)) :
    (Γ.doublePlace ⟨c, (j, .inl κ), b⟩ (stdSimplex.map (slitCorner κ).succAbove u) : ℂ) =
      (j : ℕ) + slitOffset κ u := by
  refine coe_stdFace_slit (Γ.size_pos c) j κ _ ?_ u
  simp [cellStd, Segment.index, Segment.slot, wholeSegment]

theorem sideArc_foot (a : Γ.Arc) (b : Bool) : Γ.sideArc (Γ.foot a b).1 b (Γ.foot a b).2 = a := by
  cases b
  · rfl
  · exact Γ.perm.symm_apply_apply a

theorem slitEdge_sideArc {c : Fin Γ.coupons} (j : Fin (Γ.size c)) (κ b : Bool) :
    Γ.slitEdge ((Γ.sideArc c b j, b), κ) = (⟨c, (j, .inl κ), b⟩, slitCorner κ) :=
  congrArg (fun i : Γ.Arc => ((⟨i.1, (i.2, .inl κ), b⟩, slitCorner κ) : Γ.DoubleCell × Fin 3))
    (Γ.foot_sideArc c b j)

/-- The sense in which a side of a slit is run through. -/
theorem slitEdge_direction (a : (Γ.Arc × Bool) × Bool) :
    ((wholeSegment (Γ.size_pos (Γ.slitEdge a).1.1)).cellPositive (Γ.slitEdge a).1.2 ==
      decide ((Γ.slitEdge a).2 = 1)) = (a.1.2 != a.2) := by
  obtain ⟨⟨a, b⟩, κ⟩ := a
  cases b <;> cases κ <;> rfl

theorem slitEdge_injective : Injective Γ.slitEdge := by
  rintro ⟨⟨a, b⟩, κ⟩ ⟨⟨a', b'⟩, κ'⟩ h
  have h' := congrArg (fun y : Γ.DoubleCell × Fin 3 =>
    (Γ.sideArc y.1.1 y.1.2.2 y.1.2.1.1, y.1.2.2, y.1.2.1.2)) h
  simp only [slitEdge, sideArc_foot, Prod.mk.injEq, Sum.inl.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  rfl

variable {X T : Type} [TopologicalSpace X] (place : C(X, W.W))

/-- The triangles on the boundary of the exterior: those on the sheets and those of a pattern on the
boundary of the manifold. -/
def outerFace (tri : T → C(stdSimplex ℝ (Fin 3), X)) : Γ.Cell ⊕ T → C(stdSimplex ℝ (Fin 3), W.W) :=
  Sum.elim Γ.cellFace fun t => place.comp (tri t)

variable {place} {tri : T → C(stdSimplex ℝ (Fin 3), X)} {positive : T → Bool}
  {mate : T × Fin 3 → Option (T × Fin 3)} {side : Γ.End × Bool → T × Fin 3}
  {τ : Γ.End → ℝ × ℝ → X}

/-- The gluing of the edges in the doubles and in the pattern on the boundary. -/
def innerMate (mate : T × Fin 3 → Option (T × Fin 3)) :
    (Γ.DoubleCell ⊕ T) × Fin 3 → Option ((Γ.DoubleCell ⊕ T) × Fin 3)
  | (.inl x, p) => ((wholeSegment (Γ.size_pos x.1)).glueEdge x.2 p).map
      fun y => (.inl ⟨x.1, y.1⟩, y.2)
  | (.inr t, k) => (mate (t, k)).map fun y => (.inr y.1, y.2)

/-- The other edges: the sides of the slits and of the tiles. -/
def freeEdge (side : Γ.End × Bool → T × Fin 3) :
    (Γ.Arc × Bool) × Bool ⊕ Γ.End × Bool → (Γ.DoubleCell ⊕ T) × Fin 3 :=
  Sum.elim (fun a => (.inl (Γ.slitEdge a).1, (Γ.slitEdge a).2))
    fun a => (.inr (side a).1, (side a).2)

open scoped Classical in
/-- The pairing of the sides of the slits and the tiles. -/
def swapEdge : (Γ.Arc × Bool) × Bool ⊕ Γ.End × Bool → (Γ.Arc × Bool) × Bool ⊕ Γ.End × Bool
  | .inl a => if h : a.1.1 ∈ Γ.cut then .inr ((⟨a.1.1, h⟩, a.1.2), a.2)
    else .inl ((a.1.1, !a.1.2), a.2)
  | .inr a => .inl ((a.1.1, a.1.2), a.2)

theorem swapEdge_of_notMem {a : (Γ.Arc × Bool) × Bool} (h : a.1.1 ∉ Γ.cut) :
    Γ.swapEdge (.inl a) = .inl ((a.1.1, !a.1.2), a.2) :=
  dif_neg h

theorem swapEdge_of_mem {a : (Γ.Arc × Bool) × Bool} (h : a.1.1 ∈ Γ.cut) :
    Γ.swapEdge (.inl a) = .inr ((⟨a.1.1, h⟩, a.1.2), a.2) :=
  dif_pos h

/-- The side of a slit on the half of its arc. -/
theorem doubleFace_slit {c : Fin Γ.coupons} (j : Fin (Γ.size c)) (κ b : Bool)
    (q : stdSimplex ℝ (Fin 2)) :
    Γ.doubleFace ⟨c, (j, .inl κ), b⟩ (stdSimplex.map (slitCorner κ).succAbove q) =
      Γ.half (Γ.sideArc c b j) b (1 / 2 + 4 * (squared (slitOffset κ q)).re, 1 / 2,
        -8 * (squared (slitOffset κ q)).im) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hz := Γ.doublePlace_slit j κ b q
  have hn := norm_slitOffset κ q
  rw [doubleFace_apply, Γ.sheet_of_le c b (j := j) (by
    rw [hz, add_sub_cancel_left, hn, hw]
    norm_num), hz, add_sub_cancel_left, tubeBox, hn, sub_self, zero_div, mul_zero, add_zero]

/-- A side of a slit at a cut arc goes along the tile there. -/
theorem doubleFace_slitEdge {a : (Γ.Arc × Bool) × Bool} (h : a.1.1 ∈ Γ.cut)
    (q : stdSimplex ℝ (Fin 2)) :
    Γ.doubleFace (Γ.slitEdge a).1 (stdSimplex.map (Γ.slitEdge a).2.succAbove q) =
      tileEdge (Γ.tile a.1.1 a.1.2) a.2 q := by
  refine (Γ.doubleFace_slit (Γ.foot a.1.1 a.1.2).2 a.2 a.1.2 q).trans ?_
  rw [sideArc_foot, Γ.half_middle h]
  rfl

/-- The sides of the slits at the two ends of an arc that is not cut are one. -/
theorem doubleFace_slitEdge_of_notMem {a : Γ.Arc} (h : a ∉ Γ.cut) (b κ : Bool)
    (q : stdSimplex ℝ (Fin 2)) :
    Γ.doubleFace (Γ.slitEdge ((a, b), κ)).1
        (stdSimplex.map (Γ.slitEdge ((a, b), κ)).2.succAbove q) =
      Γ.doubleFace (Γ.slitEdge ((a, !b), κ)).1
        (stdSimplex.map (Γ.slitEdge ((a, !b), κ)).2.succAbove q) := by
  refine (Γ.doubleFace_slit (Γ.foot a b).2 κ b q).trans
    (Eq.trans ?_ (Γ.doubleFace_slit (Γ.foot a (!b)).2 κ (!b) q).symm)
  rw [sideArc_foot, sideArc_foot, Γ.half_of_notMem h, Γ.half_of_notMem h]
  cases b <;> simp [Γ.arc_eq a h]

/-- Half of the boundary of a tile is in the closed tile. -/
theorem tileEdge_mem (κ : Bool) (u : stdSimplex ℝ (Fin 2)) :
    ((1 / 2 + 4 * (squared (slitOffset κ u)).re, -8 * (squared (slitOffset κ u)).im) : ℝ × ℝ) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨h₁, h₂, -⟩ := squared_mem_side (o := slitOffset κ u) fun h => by
    have := norm_slitOffset κ u
    rw [h, norm_zero] at this
    norm_num at this
  rw [abs_le] at h₁ h₂
  exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ⟨by linarith [h₂.2], by linarith [h₂.1]⟩⟩

/-- The gluing of the sheets and the pattern on the boundary. -/
abbrev OuterStep (mate : T × Fin 3 → Option (T × Fin 3)) (side : Γ.End × Bool → T × Fin 3) :
    (Γ.DoubleCell ⊕ T) × stdSimplex ℝ (Fin 3) → (Γ.DoubleCell ⊕ T) × stdSimplex ℝ (Fin 3) → Prop :=
  fun z z' => GlueStep (Γ.innerMate mate) z z' ∨ PairStep (Γ.freeEdge side) Γ.swapEdge z z'

/-- Joined points of a double are joined on the sheets. -/
theorem eqvGen_outerStep {c : Fin Γ.coupons} {d d' : (wholeSegment (Γ.size_pos c)).Cell × Bool}
    {q q' : stdSimplex ℝ (Fin 3)} (hz : (Γ.doublePlace ⟨c, d⟩ q : ℂ) = Γ.doublePlace ⟨c, d'⟩ q')
    (hb : d.2 = d'.2 ∨ couponRamp (Γ.size c) (Γ.doublePlace ⟨c, d⟩ q) = 0) :
    EqvGen (Γ.OuterStep mate side) (.inl ⟨c, d⟩, q) (.inl ⟨c, d'⟩, q') :=
  eqvGen_of_doubleTri_eq (wholeSegment (Γ.size_pos c)) (mate := Γ.innerMate mate)
    (f := fun d => .inl ⟨c, d⟩) (fun d p y h => by simp [innerMate, h]) (fun _ _ => Or.inl)
    (Γ.doubleTri_eq_of_doublePlace hz hb)

/-- A point about a slot is a point of a side of the slit and joined to it. -/
theorem exists_eqvGen_slitEdge {x : Γ.DoubleCell} {q : stdSimplex ℝ (Fin 3)}
    {j : Fin (Γ.size x.1)} (h : ‖(Γ.doublePlace x q : ℂ) - (j : ℕ)‖ = 1 / 20) : ∃ κ u,
      slitOffset κ u = (Γ.doublePlace x q : ℂ) - (j : ℕ) ∧
      Γ.doubleFace (Γ.slitEdge ((Γ.sideArc x.1 x.2.2 j, x.2.2), κ)).1
        (stdSimplex.map (slitCorner κ).succAbove u) = Γ.doubleFace x q ∧
      EqvGen (Γ.OuterStep mate side) (.inl x, q)
        (.inl (Γ.slitEdge ((Γ.sideArc x.1 x.2.2 j, x.2.2), κ)).1,
          stdSimplex.map (slitCorner κ).succAbove u) := by
  obtain ⟨κ, u, hu⟩ := exists_slitOffset_eq h
  have hz : (Γ.doublePlace x q : ℂ) = Γ.doublePlace ⟨x.1, (j, .inl κ), x.2.2⟩
      (stdSimplex.map (slitCorner κ).succAbove u) := by
    rw [doublePlace_slit, hu, add_sub_cancel]
  refine ⟨κ, u, hu, ?_, ?_⟩ <;> rw [slitEdge_sideArc]
  · exact congrArg (Γ.sheet x.1 x.2.2) (Subtype.ext hz.symm)
  · exact Γ.eqvGen_outerStep hz (Or.inl rfl)

/-- **The sheets and the pattern on the boundary make a pattern with paired free edges.** -/
theorem isPairedPattern (hplace : Injective place)
    (hrange : range place = (𝓡∂ (2 + 1)).boundary W.W)
    (hτ : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, place (τ i p) = Γ.tile i.1 i.2 p)
    (H : IsTilePattern τ (fun i => i.2) tri positive mate side) {Y : Type} [TopologicalSpace Y]
    {val : Y → W.W} (hval : Injective val) {f : Γ.DoubleCell ⊕ T → C(stdSimplex ℝ (Fin 3), Y)}
    (hl : ∀ x q, val (f (.inl x) q) = Γ.doubleFace x q)
    (hr : ∀ t q, val (f (.inr t) q) = place (tri t q)) (hf : ∀ p, ∃ i q, f i q = p) :
    IsPairedPattern f
      (Sum.elim (fun x => (wholeSegment (Γ.size_pos x.1)).cellPositive x.2) positive)
      (Γ.innerMate mate) (Γ.freeEdge side) Γ.swapEdge := by
  -- the sides of the tiles
  have hside : ∀ (i : Γ.End) (κ : Bool) (u : stdSimplex ℝ (Fin 2)),
      place (tri (side (i, κ)).1 (stdSimplex.map (side (i, κ)).2.succAbove u)) =
        tileEdge (Γ.tile i.1 i.2) κ u := fun i κ u => by
    rw [H.tri_side]
    exact hτ i _ (tileEdge_mem κ u)
  have hlift : ∀ z z' : T × stdSimplex ℝ (Fin 3), EqvGen (GlueStep mate) z z' →
      EqvGen (Γ.OuterStep mate side) (.inr z.1, z.2) (.inr z'.1, z'.2) := by
    intro z z' h
    induction h with
    | rel z z' hz =>
      obtain ⟨k, k', q, hm, h₁, h₂⟩ := hz
      exact .rel _ _ (Or.inl ⟨k, k', q, by simp [innerMate, hm], h₁, h₂⟩)
    | refl z => exact .refl _
    | symm z z' _ ih => exact ih.symm _ _
    | trans z z' z'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  have hTT : ∀ t q t' q', place (tri t q) = place (tri t' q') →
      EqvGen (Γ.OuterStep mate side) (.inr t, q) (.inr t', q') := fun t q t' q' h =>
    hlift (t, q) (t', q') (H.glued _ _ (hplace h))
  -- a point of a sheet on the boundary
  have hST : ∀ (x : Γ.DoubleCell) q (t : T) q', Γ.doubleFace x q = place (tri t q') →
      EqvGen (Γ.OuterStep mate side) (.inl x, q) (.inr t, q') := by
    intro x q t q' h
    obtain ⟨j, hj, ha⟩ := Γ.sheet_mem_boundary_iff.1
      (show Γ.sheet x.1 x.2.2 (Γ.doublePlace x q) ∈ _ from hrange ▸ ⟨_, h.symm⟩)
    obtain ⟨κ, u, -, hp, h₁⟩ := Γ.exists_eqvGen_slitEdge (mate := mate) (side := side) hj
    set a : (Γ.Arc × Bool) × Bool := ((Γ.sideArc x.1 x.2.2 j, x.2.2), κ)
    have h₂ : EqvGen (Γ.OuterStep mate side)
        (.inl (Γ.slitEdge a).1, stdSimplex.map (slitCorner κ).succAbove u)
        (.inr (side ((⟨a.1.1, ha⟩, a.1.2), a.2)).1,
          stdSimplex.map (side ((⟨a.1.1, ha⟩, a.1.2), a.2)).2.succAbove u) := by
      refine .rel _ _ (Or.inr ⟨.inl a, u, rfl, ?_⟩)
      rw [Γ.swapEdge_of_mem ha]
      rfl
    refine h₁.trans _ _ _ (h₂.trans _ _ _ (hTT _ _ _ _ ?_))
    rw [hside, ← h, ← hp]
    exact (Γ.doubleFace_slitEdge (a := a) ha u).symm
  refine ⟨fun a b h => ?_, fun a h => ?_, fun a => ?_, fun a b h => ?_, fun a => ?_, fun a => ?_,
    fun a b h q => ?_, fun a q => ?_, fun a b h => ?_, fun a => ?_, fun z z' h => ?_, hf⟩
  · rcases a with ⟨⟨c, d⟩ | t, p⟩
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [innerMate, ((wholeSegment (Γ.size_pos c)).glueEdge_symm (d' := y.1) (p' := y.2) hy).1]
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [innerMate, H.mate_symm _ _ hy]
  · rcases a with ⟨⟨c, d⟩ | t, p⟩
    · obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
      refine ((wholeSegment (Γ.size_pos c)).glueEdge_symm (d' := y.1) (p' := y.2) hy).2 ?_
      simp only [Prod.mk.injEq, Sum.inl.injEq] at e
      exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1 e.1).2) e.2
    · obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq, Sum.inr.injEq] at e
      exact H.mate_ne _ (hy.trans (congrArg some (Prod.ext e.1 e.2)))
  · rcases a with ⟨⟨c, ⟨j, k⟩, b⟩ | t, p⟩
    · refine Option.map_eq_none_iff.trans ((glueEdge_eq_none_iff _ _ _).trans ⟨?_, ?_⟩)
      · rintro ⟨κ, rfl, rfl⟩
        exact ⟨.inl ((Γ.sideArc c b j, b), κ), congrArg
          (fun y : Γ.DoubleCell × Fin 3 => ((.inl y.1, y.2) : (Γ.DoubleCell ⊕ T) × Fin 3))
          (Γ.slitEdge_sideArc j κ b)⟩
      · rintro ⟨a | a, h⟩ <;> simp only [freeEdge, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
          Sum.inl.injEq, reduceCtorEq, false_and] at h
        refine ⟨a.2, ?_, h.2.symm⟩
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h.1
        exact (congrArg (fun y : (wholeSegment _).Cell × Bool => y.1.2) (eq_of_heq h')).symm
    · refine Option.map_eq_none_iff.trans ((H.mate_eq_none _).trans ⟨?_, ?_⟩)
      · rintro ⟨a, h⟩
        exact ⟨.inr a, by simp [freeEdge, h]⟩
      · rintro ⟨a | a, h⟩ <;> simp only [freeEdge, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
          Sum.inr.injEq, reduceCtorEq, false_and] at h
        exact ⟨a, Prod.ext h.1 h.2⟩
  · rcases a with a | a <;> rcases b with b | b <;>
      simp only [freeEdge, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and] at h ⊢
    · exact Γ.slitEdge_injective (Prod.ext h.1 h.2)
    · exact H.side_injective (Prod.ext h.1 h.2)
  · rcases a with ⟨⟨a, b⟩, κ⟩ | ⟨⟨a, b⟩, κ⟩
    · by_cases ha : a ∈ Γ.cut
      · rw [Γ.swapEdge_of_mem ha]
        rfl
      · rw [Γ.swapEdge_of_notMem ha, Γ.swapEdge_of_notMem ha, Bool.not_not]
    · exact Γ.swapEdge_of_mem a.2
  · rcases a with ⟨⟨a, b⟩, κ⟩ | ⟨⟨a, b⟩, κ⟩
    · by_cases ha : a ∈ Γ.cut
      · rw [Γ.swapEdge_of_mem ha]
        simp
      · rw [Γ.swapEdge_of_notMem ha]
        simp
    · simp [swapEdge]
  · apply hval
    rcases a with ⟨⟨c, d⟩ | t, p⟩
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [hl, hl]
      exact Γ.doubleFace_eq_of_doubleTri
        ((wholeSegment (Γ.size_pos c)).doubleTri_edge [] (d' := y.1) (p' := y.2) hy q)
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [hr, hr]
      exact congrArg place (H.tri_edge _ _ hy q)
  · apply hval
    rcases a with ⟨⟨a, b⟩, κ⟩ | ⟨⟨a, b⟩, κ⟩
    · by_cases ha : a ∈ Γ.cut
      · rw [Γ.swapEdge_of_mem ha]
        exact (hl _ _).trans ((Γ.doubleFace_slitEdge (a := ((a, b), κ)) ha q).trans
          ((hside (⟨a, ha⟩, b) κ q).symm.trans (hr _ _).symm))
      · rw [Γ.swapEdge_of_notMem ha]
        exact (hl _ _).trans ((Γ.doubleFace_slitEdge_of_notMem ha b κ q).trans (hl _ _).symm)
    · exact (hr _ _).trans ((hside (a, b) κ q).trans
        ((Γ.doubleFace_slitEdge (a := ((a.1, b), κ)) a.2 q).symm.trans (hl _ _).symm))
  · rcases a with ⟨⟨c, d⟩ | t, p⟩
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa [Segment.cellPositive, beq_eq_decide] using
        ((wholeSegment (Γ.size_pos c)).glueEdge_spec (d' := y.1) (p' := y.2) hy).2
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact H.direction _ _ hy
  · rcases a with ⟨⟨a, b⟩, κ⟩ | ⟨⟨a, b⟩, κ⟩
    · by_cases ha : a ∈ Γ.cut
      · rw [Γ.swapEdge_of_mem ha]
        refine (Γ.slitEdge_direction ((a, b), κ)).trans
          (Eq.trans ?_ (congrArg not (H.direction_side (⟨a, ha⟩, b) κ)).symm)
        cases b <;> cases κ <;> rfl
      · rw [Γ.swapEdge_of_notMem ha]
        refine (Γ.slitEdge_direction ((a, b), κ)).trans
          (Eq.trans ?_ (congrArg not (Γ.slitEdge_direction ((a, !b), κ))).symm)
        cases b <;> cases κ <;> rfl
    · refine (H.direction_side (a, b) κ).trans
        (Eq.trans ?_ (congrArg not (Γ.slitEdge_direction ((a.1, b), κ))).symm)
      cases b <;> cases κ <;> rfl
  · obtain ⟨i, q⟩ := z
    obtain ⟨i', q'⟩ := z'
    have h := congrArg val h
    rcases i with x | t <;> rcases i' with x' | t' <;> simp only [hl, hr] at h
    · obtain ⟨c, d⟩ := x
      obtain ⟨c', d'⟩ := x'
      rcases Γ.sheet_eq_sheet h with ⟨rfl, hz, hb⟩ | ⟨j, j', hn, ho, hbb, ha, hcut⟩
      · exact Γ.eqvGen_outerStep hz hb
      change Fin (Γ.size c) at j
      change Fin (Γ.size c') at j'
      change d'.2 = !d.2 at hbb
      change Γ.sideArc c d.2 j = Γ.sideArc c' d'.2 j' at ha
      change (Γ.doublePlace ⟨c, d⟩ q : ℂ) - (j : ℕ) = Γ.doublePlace ⟨c', d'⟩ q' - (j' : ℕ) at ho
      obtain ⟨κ, u, hu, -, h₁⟩ := Γ.exists_eqvGen_slitEdge (x := ⟨c, d⟩) (mate := mate)
        (side := side) hn
      have h₂ : EqvGen (Γ.OuterStep mate side)
          (.inl (⟨c', (j', .inl κ), d'.2⟩ : Γ.DoubleCell),
            stdSimplex.map (slitCorner κ).succAbove u) (.inl ⟨c', d'⟩, q') :=
        Γ.eqvGen_outerStep (by rw [doublePlace_slit, hu, ho, add_sub_cancel]) (Or.inl rfl)
      refine h₁.trans _ _ _ (EqvGen.trans _ _ _ (.rel _ _ (Or.inr
        ⟨.inl ((Γ.sideArc c d.2 j, d.2), κ), u, rfl, ?_⟩)) h₂)
      rw [Γ.swapEdge_of_notMem hcut, ha, ← hbb]
      exact congrArg (fun y : Γ.DoubleCell × Fin 3 =>
        ((.inl y.1, stdSimplex.map y.2.succAbove u) : (Γ.DoubleCell ⊕ T) × stdSimplex ℝ (Fin 3)))
        (Γ.slitEdge_sideArc j' κ d'.2).symm
    · exact hST x q t' q' h
    · exact (hST x' q' t q h.symm).symm _ _
    · exact hTT t q t' q' h

/-- The numbering of the triangles by slots and kinds as one by those of the doubles. -/
def cellEquiv : Γ.Cell ≃ Γ.DoubleCell :=
  Equiv.sigmaCongrRight fun _ =>
    (Equiv.prodComm _ _).trans (((Equiv.refl _).prodCongr cellKind).prodCongr (Equiv.refl _))

theorem doubleFace_cellEquiv (x : Γ.Cell) : Γ.doubleFace (Γ.cellEquiv x) = Γ.cellFace x :=
  congrArg (fun i => (Γ.sheet x.1 x.2.1).comp (stdFace (Γ.size_pos x.1) i))
    (cellStd_cellKind (Γ.size_pos x.1) x.2.2.1 x.2.2.2)

/-- **The triangles make a closed pattern**, in any numbering. -/
theorem exists_isClosedPattern (hplace : Injective place)
    (hrange : range place = (𝓡∂ (2 + 1)).boundary W.W)
    (hτ : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, place (τ i p) = Γ.tile i.1 i.2 p)
    (H : IsTilePattern τ (fun i => i.2) tri positive mate side) {Y : Type} [TopologicalSpace Y]
    {val : Y → W.W} (hval : Injective val) {f : Γ.Cell ⊕ T → C(stdSimplex ℝ (Fin 3), Y)}
    (hf : ∀ i q, val (f i q) = Γ.outerFace place tri i q) (hsurj : ∀ p, ∃ i q, f i q = p) {n : ℕ}
    (e : Fin n ≃ Γ.Cell ⊕ T) :
    ∃ positive mate, FieldTheoryResults.DeltaSurface.IsClosedPattern (fun i => f (e i)) positive mate := by
  let E : Γ.Cell ⊕ T ≃ Γ.DoubleCell ⊕ T := Γ.cellEquiv.sumCongr (Equiv.refl T)
  have := (Γ.isPairedPattern hplace hrange hτ H hval (f := fun i => f (E.symm i))
    (fun x q => ?_) (fun t q => hf _ q) fun p => ?_).exists_isClosedPattern (e.trans E)
  · simpa using this
  · refine (hf _ q).trans ?_
    show Γ.cellFace (Γ.cellEquiv.symm x) q = _
    rw [← doubleFace_cellEquiv, Equiv.apply_symm_apply]
  · obtain ⟨i, q, h⟩ := hsurj p
    exact ⟨E i, q, by rwa [Equiv.symm_apply_apply]⟩

/-- The inner points of the body on the boundary of the manifold are those of the open tiles. -/
theorem mem_interior_body_iff {x : W.W} (hx : x ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    x ∈ interior Γ.body ↔ ∃ i : Γ.End, x ∈ Γ.tile i.1 i.2 '' Ioo 0 1 ×ˢ Ioo (-1) 1 := by
  have key : ∀ (a : Γ.Arc) (e : Bool) (p : ℝ × ℝ × ℝ), p ∈ box → Γ.arc a e p = x →
      (x ∈ interior Γ.body ↔ p ∉ HQFTExterior.arcOuter) := by
    rintro a e p hp rfl
    refine Γ.arc_mem_interior_iff a e hp ?_
    rintro c ⟨q, hq, h⟩
    exact Γ.coupon_notMem_boundary c hq (h ▸ hx)
  constructor
  · intro h
    rcases interior_subset h with h' | h'
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h'
      exact absurd hx (Γ.coupon_notMem_boundary c hq)
    · obtain ⟨a, e, p, hp, rfl⟩ := mem_iUnion₂.1 h'
      obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
      obtain ⟨i, ⟨ha, rfl⟩, hi⟩ :=
        (D.mem_boundary p ⟨D.box_subset hp, box_subset_within _ hp⟩).1 hx
      have hout := (key a i p hp rfl).1 h
      simp only [HQFTExterior.arcOuter, mem_ofPred_eq, hp, true_and, not_or] at hout
      obtain ⟨hx₀, hx₁, hz₀, hz₁⟩ := hout
      refine ⟨(⟨a, ha⟩, i), (p.1, p.2.2), ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hx₀),
        lt_of_le_of_ne hp.1.2 hx₁⟩, ⟨lt_of_le_of_ne hp.2.2.1 (Ne.symm hz₀),
        lt_of_le_of_ne hp.2.2.2 hz₁⟩⟩, ?_⟩
      rw [tile, ← hi]
  · rintro ⟨⟨⟨a, ha⟩, e⟩, ⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    refine (key a e (s, RibbonGraphB.level e, z) ⟨Ioo_subset_Icc_self hs, by
      cases e <;> simp [RibbonGraphB.level], Ioo_subset_Icc_self hz⟩ rfl).2 ?_
    rintro ⟨-, h | h | h | h⟩
    exacts [hs.1.ne' h, hs.2.ne h, hz.1.ne' h, hz.2.ne h]

/-- **The triangles cover the boundary of the exterior.** -/
theorem iUnion_range_outerFace (hplace : Injective place)
    (hrange : range place = (𝓡∂ (2 + 1)).boundary W.W)
    (hτ : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, place (τ i p) = Γ.tile i.1 i.2 p)
    (htri : ⋃ t, range (tri t) = (⋃ i, τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1)ᶜ) :
    ⋃ i, range (Γ.outerFace place tri i) =
      {x | x ∈ Γ.exterior ∧ (x ∈ Γ.body ∨ x ∈ (𝓡∂ (2 + 1)).boundary W.W)} := by
  have h₁ : ⋃ x, range (Γ.cellFace x) = Γ.body ∩ Γ.exterior := by
    rw [← iUnion_range_sheet]
    refine Subset.antisymm (iUnion_subset fun x => ?_) (iUnion₂_subset fun c b => ?_)
    · rintro _ ⟨q, rfl⟩
      exact mem_iUnion₂.2 ⟨x.1, x.2.1, mem_range_self _⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨i, q, hq⟩ := exists_stdFace_eq (Γ.size_pos c) z.2
      obtain ⟨j, m, rfl⟩ := exists_cellTriangle_eq i
      exact mem_iUnion.2 ⟨⟨c, b, j, m⟩, q, congrArg (Γ.sheet c b) (Subtype.ext hq)⟩
  have h₂ : ⋃ t, range (place.comp (tri t)) = (𝓡∂ (2 + 1)).boundary W.W ∩ Γ.exterior := by
    have : ⋃ t, range (place.comp (tri t)) = place '' ⋃ t, range (tri t) := by
      simp only [image_iUnion, ← range_comp]
      rfl
    rw [this, htri, ← hrange]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_range_self y, fun h => hy ?_⟩
      obtain ⟨i, p, hp, h⟩ := (Γ.mem_interior_body_iff (hrange ▸ mem_range_self y)).1 h
      refine mem_iUnion.2 ⟨i, p, hp, hplace (Eq.trans (hτ i p ?_) h)⟩
      exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp
    · rintro ⟨⟨y, rfl⟩, hy⟩
      refine ⟨y, fun h => hy ?_, rfl⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      refine (Γ.mem_interior_body_iff (hrange ▸ mem_range_self _)).2 ⟨i, p, hp, (hτ i p ?_).symm⟩
      exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp
  have : ⋃ i, range (Γ.outerFace place tri i) =
      (⋃ x, range (Γ.cellFace x)) ∪ ⋃ t, range (place.comp (tri t)) := by
    rw [iUnion_sum]
    rfl
  rw [this, h₁, h₂]
  ext x
  constructor
  · rintro (h | h)
    exacts [⟨h.2, Or.inl h.1⟩, ⟨h.2, Or.inr h.1⟩]
  · rintro ⟨h, h' | h'⟩
    exacts [Or.inl ⟨h', h⟩, Or.inr ⟨h', h⟩]

end CutGraph

end FurtherTheorems.GraphHQFT

end
