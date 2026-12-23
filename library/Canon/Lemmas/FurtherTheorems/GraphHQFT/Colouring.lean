/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.CutGraph

/-!
# Coloured graphs with cut arcs

An uncut arc of an upright graph with cut arcs is one strand, a cut arc consists of two, and each
strand has a colour of its own.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.support`: the points of the graph, without its thickening.
* `FurtherTheorems.GraphHQFT.CutGraph.Strand`, `CutGraph.strand`: the strands.
* `FurtherTheorems.GraphHQFT.CutGraph.Colouring`: colourings given by a system of tracks.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.coupon_notMem`, `arc_notMem`: the points above and below the
  graph are off the graph.
-/

open Set CategoryTheory TensorCat DefectTQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box portPlace LiesAlong meridianLoop)

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- The points of the graph: the coupons and the arcs, without their thickening. -/
def support : Set W.W :=
  (⋃ c, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) ∪
    ⋃ a, ⋃ e, Γ.arc a e '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

/-- A strand: an uncut arc, or one of the two parts of a cut arc, the one with its start (`false`)
or the one with its end (`true`). -/
abbrev Strand : Type :=
  {r : Γ.Arc × Bool // r.2 = true → r.1 ∈ Γ.cut}

open scoped Classical in
/-- The strand with the start (`false`) or with the end (`true`) of an arc. -/
def strand (a : Γ.Arc) (e : Bool) : Γ.Strand :=
  if h : a ∈ Γ.cut then ⟨(a, e), fun _ => h⟩ else ⟨(a, false), fun h => (Bool.false_ne_true h).elim⟩

/-- The thickened strand. -/
def thick (r : Γ.Strand) : ℝ × ℝ × ℝ → W.W :=
  Γ.arc r.1.1 r.1.2

theorem thick_strand (a : Γ.Arc) (e : Bool) : Γ.thick (Γ.strand a e) = Γ.arc a e := by
  rw [strand, thick]
  split_ifs with h
  · rfl
  · cases e
    exacts [rfl, Γ.arc_eq a h]

/-- The end of an arc on a coupon is a piece of the coupon, at the same height. -/
theorem height_eq {a : Γ.Arc} {e : Bool} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : Γ.arc a e p = Γ.coupon c q) : p.2.2 = q.2.2 := by
  have port : ∀ {n : ℕ} (i : Fin n) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → portPlace n i s ∈ Icc (0 : ℝ) 1 :=
    FurtherTheory.GraphHQFT.RibbonGraph.portPlace_mem
  have arc : ∀ b, (a ∈ Γ.cut → e = b) → Γ.arc a e = Γ.arc a b := fun b hb => by
    by_cases ha : a ∈ Γ.cut
    · rw [hb ha]
    · cases e <;> cases b <;> simp [Γ.arc_eq a ha]
  obtain ⟨s, t, z⟩ := p
  rcases Γ.arc_coupon a e c _ hp q hq h with ⟨rfl : t = 1, rfl, he⟩ | ⟨rfl : t = 0, rfl, he⟩
  · obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
    have H := H s hp.1 z hp.2.2 0 (by simpa using hδ)
    rw [add_zero, mul_zero, ← arc _ he, h] at H
    exact (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) ((Γ.isThick_coupon a.1).injOn_box hq
      (show (_, (0 : ℝ), z) ∈ box from ⟨port a.2 hp.1, by norm_num, hp.2.2⟩) H)).symm
  · obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
    have H := H s hp.1 z hp.2.2 0 (by simpa using hδ)
    rw [mul_zero, add_zero, ← arc _ he, h] at H
    exact (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) ((Γ.isThick_coupon (Γ.perm a).1).injOn_box hq
      (show (_, (1 : ℝ), z) ∈ box from ⟨port (Γ.perm a).2 hp.1, by norm_num, hp.2.2⟩) H)).symm

/-- A point of a thickened coupon off the square is off the graph. -/
theorem coupon_notMem (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hz : p.2.2 ≠ 0) :
    Γ.coupon c p ∈ Γ.supportᶜ := by
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c', ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := h
    have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    by_cases hc : c' = c
    · subst hc
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
        ((Γ.isThick_coupon c').injOn_box hq hp e)).symm
    · exact (Γ.coupon_disjoint c' c hc).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) e
  · obtain ⟨a, b, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h
    exact hz (Γ.height_eq ⟨by norm_num, ht, by norm_num⟩ hp e).symm

/-- A point of a thickened arc above or below the middle line is off the graph. -/
theorem arc_notMem (a : Γ.Arc) (b : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hz : p.2.2 ≠ 0) :
    Γ.arc a b p ∈ Γ.supportᶜ := by
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := h
    exact hz (Γ.height_eq hp ⟨hs, ht, by norm_num⟩ e.symm)
  · obtain ⟨a', b', ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    have hm := mem_image_of_mem (Γ.arc a' b') hq
    by_cases ha : a' = a
    · subst ha
      have hb : Γ.arc a' b' = Γ.arc a' b := by
        by_cases h : a' ∈ Γ.cut
        · have h' := Γ.cut_disjoint a' h
          cases b <;> cases b'
          exacts [rfl, (h'.ne_of_mem (mem_image_of_mem _ hp) hm e.symm).elim,
            (h'.ne_of_mem hm (mem_image_of_mem _ hp) e).elim, rfl]
        · cases b <;> cases b' <;> simp [Γ.arc_eq a' h]
      rw [hb] at e
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
        ((Γ.isThick_arc a' b).injOn_box hq hp e)).symm
    · exact (Γ.arc_disjoint a' a b' b ha).ne_of_mem hm (mem_image_of_mem _ hp) e

/-- The base point of the tracks of a coupon: the centre of its parallel copy. -/
def couponBase (c : Fin Γ.coupons) : ↥Γ.supportᶜ :=
  ⟨Γ.coupon c (1 / 2, 1 / 2, 1), Γ.coupon_notMem c
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩ one_ne_zero⟩

/-- The base point of the tracks of a strand: the start of its parallel copy. -/
def strandBase (r : Γ.Strand) : ↥Γ.supportᶜ :=
  ⟨Γ.thick r (1 / 2, 1, 1), Γ.arc_notMem r.1.1 r.1.2
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩ one_ne_zero⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A colouring of the graph with cut arcs `Γ` with the map `g` on its complement, given by systems
of tracks in the target: the form of `FieldTheoryResults.SurgeryHQFT.Colouring` with strands in place of arcs.
The colour of a strand has the degree of the meridian along its track, and the morphism of a coupon
runs between the products of the colours of its inputs and of its outputs, moved by the elements
`inElem c i`, `outElem c j` that the tracks differ by. -/
structure Colouring (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    (g : C(↥Γ.supportᶜ, X)) where
  /-- The track of a strand, in the target. -/
  strandTrack : ∀ r, Path x (g (Γ.strandBase r))
  /-- The track of a coupon, in the target. -/
  couponTrack : ∀ c, Path x (g (Γ.couponBase c))
  /-- The degree of a strand along its track. -/
  degree : Γ.Strand → G
  degree_eq : ∀ r, ∃ (y : X) (p : Path (g (Γ.strandBase r)) y) (l : Path y y),
    LiesAlong g (fun s => Γ.thick r (1 / 2, 1 - s / 2, 1)) p ∧
    LiesAlong g (fun s => Γ.thick r (meridianLoop s)) l ∧
    φ (FundamentalGroup.Concat.mk
      (((strandTrack r).trans ((p.trans l).trans p.symm)).trans (strandTrack r).symm)) = degree r
  /-- The colour of a strand along its track. -/
  colour : Γ.Strand → C
  colour_mem : ∀ r, S.grading.component (degree r) (colour r)
  /-- The element from the track of a coupon to that of the strand starting at an input. -/
  inElem : ∀ c, Fin (Γ.size c) → G
  inElem_eq : ∀ c i,
    ∃ p : Path (g (Γ.couponBase c)) (g (Γ.strandBase (Γ.strand ⟨c, i⟩ false))),
    LiesAlong g (fun s => Γ.coupon c
      ((1 - s) / 2 + s * portPlace (Γ.size c) i (1 / 2), (1 - s) / 2, 1)) p ∧
    φ (FundamentalGroup.Concat.mk
      (((couponTrack c).trans p).trans (strandTrack (Γ.strand ⟨c, i⟩ false)).symm)) = inElem c i
  /-- The element from the track of a coupon to that of the strand ending at an output. -/
  outElem : ∀ c, Fin (Γ.size c) → G
  outElem_eq : ∀ c j, ∃ (y : X) (p : Path (g (Γ.couponBase c)) y)
    (q : Path y (g (Γ.strandBase (Γ.strand (Γ.perm.symm ⟨c, j⟩) true)))),
    LiesAlong g (fun s => Γ.coupon c
      ((1 - s) / 2 + s * portPlace (Γ.size c) j (1 / 2), (1 + s) / 2, 1)) p ∧
    LiesAlong g (fun s => Γ.thick (Γ.strand (Γ.perm.symm ⟨c, j⟩) true) (1 / 2, s, 1)) q ∧
    φ (FundamentalGroup.Concat.mk (((couponTrack c).trans (p.trans q)).trans
      (strandTrack (Γ.strand (Γ.perm.symm ⟨c, j⟩) true)).symm)) = outElem c j
  /-- The morphism of a coupon along its track. -/
  hom : ∀ c, rowObj S colour (List.ofFn fun i => (inElem c i, Γ.strand ⟨c, i⟩ false)) ⟶
    rowObj S colour (List.ofFn fun j => (outElem c j, Γ.strand (Γ.perm.symm ⟨c, j⟩) true))

namespace Colouring

variable {Γ} {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(↥Γ.supportᶜ, X)} (u : Γ.Colouring S φ g)

/-- The labels of the inputs of a coupon. -/
def inputs (c : Fin Γ.coupons) : List (G × Γ.Strand) :=
  List.ofFn fun i => (u.inElem c i, Γ.strand ⟨c, i⟩ false)

/-- The labels of the outputs of a coupon. -/
def outputs (c : Fin Γ.coupons) : List (G × Γ.Strand) :=
  List.ofFn fun j => (u.outElem c j, Γ.strand (Γ.perm.symm ⟨c, j⟩) true)

end Colouring

end CutGraph

end FurtherTheorems.GraphHQFT

end
