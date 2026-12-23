/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Tracks

/-!
# Gluing graphs along a coloured surface

A coloured graph with cut arcs between the surfaces `M` and `L` is glued from one between `M` and
`N` and one between `N` and `L`.  Its arcs across `N` are those that end in the marked points of
`N`.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism.Gluing`: a coloured graph between surfaces is glued from two.
* `FurtherTheorems.GraphHQFT.CutBordism.Gluing.seam`: the arc through a marked point of `N`.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.Gluing.bijective_seam`: the uncut arcs are those of both parts
  and those across `N`.
-/

open Set Function CategoryTheory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}

/-- Marked points with a common point of their tiles are equal. -/
theorem eq_of_markTile_eq {i j : Marks M N} {q q' : ℝ × ℝ} (hq : q ∈ unitTile) (hq' : q' ∈ unitTile)
    (h : markTile i q = markTile j q') : i = j := by
  rcases i with a | a <;> rcases j with b | b
  · refine congrArg Sum.inl (by_contra fun hab => ?_)
    exact (M.tile_disjoint a b hab).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hq')
      (Sum.inl.inj h)
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · refine congrArg Sum.inr (by_contra fun hab => ?_)
    exact (N.tile_disjoint a b hab).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hq')
      (Sum.inr.inj h)

namespace CutBordism

/-- The colour of a cut strand is isomorphic to that of its marked point `i`. -/
def isoAt (B : CutBordism M N) (r : B.graph.Strand) {h : r.1.1 ∈ B.graph.cut} {i : Marks M N}
    (hi : B.mark (⟨r.1.1, h⟩, r.1.2) = i) : B.colouring.colour r ≅ markColour i :=
  B.colourIso r h ≪≫ eqToIso (congrArg markColour hi)

/-- **A coloured graph between surfaces is glued from two** along the surface `N`. -/
structure Gluing (B₀ : CutBordism M N) (B₁ : CutBordism N L) (B : CutBordism M L) extends
    ColouredCutGraph.Gluing B₀.toColouredCutGraph B₁.toColouredCutGraph B.toColouredCutGraph where
  left_inl : ∀ m, left.map (B₀.place (.inl m)) = B.place (.inl m)
  right_inr : ∀ l, right.map (B₁.place (.inr l)) = B.place (.inr l)
  left_inr : ∀ n, left.map (B₀.place (.inr n)) = right.map (B₁.place (.inl n))
  tracksLeft : left.TracksAgree (fun _ => toGluing.left_notMem)
    (fun v => toGluing.map_left v _ rfl) B₀.colouring B.colouring
  tracksRight : right.TracksAgree (fun _ => toGluing.right_notMem)
    (fun v => toGluing.map_right v _ rfl) B₁.colouring B.colouring
  /-- The colours at the marked points of the incoming surface. -/
  colour_inl : ∀ r {h h' a} (hr : B₀.mark (⟨r.1.1, h⟩, r.1.2) = .inl a)
    (hs : B.mark (⟨(left.strand r).1.1, h'⟩, (left.strand r).1.2) = .inl a),
      isoLeft.iso r ≪≫ B.isoAt _ hs = B₀.isoAt r hr
  /-- The colours at the marked points of the outgoing surface. -/
  colour_inr : ∀ r {h h' a} (hr : B₁.mark (⟨r.1.1, h⟩, r.1.2) = .inr a)
    (hs : B.mark (⟨(right.strand r).1.1, h'⟩, (right.strand r).1.2) = .inr a),
      isoRight.iso r ≪≫ B.isoAt _ hs = B₁.isoAt r hr
  /-- The colours at the marked points of the surface between. -/
  colour_seam : ∀ r r' {h h' a} (hr : B₀.mark (⟨r.1.1, h⟩, r.1.2) = .inr a)
    (hr' : B₁.mark (⟨r'.1.1, h'⟩, r'.1.2) = .inl a) (e : left.strand r = right.strand r'),
      (B₀.isoAt r hr).symm ≪≫ isoLeft.iso r ≪≫ eqToIso (congrArg B.colouring.colour e) =
        (B₁.isoAt r' hr').symm ≪≫ isoRight.iso r'

theorem mark_eq {B : CutBordism M N} {i : B.graph.cut × Bool} {j : Marks M N} {q : ℝ × ℝ}
    (hq : q ∈ unitTile) (h : B.graph.tile i.1 i.2 q = B.place (markTile j q)) : B.mark i = j :=
  eq_of_markTile_eq hq hq (B.injective_place ((B.tile_eq i q hq).trans h))

theorem mem_boundary (B : CutBordism M N) (i) : B.place i ∈ (𝓡∂ (2 + 1)).boundary B.space.W :=
  B.range_place ▸ mem_range_self i

namespace Gluing

variable {B₀ : CutBordism M N} {B₁ : CutBordism N L} {B : CutBordism M L} (g : Gluing B₀ B₁ B)

/-- The middle of a tile. -/
theorem middle_mem : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile :=
  ⟨by norm_num, by norm_num⟩

include g in
/-- **The ends on the incoming surface.** -/
theorem exists_mark_inl {a e} {ha : a ∈ B₀.graph.cut} {m} (h : B₀.mark (⟨a, ha⟩, e) = .inl m) :
    ∃ h' : g.left.arc a e ∈ B.graph.cut, B.mark (⟨g.left.arc a e, h'⟩, e) = .inl m := by
  have ht : ∀ q ∈ unitTile, g.left.map (B₀.graph.tile a e q) = B.place (.inl (M.tile m q)) :=
    fun q hq => by rw [← B₀.tile_eq (⟨a, ha⟩, e) q hq, h]; exact g.left_inl _
  by_cases h' : g.left.arc a e ∈ B.graph.cut
  · exact ⟨h', mark_eq middle_mem ((g.left.map_tile a e h' _ middle_mem.1 _
      middle_mem.2).symm.trans (ht _ middle_mem))⟩
  · obtain ⟨a', -, -, H⟩ := g.isGlued.goesOn a ha e h'
    refine ((g.isGlued.mem_boundary _ _ (H _ middle_mem.1 _ middle_mem.2).symm).2.2 ?_).elim
    rw [ht _ middle_mem]
    exact B.mem_boundary _

include g in
/-- **The ends on the outgoing surface.** -/
theorem exists_mark_inr {a e} {ha : a ∈ B₁.graph.cut} {l} (h : B₁.mark (⟨a, ha⟩, e) = .inr l) :
    ∃ h' : g.right.arc a e ∈ B.graph.cut, B.mark (⟨g.right.arc a e, h'⟩, e) = .inr l := by
  have ht : ∀ q ∈ unitTile, g.right.map (B₁.graph.tile a e q) = B.place (.inr (L.tile l q)) :=
    fun q hq => by rw [← B₁.tile_eq (⟨a, ha⟩, e) q hq, h]; exact g.right_inr _
  by_cases h' : g.right.arc a e ∈ B.graph.cut
  · exact ⟨h', mark_eq middle_mem ((g.right.map_tile a e h' _ middle_mem.1 _
      middle_mem.2).symm.trans (ht _ middle_mem))⟩
  · obtain ⟨a', -, -, H⟩ := g.isGlued.goesOn' a ha e h'
    refine ((g.isGlued.mem_boundary _ _ (H _ middle_mem.1 _ middle_mem.2)).2.2 ?_).elim
    rw [H _ middle_mem.1 _ middle_mem.2, ht _ middle_mem]
    exact B.mem_boundary _

include g in
theorem exists_strand_inl {r : B₀.graph.Strand} {hr : r.1.1 ∈ B₀.graph.cut} {m}
    (h : B₀.mark (⟨r.1.1, hr⟩, r.1.2) = .inl m) : ∃ h' : (g.left.strand r).1.1 ∈ B.graph.cut,
      B.mark (⟨(g.left.strand r).1.1, h'⟩, (g.left.strand r).1.2) = .inl m := by
  obtain ⟨h', e⟩ := g.exists_mark_inl h
  have key : (g.left.strand r).1 = (g.left.arc r.1.1 r.1.2, r.1.2) := by
    rw [CutGraph.Part.strand, CutGraph.strand, dif_pos h']
  rw [key]
  exact ⟨h', e⟩

include g in
theorem exists_strand_inr {r : B₁.graph.Strand} {hr : r.1.1 ∈ B₁.graph.cut} {l}
    (h : B₁.mark (⟨r.1.1, hr⟩, r.1.2) = .inr l) : ∃ h' : (g.right.strand r).1.1 ∈ B.graph.cut,
      B.mark (⟨(g.right.strand r).1.1, h'⟩, (g.right.strand r).1.2) = .inr l := by
  obtain ⟨h', e⟩ := g.exists_mark_inr h
  have key : (g.right.strand r).1 = (g.right.arc r.1.1 r.1.2, r.1.2) := by
    rw [CutGraph.Part.strand, CutGraph.strand, dif_pos h']
  rw [key]
  exact ⟨h', e⟩

include g in
/-- **The ends of the first graph on the surface between** go on in the second. -/
theorem exists_right {a e} {ha : a ∈ B₀.graph.cut} {n} (h : B₀.mark (⟨a, ha⟩, e) = .inr n) :
    g.left.arc a e ∉ B.graph.cut ∧ ∃ (a' : B₁.graph.Arc) (ha' : a' ∈ B₁.graph.cut),
      g.right.arc a' (!e) = g.left.arc a e ∧ B₁.mark (⟨a', ha'⟩, !e) = .inl n := by
  have ht : ∀ q ∈ unitTile, g.left.map (B₀.graph.tile a e q) =
      g.right.map (B₁.place (.inl (N.tile n q))) :=
    fun q hq => by rw [← B₀.tile_eq (⟨a, ha⟩, e) q hq, h]; exact g.left_inr _
  have h' : g.left.arc a e ∉ B.graph.cut := fun h' => by
    refine (g.isGlued.mem_boundary _ _ (ht _ middle_mem)).2.2 ?_
    rw [g.left.map_tile a e h' _ middle_mem.1 _ middle_mem.2, ← B.tile_eq (⟨_, h'⟩, e) _ middle_mem]
    exact B.mem_boundary _
  obtain ⟨a', ha', he, H⟩ := g.isGlued.goesOn a ha e h'
  exact ⟨h', a', ha', he, mark_eq middle_mem (g.right.injective_map
    ((H _ middle_mem.1 _ middle_mem.2).trans (ht _ middle_mem)))⟩

include g in
/-- **The ends of the second graph on the surface between** go on in the first. -/
theorem exists_left {a e} {ha : a ∈ B₁.graph.cut} {n} (h : B₁.mark (⟨a, ha⟩, e) = .inl n) :
    ∃ (a' : B₀.graph.Arc) (ha' : a' ∈ B₀.graph.cut),
      g.left.arc a' (!e) = g.right.arc a e ∧ B₀.mark (⟨a', ha'⟩, !e) = .inr n := by
  have ht : ∀ q ∈ unitTile, g.right.map (B₁.graph.tile a e q) =
      g.left.map (B₀.place (.inr (N.tile n q))) :=
    fun q hq => by rw [← B₁.tile_eq (⟨a, ha⟩, e) q hq, h]; exact (g.left_inr _).symm
  have h' : g.right.arc a e ∉ B.graph.cut := fun h' => by
    refine (g.isGlued.mem_boundary _ _ (ht _ middle_mem).symm).2.2 ?_
    rw [← ht _ middle_mem, g.right.map_tile a e h' _ middle_mem.1 _ middle_mem.2,
      ← B.tile_eq (⟨_, h'⟩, e) _ middle_mem]
    exact B.mem_boundary _
  obtain ⟨a', ha', he, H⟩ := g.isGlued.goesOn' a ha e h'
  exact ⟨a', ha', he, mark_eq middle_mem (g.left.injective_map
    ((H _ middle_mem.1 _ middle_mem.2).trans (ht _ middle_mem)))⟩

include g in
/-- The parts meet in the surface between. -/
theorem exists_eq_place {v v'} (h : g.left.map v = g.right.map v') :
    ∃ n, v = B₀.place (.inr n) ∧ v' = B₁.place (.inl n) := by
  obtain ⟨hv, -, hb⟩ := g.isGlued.mem_boundary _ _ h
  obtain ⟨m | n, rfl⟩ := B₀.range_place.ge hv
  · exact (hb (g.left_inl m ▸ B.mem_boundary _)).elim
  · exact ⟨n, rfl, g.right.injective_map (h.symm.trans (g.left_inr n))⟩

variable (B₀) in
/-- The strand of the first graph that ends in a marked point of the surface between. -/
def endStrand (n : Fin N.marks) : B₀.graph.Strand :=
  ⟨((B₀.mark.symm (.inr n)).1, (B₀.mark.symm (.inr n)).2), fun _ => (B₀.mark.symm (.inr n)).1.2⟩

theorem endStrand_mem (n : Fin N.marks) : (endStrand B₀ n).1.1 ∈ B₀.graph.cut :=
  (B₀.mark.symm (.inr n)).1.2

theorem mark_endStrand (n : Fin N.marks) :
    B₀.mark (⟨(endStrand B₀ n).1.1, endStrand_mem n⟩, (endStrand B₀ n).1.2) = .inr n :=
  B₀.mark.apply_symm_apply (.inr n)

theorem eq_endStrand {r : B₀.graph.Strand} {hr : r.1.1 ∈ B₀.graph.cut} {n}
    (h : B₀.mark (⟨r.1.1, hr⟩, r.1.2) = .inr n) : r = endStrand B₀ n := by
  have e := B₀.mark.injective (h.trans (mark_endStrand n).symm)
  exact Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2) e))

include g in
theorem right_strand {r : B₁.graph.Strand} {hr : r.1.1 ∈ B₁.graph.cut} {n}
    (h : B₁.mark (⟨r.1.1, hr⟩, r.1.2) = .inl n) :
    g.right.strand r = g.left.strand (endStrand B₀ n) := by
  obtain ⟨hc, a, ha, he, hm⟩ := g.exists_right (mark_endStrand (B₀ := B₀) n)
  have e := B₁.mark.injective (h.trans hm.symm)
  have e₁ : r.1.1 = a := congrArg (·.1.1) e
  have e₂ : r.1.2 = !(endStrand B₀ n).1.2 := congrArg (·.2) e
  rw [CutGraph.Part.strand, CutGraph.Part.strand, e₁, e₂, he, CutGraph.strand, CutGraph.strand,
    dif_neg hc, dif_neg hc]

/-- **The arc through a marked point** of the surface between. -/
def seam (n : Fin N.marks) : {r : B.graph.Strand // r.1.1 ∉ B.graph.cut} :=
  ⟨g.left.strand (endStrand B₀ n), by
    rw [CutGraph.Part.strand, B.graph.strand_fst]
    exact (g.exists_right (mark_endStrand n)).1⟩

theorem seam_fst (n : Fin N.marks) :
    (g.seam n).1.1.1 = g.left.arc (endStrand B₀ n).1.1 (endStrand B₀ n).1.2 :=
  B.graph.strand_fst _ _

/-- **The uncut arcs** are those of both parts and those through the surface between. -/
theorem bijective_seam : Bijective (Sum.elim (Sum.elim g.left.whole g.right.whole) g.seam) := by
  have hext : ∀ {V : HQFT.Cobordism.{0} 2} {Γ : CutGraph V}
      {r r' : {r : Γ.Strand // r.1.1 ∉ Γ.cut}}, r.1.1.1 = r'.1.1.1 → r = r' := by
    rintro V Γ ⟨⟨⟨a, e⟩, h⟩, ha⟩ ⟨⟨⟨a', e'⟩, h'⟩, ha'⟩ (rfl : a = a')
    obtain rfl : e = false := by simpa using mt h ha
    obtain rfl : e' = false := by simpa using mt h' ha
    rfl
  have hw : ∀ {V : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} (F : Γ.Part B.graph)
      (r : {r : Γ.Strand // r.1.1 ∉ Γ.cut}) (e : Bool), (F.whole r).1.1.1 = F.arc r.1.1.1 e :=
    fun F r e => (B.graph.strand_fst _ _).trans ((F.arc_of_notMem r.2 _).trans
      (F.arc_of_notMem r.2 e).symm)
  have hG := g.isGlued
  refine ⟨(Injective.sumElim (fun r r' h => ?_) (fun r r' h => ?_) fun r r' h => ?_).sumElim
    (fun n n' h => ?_) ?_, fun r => ?_⟩
  · exact hext (hG.injective_arc false ((hw _ r _).symm.trans
      ((congrArg (·.1.1.1) h).trans (hw _ r' _))))
  · exact hext (hG.symm.injective_arc false ((hw _ r _).symm.trans
      ((congrArg (·.1.1.1) h).trans (hw _ r' _))))
  · exact hG.arc_ne _ _ false ((hw _ r _).symm.trans ((congrArg (·.1.1.1) h).trans (hw _ r' _)))
  · have e := (g.seam_fst n).symm.trans ((congrArg (·.1.1.1) h).trans (g.seam_fst n'))
    have key : (endStrand B₀ n').1.2 = (endStrand B₀ n).1.2 := by
      by_contra hne
      obtain ⟨-, b, -, hb, -⟩ := g.exists_right (mark_endStrand (B₀ := B₀) n)
      rw [Bool.eq_not_iff.2 hne] at e
      exact hG.arc_ne _ b _ (e.symm.trans hb.symm)
    rw [key] at e
    have h' : endStrand B₀ n = endStrand B₀ n' :=
      Subtype.ext (Prod.ext (hG.injective_arc _ e) key.symm)
    have hm := mark_endStrand (B₀ := B₀) n
    simp only [h', mark_endStrand] at hm
    exact (Sum.inr.inj hm).symm
  · rintro (r | r) n h
    · have e := (hw _ r (endStrand B₀ n).1.2).symm.trans ((congrArg (·.1.1.1) h).trans
        (g.seam_fst n))
      exact r.2 (hG.injective_arc _ e ▸ endStrand_mem n)
    · obtain ⟨-, b, hb, he, -⟩ := g.exists_right (mark_endStrand (B₀ := B₀) n)
      have e := (hw _ r (!(endStrand B₀ n).1.2)).symm.trans ((congrArg (·.1.1.1) h).trans
        ((g.seam_fst n).trans he.symm))
      exact r.2 (hG.symm.injective_arc _ e ▸ hb)
  · have hs : ∀ {a e} {ha : a ∈ B₀.graph.cut} {n}, B₀.mark (⟨a, ha⟩, e) = .inr n →
        g.left.arc a e = r.1.1.1 → g.seam n = r := fun {a e ha n} hm h => by
      have hn : endStrand B₀ n = ⟨(a, e), fun _ => ha⟩ := by
        simp only [endStrand, ← hm, Equiv.symm_apply_apply]
      exact hext ((g.seam_fst n).trans (by rw [hn]; exact h))
    obtain ⟨a, h⟩ | ⟨a, h⟩ := hG.exists_arc_eq r.1.1.1 false
    · by_cases ha : a ∈ B₀.graph.cut
      · rcases hm : B₀.mark (⟨a, ha⟩, false) with m | n
        · obtain ⟨h', -⟩ := g.exists_mark_inl hm
          exact (r.2 (h ▸ h')).elim
        · exact ⟨.inr n, hs hm h⟩
      · exact ⟨.inl (.inl ⟨B₀.graph.strand a false, by rwa [B₀.graph.strand_fst]⟩),
          hext ((hw _ _ false).trans ((congrArg (g.left.arc · false)
            (B₀.graph.strand_fst a false)).trans h))⟩
    · by_cases ha : a ∈ B₁.graph.cut
      · rcases hm : B₁.mark (⟨a, ha⟩, false) with n | l
        · obtain ⟨a', ha', he, hm'⟩ := g.exists_left hm
          exact ⟨.inr n, hs hm' (he.trans h)⟩
        · obtain ⟨h', -⟩ := g.exists_mark_inr hm
          exact (r.2 (h ▸ h')).elim
      · exact ⟨.inl (.inr ⟨B₁.graph.strand a false, by rwa [B₁.graph.strand_fst]⟩),
          hext ((hw _ _ false).trans ((congrArg (g.right.arc · false)
            (B₁.graph.strand_fst a false)).trans h))⟩

end Gluing

end CutBordism

end FurtherTheorems.GraphHQFT

end
