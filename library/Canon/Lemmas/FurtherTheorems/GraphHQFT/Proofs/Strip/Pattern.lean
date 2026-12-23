/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Corners
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Neighbours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetMap
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pattern
import Canon.Models.SimplexDisk

/-!
# The triangles of the sheets of a ribbon graph

The triangles of the sheets cover the edge of the thickened graph.  They are glued in pairs along
their sides, but for one side at every free end.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_isSheetPattern`
-/

open Set RibbonGraphB Function
open Relation (EqvGen)
open FurtherTheorems.GraphHQFT (GlueStep)
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutOpen (edge edge_mem edge_eq_one_or exists_edge_eq)
open CategoryTheory.CellSanity (exists_stdSimplexMap_succAbove)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- **The pattern of the triangles of the sheets**, with the diagonals `ρ`. -/
structure IsSheetPattern (ρ : Γ.Flank → Bool) (positive : Γ.Flank × Bool → Bool)
    (mate : (Γ.Flank × Bool) × Fin 3 → Option ((Γ.Flank × Bool) × Fin 3)) : Prop where
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  mate_ne : ∀ a, mate a ≠ some a
  /-- The free sides are those at `s = 1` at the free ends. -/
  mate_eq_none : ∀ a, mate a = none ↔ (∀ l : Γ.Leg, l.tip ≠ a.1.1.1) ∧ a.1.2 = true ∧ a.2 = 1
  tri_edge : ∀ a b, mate a = some b → ∀ q : stdSimplex ℝ (Fin 2),
    sheetFace a.1.1 (ρ a.1.1) a.1.2 (stdSimplex.map a.2.succAbove q) =
      sheetFace b.1.1 (ρ b.1.1) b.1.2 (stdSimplex.map b.2.succAbove q)
  direction : ∀ a b, mate a = some b →
    (positive a.1 == decide (a.2 = 1)) = !(positive b.1 == decide (b.2 = 1))
  glued : ∀ z z' : (Γ.Flank × Bool) × stdSimplex ℝ (Fin 3),
    sheetFace z.1.1 (ρ z.1.1) z.1.2 z.2 = sheetFace z'.1.1 (ρ z'.1.1) z'.1.2 z'.2 →
      EqvGen (GlueStep mate) z z'
  iUnion_range : ⋃ a : Γ.Flank × Bool, range (sheetFace a.1 (ρ a.1) a.2) = Γ.exterior ∩ Γ.body

/-- The sides of the two triangles of a sheet. -/
inductive SheetSide
  /-- The diagonal, seen from one of the triangles. -/
  | diagonal (near : Bool)
  /-- The side in front of the strip or behind it. -/
  | rim (front : Bool)
  /-- The side at the middle of the coupon or at that of the arc. -/
  | stop (near : Bool)
  deriving DecidableEq, Fintype

namespace SheetSide

/-- The triangle of a side and the number of the opposite corner. -/
def place (ρ : Bool) : SheetSide → Bool × Fin 3
  | diagonal near => (near, bif near then bif ρ then 2 else 0 else 1)
  | rim front => (ρ == front, bif front then 0 else 2)
  | stop near => (near, bif near then 1 else bif ρ then 0 else 2)

theorem place_bijective (ρ : Bool) : Bijective (place ρ) := by
  revert ρ
  decide

theorem place_eq_iff {ρ : Bool} {L : SheetSide} : L.place ρ = (true, 1) ↔ L = stop true := by
  revert ρ L
  decide

/-- A point of a side in the coordinates of the sheet. -/
def point (ρ : Bool) (t : stdSimplex ℝ (Fin 2)) : SheetSide → ℝ × ℝ
  | diagonal _ => (bif ρ then t 0 else t 1, t 1 - t 0)
  | rim front => (bif front then t 1 else t 0, outward front)
  | stop near => (level near, t 1 - t 0)

theorem sum_place (ρ : Bool) (L : SheetSide) (t : stdSimplex ℝ (Fin 2)) :
    ∑ i, stdSimplex.map (L.place ρ).2.succAbove t i • corner ρ (L.place ρ).1 i = L.point ρ t := by
  have key : ∀ (f : Fin 2 → Fin 3) (c : Fin 3 → ℝ × ℝ),
      ∑ i, stdSimplex.map f t i • c i = t 0 • c (f 0) + t 1 • c (f 1) := by
    intro f c
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => {f j}) (by simp [eq_comm])]
    simp
  have h : t 0 + t 1 = 1 := by
    rw [← t.2.2, Fin.sum_univ_two]
    rfl
  rw [key]
  cases ρ <;> cases L with
  | _ b => cases b <;> simp [place, point, corner, cornerBit, level, outward, Fin.succAbove] <;>
      first | linarith | exact ⟨by linarith, by linarith⟩

theorem point_mem (ρ : Bool) (t : stdSimplex ℝ (Fin 2)) (L : SheetSide) :
    L.point ρ t ∈ stripBox := by
  rw [← sum_place]
  exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem
    (fun i _ => (stdSimplex.map _ t).2.1 i) (stdSimplex.map _ t).2.2 fun i _ => corner_mem _ _ i

/-- A point of a triangle is known by its coordinates in the sheet. -/
theorem eq_cornerWeight (ρ near : Bool) (q : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    q i = cornerWeight ρ (cornerBit ρ near i) (∑ j, q j • corner ρ near j) := by
  have h : Injective (cornerBit ρ near) := by
    revert ρ near
    decide
  rw [cornerWeight_sum]
  simp only [h.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The triangles of a sheet meet in the diagonal.** -/
theorem eq_or_diagonal {ρ near near' : Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (h : ∑ i, q i • corner ρ near i = ∑ i, q' i • corner ρ near' i) :
    (near' = near ∧ q' = q) ∨ near' = !near ∧ ∃ t,
      stdSimplex.map ((diagonal near).place ρ).2.succAbove t = q ∧
        stdSimplex.map ((diagonal near').place ρ).2.succAbove t = q' := by
  have key : ∀ near (q q' : stdSimplex ℝ (Fin 3)),
      ∑ i, q i • corner ρ near i = ∑ i, q' i • corner ρ near i → q' = q := fun near q q' h =>
    Subtype.ext (funext fun i => (eq_cornerWeight ρ near q' i).trans
      ((congrArg _ h.symm).trans (eq_cornerWeight ρ near q i).symm))
  obtain rfl | rfl : near' = near ∨ near' = !near := by cases near <;> cases near' <;> simp
  · exact Or.inl ⟨rfl, key _ _ _ h⟩
  · have hn : ∀ i, cornerBit ρ (!near) i ≠ cornerBit ρ near ((diagonal near).place ρ).2 := by
      clear h key
      revert ρ near
      decide
    obtain ⟨t, rfl⟩ := exists_stdSimplexMap_succAbove q ((diagonal near).place ρ).2 (by
      rw [eq_cornerWeight ρ near, h, cornerWeight_sum]
      exact Finset.sum_eq_zero fun i _ => if_neg (hn i))
    exact Or.inr ⟨rfl, t, rfl, key (!near) q' _ (h.symm.trans
      ((sum_place ρ (diagonal near) t).trans (sum_place ρ (diagonal !near) t).symm))⟩

end SheetSide

variable {Γ}

open scoped Classical in
/-- The neighbour of a sheet across one of its sides. -/
def cross : Γ.Flank × SheetSide → Option (Γ.Flank × SheetSide)
  | (a, .diagonal near) => some (a, .diagonal !near)
  | (a, .rim front) => some ((a.1, !a.2), .rim front)
  | (a, .stop false) => some (((a.1.1, !a.1.2), !a.2), .stop false)
  | (a, .stop true) => if h : ∃ l : Γ.Leg, l.tip = a.1 then
      some (((Leg.next (h.choose, a.2)).1.tip, (Leg.next (h.choose, a.2)).2), .stop true) else none

theorem cross_leg (a : Γ.Leg × Bool) : cross ((a.1.tip, a.2), .stop true) =
    some (((Leg.next a).1.tip, (Leg.next a).2), .stop true) := by
  have h : ∃ l : Γ.Leg, l.tip = a.1.tip := ⟨_, rfl⟩
  have h' : h.choose = a.1 := Leg.injective_tip h.choose_spec
  rw [cross, dif_pos h, h']

theorem cross_cases {x y : Γ.Flank × SheetSide} (h : cross x = some y) :
    (∃ near, x.2 = .diagonal near ∧ y = (x.1, .diagonal !near)) ∨
    (∃ front, x.2 = .rim front ∧ y = ((x.1.1, !x.1.2), .rim front)) ∨
    (x.2 = .stop false ∧ y = (((x.1.1.1, !x.1.1.2), !x.1.2), .stop false)) ∨
    ∃ a : Γ.Leg × Bool, x = ((a.1.tip, a.2), .stop true) ∧
      y = (((Leg.next a).1.tip, (Leg.next a).2), .stop true) := by
  obtain ⟨⟨k, o⟩, L⟩ := x
  match L, h with
  | .diagonal near, h => exact Or.inl ⟨near, rfl, (Option.some.inj h).symm⟩
  | .rim front, h => exact Or.inr (Or.inl ⟨front, rfl, (Option.some.inj h).symm⟩)
  | .stop false, h => exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | .stop true, h =>
    by_cases hl : ∃ l : Γ.Leg, l.tip = k
    · obtain ⟨l, rfl⟩ := hl
      rw [cross_leg (l, o)] at h
      exact Or.inr (Or.inr (Or.inr ⟨(l, o), rfl, (Option.some.inj h).symm⟩))
    · rw [cross, dif_neg hl] at h
      cases h

theorem cross_symm {x y : Γ.Flank × SheetSide} (h : cross x = some y) : cross y = some x := by
  obtain ⟨⟨⟨r, e⟩, o⟩, L⟩ := x
  rcases cross_cases h with ⟨near, rfl, rfl⟩ | ⟨front, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, hx, rfl⟩
  · simp [cross]
  · simp [cross]
  · simp [cross]
  · rw [cross_leg, Leg.next_next, hx]

theorem cross_ne (x : Γ.Flank × SheetSide) : cross x ≠ some x := by
  obtain ⟨⟨⟨r, e⟩, o⟩, L⟩ := x
  intro h
  rcases cross_cases h with ⟨near, rfl, h⟩ | ⟨front, rfl, h⟩ | ⟨rfl, h⟩ | ⟨a, h, h'⟩
  · simp at h
  · simp at h
  · simp at h
  · have := Leg.next_snd a
    rw [h] at h'
    simp [this] at h'

theorem cross_eq_none {a : Γ.Flank} {L : SheetSide} :
    cross (a, L) = none ↔ (∀ l : Γ.Leg, l.tip ≠ a.1) ∧ L = .stop true := by
  match L with
  | .diagonal near => simp [cross]
  | .rim front => simp [cross]
  | .stop false => simp [cross]
  | .stop true =>
    by_cases h : ∃ l : Γ.Leg, l.tip = a.1
    · rw [cross, dif_pos h]
      exact iff_of_false (Option.some_ne_none _) fun h' => h.elim h'.1
    · rw [cross, dif_neg h]
      exact iff_of_true rfl ⟨not_exists.1 h, rfl⟩

/-- Neighbours are run through in opposite senses. -/
theorem cross_direction (ρ : Γ.Flank → Bool) {x y : Γ.Flank × SheetSide}
    (h : cross x = some y) : (x.1.2 == decide ((x.2.place (ρ x.1)).2 = 1)) =
      !(y.1.2 == decide ((y.2.place (ρ y.1)).2 = 1)) := by
  have h₀ : ∀ o near r, (o == decide (((SheetSide.diagonal near).place r).2 = 1)) =
      !(o == decide (((SheetSide.diagonal !near).place r).2 = 1)) := by decide
  have h₁ : ∀ o c r, (o == decide (((SheetSide.rim c).place r).2 = 1)) =
      !((!o) == decide (((SheetSide.rim c).place r).2 = 1)) := by decide
  have h₂ : ∀ o near r r', (o == decide (((SheetSide.stop near).place r).2 = 1)) =
      !((!o) == decide (((SheetSide.stop near).place r').2 = 1)) := by decide
  obtain ⟨a, L⟩ := x
  rcases cross_cases h with ⟨near, rfl, rfl⟩ | ⟨front, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨b, hx, rfl⟩
  · exact h₀ _ _ _
  · exact h₁ _ _ _
  · exact h₂ _ _ _ _
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
    simp only [Leg.next_snd]
    exact h₂ _ _ _ _

/-- A sheet meets its strip in the sides. -/
theorem eq_outward_of_edge {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) (h : (edge ζ).1 = 0) :
    ∃ c, ζ = outward c := by
  have h₁ : |(edge ζ).2| = 1 := (edge_eq_one_or ζ).resolve_left (by rw [h]; exact zero_ne_one)
  obtain ⟨c, hc⟩ : ∃ c, (edge ζ).2 = outward c := by
    rcases (abs_eq zero_le_one).1 h₁ with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  refine ⟨c, edge_injOn hζ (by cases c <;> norm_num [outward]) ?_⟩
  rw [edge_outward]
  exact Prod.ext h hc

/-- Points on the sides of sheets are points of the neighbours. -/
theorem sheet_cross (ρ : Γ.Flank → Bool) {x y : Γ.Flank × SheetSide}
    (h : cross x = some y) (t : stdSimplex ℝ (Fin 2)) :
    sheet x.1 (x.2.point (ρ x.1) t) = sheet y.1 (y.2.point (ρ y.1) t) := by
  obtain ⟨a, L⟩ := x
  have hL := L.point_mem (ρ a) t
  rcases cross_cases h with ⟨near, rfl, rfl⟩ | ⟨front, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨b, hx, rfl⟩
  · rfl
  · change block _ (_, edge (outward front)) = block _ (_, edge (outward front))
    rw [edge_outward]
    exact block_zero_eq a.1 a.2 _ hL
  · exact (block_zero_not _ _).symm
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
    exact (block_one_next b (edge_mem hL.2)).symm

/-- **Sheets meet in their sides**: points that coincide are related by any equivalence relation
that relates the points of neighbours on common sides. -/
theorem sheet_eq_sheet {r : Γ.Flank × (ℝ × ℝ) → Γ.Flank × (ℝ × ℝ) → Prop} (hr : Equivalence r)
    (ρ : Γ.Flank → Bool) (H : ∀ x y, cross x = some y → ∀ t : stdSimplex ℝ (Fin 2),
      r (x.1, x.2.point (ρ x.1) t) (y.1, y.2.point (ρ y.1) t))
    {a b : Γ.Flank} {p q : ℝ × ℝ} (hp : p ∈ stripBox) (hq : q ∈ stripBox)
    (h : sheet a p = sheet b q) : r (a, p) (b, q) := by
  have param : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t : stdSimplex ℝ (Fin 2), t 0 = 1 - s ∧ t 1 = s :=
    fun s hs => ⟨⟨![1 - s, s], fun i => by fin_cases i <;> simp <;> linarith [hs.1, hs.2],
      by simp⟩, rfl, rfl⟩
  have param' : ∀ ζ ∈ Icc (-1 : ℝ) 1, ∃ t : stdSimplex ℝ (Fin 2), t 1 - t 0 = ζ := fun ζ hζ => by
    obtain ⟨t, h₀, h₁⟩ := param ((1 + ζ) / 2) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    exact ⟨t, by rw [h₀, h₁]; ring⟩
  have rim : ∀ k o o', ∀ s ∈ Icc (0 : ℝ) 1, ∀ c,
      r ((k, o), s, outward c) ((k, o'), s, outward c) := by
    intro k o o' s hs c
    obtain rfl | rfl : o' = o ∨ o' = !o := by cases o <;> cases o' <;> simp
    · exact hr.refl _
    · cases c
      · obtain ⟨t, h, -⟩ := param (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have := H ((k, o), .rim false) _ rfl t
        simpa only [SheetSide.point, cond_false, h, sub_sub_cancel] using this
      · obtain ⟨t, -, h⟩ := param s hs
        have := H ((k, o), .rim true) _ rfl t
        simpa only [SheetSide.point, cond_true, h] using this
  have mid : ∀ a : Γ.Flank, ∀ ζ ∈ Icc (-1 : ℝ) 1,
      r (a, 0, ζ) (((a.1.1, !a.1.2), !a.2), 0, ζ) := by
    intro a ζ hζ
    obtain ⟨t, rfl⟩ := param' ζ hζ
    exact H (a, .stop false) _ rfl t
  have gap : ∀ a : Γ.Leg × Bool, ∀ ζ ∈ Icc (-1 : ℝ) 1,
      r ((a.1.tip, a.2), 1, ζ) (((Leg.next a).1.tip, (Leg.next a).2), 1, ζ) := by
    intro a ζ hζ
    obtain ⟨t, rfl⟩ := param' ζ hζ
    exact H _ _ (cross_leg a) t
  obtain ⟨s, ζ⟩ := p
  obtain ⟨s', ζ'⟩ := q
  have hb := edge_mem hp.2
  have hb' := edge_mem hq.2
  have hpb : (s, edge ζ) ∈ box := ⟨hp.1, hb⟩
  have hqb : (s', edge ζ') ∈ box := ⟨hq.1, hb'⟩
  have h : block a (s, edge ζ) = block b (s', edge ζ') := h
  obtain rfl : ζ = ζ' := edge_injOn hp.2 hq.2 (block_eq_block hpb hqb h).1
  obtain ⟨k, o⟩ := a
  obtain ⟨k', o'⟩ := b
  rcases block_eq_cases hpb hqb h with ⟨rfl, h₁⟩ | ⟨rfl, rfl, rfl, h₁⟩ |
    ⟨rfl, rfl, l, l', rfl, rfl, h₀, h₁⟩
  · rcases h₁ with rfl | h₁
    · obtain rfl : s = s' := congrArg Prod.fst (injOn_block _ hpb hqb h)
      exact hr.refl _
    · obtain ⟨c, rfl⟩ := eq_outward_of_edge hp.2 h₁
      rw [edge_outward, ← block_zero_eq k' o o' hq] at h
      obtain rfl : s = s' := congrArg Prod.fst (injOn_strip _ hp hq h)
      exact rim _ _ _ _ hp.1 _
  · rcases h₁ with rfl | h₁
    · exact mid _ _ hp.2
    · obtain ⟨c, rfl⟩ := eq_outward_of_edge hp.2 h₁
      exact hr.trans (mid _ _ hp.2) (rim _ _ _ _ hp.1 _)
  · rcases h₁ with h₁ | h₁
    · have := gap (l, o) ζ hp.2
      rwa [← h₁] at this
    · obtain ⟨z, rfl⟩ := eq_outward_of_edge hp.2 h₁
      obtain ⟨c, l⟩ := l
      obtain ⟨c', l'⟩ := l'
      obtain rfl : c' = c := h₀
      have hb : ∀ o top : Bool, ((o != top) != top) = o := by decide
      let f : Port (fun top => (Γ.legs c' top).length) × Bool → Γ.Flank × (ℝ × ℝ) := fun u =>
        ((Leg.tip (Γ := Γ) ⟨c', u.1⟩, u.2 != u.1.1), 1, outward z)
      have := nextSide_connected (r := fun u v => r (f u) (f v))
        ⟨fun _ => hr.refl _, fun h => hr.symm h, fun h h' => hr.trans h h'⟩
        (fun u => by
          have := gap (⟨c', u.1⟩, u.2 != u.1.1) (outward z) hp.2
          simpa only [Leg.next, hb] using this)
        (fun l o => rim _ _ _ _ hp.1 _) (l, o != l.1) (l', o' != l'.1)
      simpa only [f, hb] using this

/-- The sides of sheets as sides of their triangles. -/
def sideEquiv (ρ : Γ.Flank → Bool) : Γ.Flank × SheetSide ≃ (Γ.Flank × Bool) × Fin 3 :=
  (Equiv.prodShear (.refl _) fun a : Γ.Flank =>
    .ofBijective _ (SheetSide.place_bijective (ρ a))).trans (Equiv.prodAssoc _ _ _).symm

/-- The sheets cover the edge of the thickened graph. -/
theorem iUnion_range_sheetFace (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ []) (ρ : Γ.Flank → Bool) :
    ⋃ a : Γ.Flank × Bool, range (sheetFace a.1 (ρ a.1) a.2) = Γ.exterior ∩ Γ.body := by
  refine subset_antisymm (iUnion_subset ?_) fun w ⟨hw, hw'⟩ => ?_
  · rintro ⟨a, near⟩ _ ⟨q, rfl⟩
    have hp : ∑ i, q i • corner (ρ a) near i ∈ stripBox :=
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem
        (fun i _ => q.2.1 i) q.2.2 fun i _ => corner_mem _ _ i
    have hb : ((∑ i, q i • corner (ρ a) near i).1, edge (∑ i, q i • corner (ρ a) near i).2) ∈
      box := ⟨hp.1, edge_mem hp.2⟩
    refine ⟨fun h => ?_, (iUnion_block hΓ).subset (mem_iUnion.2 ⟨a, _, hb, rfl⟩)⟩
    obtain ⟨h₁, h₂⟩ := (block_mem_interior_iff hb).1 h
    exact (edge_eq_one_or _).elim h₁.ne h₂.ne
  · obtain ⟨a, ⟨s, u⟩, hp, rfl⟩ := mem_iUnion.1 ((iUnion_block hΓ).superset hw')
    have hu : u.1 = 1 ∨ |u.2| = 1 := by
      by_contra! h
      exact hw ((block_mem_interior_iff hp).2 ⟨lt_of_le_of_ne hp.2.1.2 h.1,
        lt_of_le_of_ne (abs_le.2 hp.2.2) h.2⟩)
    obtain ⟨ζ, hζ, rfl⟩ := exists_edge_eq hp.2 hu
    obtain ⟨near, q, h⟩ := exists_corner_sum (ρ a) (p := (s, ζ)) ⟨hp.1, hζ⟩
    exact mem_iUnion.2 ⟨(a, near), q, congrArg (sheet a) h⟩

/-- **The triangles of the sheets are a closed pattern** but for the free ends, if every coupon has
an arc. -/
theorem exists_isSheetPattern (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ [])
    (ρ : Γ.Flank → Bool) : ∃ mate, Γ.IsSheetPattern ρ (fun a => a.1.2) mate := by
  let e := sideEquiv ρ
  let mate : (Γ.Flank × Bool) × Fin 3 → Option ((Γ.Flank × Bool) × Fin 3) :=
    fun b => (cross (e.symm b)).map e
  have hm : ∀ x y, mate (e x) = some (e y) ↔ cross x = some y := fun x y => by
    simp only [mate, Equiv.symm_apply_apply, Option.map_eq_some_iff, e.injective.eq_iff,
      exists_eq_right]
  have key : ∀ {P : (Γ.Flank × Bool) × Fin 3 → (Γ.Flank × Bool) × Fin 3 → Prop},
      (∀ x y, cross x = some y → P (e x) (e y)) → ∀ a b, mate a = some b → P a b := by
    intro P h a b
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    exact fun h' => h x y ((hm x y).1 h')
  -- the points in the coordinates of the sheets
  let pt : (Γ.Flank × Bool) × stdSimplex ℝ (Fin 3) → Γ.Flank × (ℝ × ℝ) := fun z =>
    (z.1.1, ∑ i, z.2 i • corner (ρ z.1.1) z.1.2 i)
  have hE : ∀ z z', pt z = pt z' → EqvGen (GlueStep mate) z z' := by
    rintro ⟨⟨a, near⟩, q⟩ ⟨⟨a', near'⟩, q'⟩ h
    obtain rfl : a = a' := congrArg Prod.fst h
    have h' : ∑ i, q i • corner (ρ a) near i = ∑ i, q' i • corner (ρ a) near' i :=
      congrArg Prod.snd h
    rcases SheetSide.eq_or_diagonal h' with ⟨rfl, rfl⟩ | ⟨rfl, t, rfl, rfl⟩
    · exact .refl _
    · exact .rel _ _ ⟨_, _, t, (hm (a, .diagonal near) (a, .diagonal !near)).2 rfl, rfl, rfl⟩
  refine ⟨mate, fun a b => ?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a b => ?_,
    fun z z' h => ?_, iUnion_range_sheetFace hΓ ρ⟩
  · exact key (P := fun a b => mate b = some a) (fun x y h => (hm y x).2 (cross_symm h)) a b
  · obtain ⟨x, rfl⟩ := e.surjective a
    exact fun h => cross_ne x ((hm x x).1 h)
  · obtain ⟨⟨a, L⟩, rfl⟩ := e.surjective a
    have h : mate (e (a, L)) = none ↔ cross (a, L) = none := by
      simp only [mate, Equiv.symm_apply_apply, Option.map_eq_none_iff]
    refine h.trans (cross_eq_none.trans (and_congr_right' ?_))
    exact SheetSide.place_eq_iff.symm.trans Prod.ext_iff
  · refine key (P := fun a b => ∀ q : stdSimplex ℝ (Fin 2),
      sheetFace a.1.1 (ρ a.1.1) a.1.2 (stdSimplex.map a.2.succAbove q) =
        sheetFace b.1.1 (ρ b.1.1) b.1.2 (stdSimplex.map b.2.succAbove q)) (fun x y h t => ?_) a b
    exact (congrArg (sheet x.1) (SheetSide.sum_place _ _ t)).trans ((sheet_cross ρ h t).trans
      (congrArg (sheet y.1) (SheetSide.sum_place _ _ t)).symm)
  · refine key (P := fun a b => (a.1.1.2 == decide (a.2 = 1)) = !(b.1.1.2 == decide (b.2 = 1)))
      (fun x y h => ?_) a b
    exact cross_direction ρ h
  · have hr : Equivalence fun x y => x = y ∨ ∃ z z', EqvGen (GlueStep mate) z z' ∧ pt z = x ∧
        pt z' = y := by
      refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
      · rintro _ _ (rfl | ⟨z, z', h, rfl, rfl⟩)
        exacts [Or.inl rfl, Or.inr ⟨z', z, h.symm, rfl, rfl⟩]
      · rintro _ _ _ (rfl | ⟨z, z', h, rfl, rfl⟩) (rfl | ⟨w, w', h', h₁, rfl⟩)
        exacts [Or.inl rfl, Or.inr ⟨w, w', h', h₁, rfl⟩, Or.inr ⟨z, z', h, rfl, rfl⟩,
          Or.inr ⟨z, w', h.trans _ _ _ ((hE _ _ h₁.symm).trans _ _ _ h'), rfl, rfl⟩]
    have hp : ∀ z, (pt z).2 ∈ stripBox := fun z =>
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem
        (fun i _ => z.2.2.1 i) z.2.2.2 fun i _ => corner_mem _ _ i
    have hx : ∀ x t, pt ((e x).1, stdSimplex.map (e x).2.succAbove t) =
        (x.1, x.2.point (ρ x.1) t) := fun x t =>
      congrArg (Prod.mk x.1) (SheetSide.sum_place _ _ t)
    rcases sheet_eq_sheet hr ρ (fun x y h t => Or.inr ⟨_, _,
      .rel ((e x).1, _) ((e y).1, _) ⟨_, _, t, (hm x y).2 h, rfl, rfl⟩, hx x t, hx y t⟩)
      (hp z) (hp z') h with h | ⟨w, w', h, h₁, h₂⟩
    · exact hE _ _ h
    · exact (hE _ _ h₁.symm).trans _ _ _ (h.trans _ _ _ (hE _ _ h₂))

end FurtherTheory.GraphHQFT.RibbonGraph

end
