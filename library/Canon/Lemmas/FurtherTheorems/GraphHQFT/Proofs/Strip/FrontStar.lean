/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Boundary
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Star
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Pattern

/-!
# The triangles at the corners of the sheets

The corners of the sheets of a ribbon graph are in front of the middles of the arcs and coupons and
behind them.  If the diagonals next to a corner do not end there, then every side of a half of an
arc has one triangle with this corner.  These triangles meet along the halves of arcs and in the
gaps between them.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsAround`: the halves of arcs around an arc or a coupon.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.arcFront`,
  `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.couponFront`: the triangles with a corner in
  front of an arc or a coupon.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.arcBack`,
  `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.couponBack`: those with a corner behind it.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap.middle_eq_iff`: sides of triangles have the same
  middle for neighbours only.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT RibbonGraphB
open Function (Involutive Surjective)
open FieldTheoryResults.CutOpen (edge edge_mem)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The corners of the sheets in the middles of the arcs. -/
theorem sheet_arc (a : Γ.Flank) (z : Bool) :
    sheet a (0, outward z) = Γ.thick (.inl a.1.1) (1 / 2, 1 / 2, outward z) := by
  obtain ⟨a, o⟩ := a
  rw [sheet_outward]
  by_cases hl : ∃ l : Γ.Leg, l.tip = a
  · obtain ⟨l, rfl⟩ := hl
    rw [block_arm l o (by norm_num)]
    simp [armBlock, thick]
  · rw [block_free hl]
    simp [armBlock, thick]

/-- The corners of the sheets in the middles of the coupons. -/
theorem sheet_coupon (l : Γ.Leg) (o z : Bool) :
    sheet (l.tip, o) (1, outward z) = Γ.thick (.inr l.1) (1 / 2, 1 / 2, outward z) := by
  rw [sheet_outward, block_seat l o (mem_box_of_mem_stripBox (p := (1, outward z))
    ⟨by norm_num, outward_mem z⟩) (by norm_num), seatBlock]
  norm_num [thick, Sectors.map_arm]

/-- The middle of a side of a triangle, in the coordinates of the sheet. -/
def SheetSide.middle : SheetSide → ℝ × ℝ
  | diagonal _ => (1 / 2, 0)
  | rim front => (1 / 2, outward front)
  | stop near => (level near, 0)

theorem SheetSide.middle_mem (L : SheetSide) : L.middle ∈ stripBox := by
  cases L with
  | diagonal near => norm_num [middle, stripBox]
  | rim front => exact ⟨by norm_num [middle], outward_mem front⟩
  | stop near => exact ⟨level_mem near, by norm_num [middle]⟩

theorem SheetSide.eq_of_middle_eq {L L' : SheetSide} (h : L.middle = L'.middle) :
    L' = L ∨ ∃ near, L = diagonal near ∧ L' = diagonal !near := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  revert h₁ h₂
  cases L with
  | _ b =>
    cases L' with
    | _ b' => cases b <;> cases b' <;> norm_num [middle, level, outward]

/-- **The middles of sides of triangles** agree for neighbours only. -/
theorem sheet_middle_eq_iff {x y : Γ.Flank × SheetSide} :
    sheet x.1 x.2.middle = sheet y.1 y.2.middle ↔ x = y ∨ cross x = some y := by
  constructor
  · obtain ⟨⟨k, o⟩, L⟩ := x
    obtain ⟨⟨k', o'⟩, L'⟩ := y
    intro h
    have hp := L.middle_mem
    have hq := L'.middle_mem
    have hpb : (L.middle.1, edge L.middle.2) ∈ box := ⟨hp.1, edge_mem hp.2⟩
    have hqb : (L'.middle.1, edge L'.middle.2) ∈ box := ⟨hq.1, edge_mem hq.2⟩
    have h : block (k, o) (L.middle.1, edge L.middle.2) =
      block (k', o') (L'.middle.1, edge L'.middle.2) := h
    have hζ : L.middle.2 = L'.middle.2 := edge_injOn hp.2 hq.2 (block_eq_block hpb hqb h).1
    have h₀ : (edge 0).1 ≠ 0 := by norm_num [edge]
    have key : ∀ {s : Bool} {L : SheetSide}, L.middle.1 = level s → L = .stop s := by
      intro s L h
      revert h
      cases L with
      | _ b => cases b <;> cases s <;> norm_num [SheetSide.middle, level]
    have key' : ∀ {s : Bool} {L : SheetSide}, L.middle.2 = outward s → L = .rim s := by
      intro s L h
      revert h
      cases L with
      | _ b => cases b <;> cases s <;> norm_num [SheetSide.middle, outward]
    rcases block_eq_cases hpb hqb h with ⟨rfl, h₁⟩ | ⟨h₂, h₃, rfl, h₁⟩ |
      ⟨h₂, h₃, l, l', rfl, rfl, -, h₁⟩
    · by_cases ho : o' = o
      · subst ho
        obtain ⟨h₂, -⟩ := Prod.ext_iff.1 (injOn_block _ hpb hqb h)
        rcases SheetSide.eq_of_middle_eq (Prod.ext h₂ hζ) with rfl | ⟨near, rfl, rfl⟩
        exacts [.inl rfl, .inr rfl]
      · obtain ⟨c, hc⟩ := eq_outward_of_edge hp.2 (h₁.resolve_left ho)
        obtain rfl := key' hc
        obtain rfl := key' (hζ.symm.trans hc)
        obtain rfl : o' = !o := by revert ho; cases o <;> cases o' <;> simp
        exact .inr rfl
    · obtain rfl := key (s := false) h₂
      obtain rfl := key (s := false) h₃
      obtain rfl := h₁.resolve_right h₀
      exact .inr rfl
    · obtain rfl := key (s := true) h₂
      obtain rfl := key (s := true) h₃
      refine .inr ((cross_leg (l, o)).trans ?_)
      rw [← h₁.resolve_right h₀]
  · rintro (rfl | h)
    · rfl
    · have := sheet_cross (fun _ => true) h stdSimplex.barycenter
      have hb : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) i = 1 / 2 := fun i =>
        (stdSimplex.barycenter_apply i).trans (by simp)
      have hm : ∀ L : SheetSide, L.point true stdSimplex.barycenter = L.middle := fun L => by
        cases L <;> simp [SheetSide.point, SheetSide.middle, hb]
      simpa only [hm] using this

/-- Points of the moved sheets agree where those of the sheets do. -/
theorem StripMap.sheet_eq_iff (A : Γ.StripMap) {a b : Γ.Flank} {p q : ℝ × ℝ} (hp : p ∈ stripBox)
    (hq : q ∈ stripBox) :
    sheet a (A.map a.1 p) = sheet b (A.map b.1 q) ↔ sheet a p = sheet b q := by
  obtain ⟨F, -, hF, -, h₁, -⟩ := A.exists_isotopy
  rw [← h₁ a.1 hp, ← h₁ b.1 hq]
  exact (hF 1).sheet_eq_iff hp hq

/-- The middle of a side of a triangle. -/
def StripMap.middle (A : Γ.StripMap) (x : Γ.Flank × SheetSide) : W.W :=
  sheet x.1 (A.map x.1.1 x.2.middle)

theorem StripMap.middle_eq_iff (A : Γ.StripMap) {x y : Γ.Flank × SheetSide} :
    A.middle x = A.middle y ↔ x = y ∨ cross x = some y :=
  (A.sheet_eq_iff x.2.middle_mem y.2.middle_mem).trans sheet_middle_eq_iff

theorem StripMap.face_sideMiddlePoint (A : Γ.StripMap) (ρ : Γ.Flank → Bool) (a : Γ.Flank)
    (L : SheetSide) : A.face ρ (a, (L.place (ρ a)).1) (sideMiddlePoint (L.place (ρ a)).2) =
      A.middle (a, L) := by
  refine congrArg (fun p => sheet a (A.map a.1 p)) ?_
  cases ρ a <;> cases L with
  | _ b => cases b <;> ext <;> simp [Fin.sum_univ_three, corner, cornerBit, level, outward,
      SheetSide.place, SheetSide.middle] <;> norm_num

theorem StripMap.face_vertex (A : Γ.StripMap) (ρ : Γ.Flank → Bool) (a : Γ.Flank × Bool)
    (i : Fin 3) : A.face ρ a (stdSimplex.vertex i) = sheet a.1 (corner (ρ a.1) a.2 i) := by
  refine (congrArg (fun p => sheet a.1 (A.map a.1.1 p)) (vertex_sum_corner _ _ _)).trans ?_
  rw [corner, A.map_corner]

/-- The box of a coupon does not meet the boundary of the manifold. -/
theorem coupon_notMem_boundary (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Γ.coupon c p ∉ (𝓡∂ (2 + 1)).boundary W.W := fun h => by
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
  obtain ⟨_, h, -⟩ := (H _ ⟨hU hp, fun h => h.elim, fun h => h.elim⟩).2.1.1 h
  exact h

theorem centre_mem_box (z : Bool) : ((1 / 2, 1 / 2, outward z) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by norm_num, by norm_num, outward_mem z⟩

theorem thick_centre_notMem_boundary (e : Γ.Stratum) (z : Bool) :
    Γ.thick e (1 / 2, 1 / 2, outward z) ∉ (𝓡∂ (2 + 1)).boundary W.W := by
  cases e with
  | inl r =>
    intro h
    rw [← sheet_arc ((r, true), true) z, sheet_mem_boundary_iff ⟨by norm_num, outward_mem z⟩] at h
    exact zero_ne_one h.2
  | inr c => exact coupon_notMem_boundary c (centre_mem_box z)

/-- The middles of different strata differ. -/
theorem eq_of_thick_centre_eq {e e' : Γ.Stratum} {z z' : Bool}
    (h : Γ.thick e (1 / 2, 1 / 2, outward z) = Γ.thick e' (1 / 2, 1 / 2, outward z')) :
    e = e' ∧ z = z' := by
  have hz := centre_mem_box z
  have hz' := centre_mem_box z'
  have he : e = e' := by
    by_contra he
    rcases e with r | c <;> rcases e' with r' | c'
    · exact (Γ.arc_disjoint r r' fun h => he (congrArg _ h)).ne_of_mem (mem_image_of_mem _ hz)
        (mem_image_of_mem _ hz') h
    · obtain ⟨e, -, -, he⟩ := Γ.arc_coupon r c' _ hz _ hz' h
      revert he
      cases e <;> norm_num [level]
    · obtain ⟨e, -, -, he⟩ := Γ.arc_coupon r' c _ hz' _ hz h.symm
      revert he
      cases e <;> norm_num [level]
    · exact (Γ.coupon_disjoint c c' fun h => he (congrArg _ h)).ne_of_mem (mem_image_of_mem _ hz)
        (mem_image_of_mem _ hz') h
  subst he
  have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (Γ.injOn_thick e hz hz' h)
  refine ⟨rfl, ?_⟩
  revert h
  cases z <;> cases z' <;> norm_num [outward]

/-- The halves of arcs at a stratum. -/
def IsAt (h : Fin Γ.arcs × Bool) : Γ.Stratum → Prop
  | .inl r => h.1 = r
  | .inr c => ∃ l : Γ.Leg, l.tip = h ∧ l.1 = c

/-- **The corners of the sheets** at a stratum. -/
theorem sheet_eq_thick_iff {a : Γ.Flank} {s z z' : Bool} {e : Γ.Stratum} :
    sheet a (level s, outward z') = Γ.thick e (1 / 2, 1 / 2, outward z) ↔
      (s, z') = (e.isRight, z) ∧ IsAt a.1 e := by
  obtain ⟨h, o⟩ := a
  have key : ∀ e', sheet (h, o) (level s, outward z') = Γ.thick e' (1 / 2, 1 / 2, outward z') →
      (sheet (h, o) (level s, outward z') = Γ.thick e (1 / 2, 1 / 2, outward z) ↔
        e' = e ∧ z' = z) := fun e' h' => by
    rw [h']
    exact ⟨eq_of_thick_centre_eq, by rintro ⟨rfl, rfl⟩; rfl⟩
  cases s
  · rw [key _ (sheet_arc (h, o) z')]
    cases e <;> simp [IsAt, and_comm]
  · by_cases hl : ∃ l : Γ.Leg, l.tip = h
    · obtain ⟨l, rfl⟩ := hl
      rw [key _ (sheet_coupon l o z')]
      cases e with
      | inl r => simp
      | inr c =>
        constructor
        · rintro ⟨h, rfl⟩
          exact ⟨rfl, l, rfl, Sum.inr.inj h⟩
        · rintro ⟨h, l', hl, rfl⟩
          exact ⟨congrArg (fun l : Γ.Leg => Sum.inr l.1) (Leg.injective_tip hl).symm,
            congrArg Prod.snd h⟩
    · refine iff_of_false (fun h' => thick_centre_notMem_boundary e z (h' ▸
        (sheet_mem_boundary_iff ⟨level_mem true, outward_mem z'⟩).2 ⟨hl, rfl⟩)) ?_
      cases e with
      | inl r => simp
      | inr c => exact fun h' => hl ⟨_, h'.2.choose_spec.1⟩

/-- **The halves of arcs around a stratum** `e` are numbered by `half`.  The sides of them have the
numbers `gap` of the gaps between them. -/
structure IsAround (e : Γ.Stratum) {κ β : Type} (half : κ → Fin Γ.arcs × Bool)
    (gap : κ × Bool → β) : Prop where
  injective_half : Function.Injective half
  mem_range_half : ∀ h, IsAt h e ↔ h ∈ range half
  surjective_gap : Surjective gap
  gap_eq_iff : ∀ x y, gap x = gap y ↔ x = y ∨
    cross ((half x.1, !x.2), .stop e.isRight) = some ((half y.1, !y.2), .stop e.isRight)

/-- The two halves of an arc around its middle. -/
theorem isAround_arc (r : Fin Γ.arcs) :
    IsAround (Γ := Γ) (.inl r) (Prod.mk r) fun x : Bool × Bool => x.2 == x.1 where
  injective_half := Prod.mk_right_injective r
  mem_range_half h := ⟨fun hr => ⟨h.2, Prod.ext hr.symm rfl⟩, by rintro ⟨e, rfl⟩; rfl⟩
  surjective_gap b := ⟨(true, b), by simp⟩
  gap_eq_iff x y := by
    obtain ⟨e, o⟩ := x
    obtain ⟨e', o'⟩ := y
    cases e <;> cases e' <;> cases o <;> cases o' <;> simp [cross]

/-- Pairs of sides of the halves are numbered by their left sides. -/
theorem gap_eq_iff {κ : Type} {N : κ × Bool → κ × Bool} (hN : Involutive N)
    (h : ∀ x, (N x).2 = !x.2) (x y : κ × Bool) :
    (bif x.2 then (N (x.1, false)).1 else x.1) = (bif y.2 then (N (y.1, false)).1 else y.1) ↔
      x = y ∨ N (x.1, !x.2) = (y.1, !y.2) := by
  have h₁ : ∀ p, N (p, false) = ((N (p, false)).1, true) := fun p => Prod.ext rfl (h _)
  have h₂ : ∀ p, N ((N (p, false)).1, true) = (p, false) := fun p => by rw [← h₁, hN]
  have h₃ : ∀ p p' o, N (p, o) ≠ (p', o) := fun p p' o e => by
    simpa using (h _).symm.trans (congrArg Prod.snd e)
  obtain ⟨p, o⟩ := x
  obtain ⟨p', o'⟩ := y
  cases o <;> cases o' <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false]
  · simp [h₃]
  · constructor
    · rintro rfl
      exact .inr (h₂ p')
    · rintro (e | e)
      · cases e
      · exact congrArg Prod.fst ((hN _).symm.trans (congrArg N e))
  · constructor
    · rintro rfl
      exact .inr (h₁ p)
    · rintro (e | e)
      · cases e
      · exact congrArg Prod.fst e
  · constructor
    · intro e
      have := h₂ p
      rw [e, h₂] at this
      exact .inl (Prod.ext (congrArg Prod.fst this).symm rfl)
    · rintro (e | e)
      · cases e
        rfl
      · exact (h₃ _ _ _ e).elim

/-- The side of a place across the gap next to a side of a place, as seen along the arcs. -/
def acrossGap {n : Bool → ℕ} (x : Port n × Bool) : Port n × Bool :=
  let y := nextSide (x.1, x.2 != x.1.1)
  (y.1, y.2 != y.1.1)

/-- The arcs around a coupon. -/
theorem isAround_coupon (c : Fin Γ.coupons) :
    IsAround (.inr c) (fun p => Leg.tip (Γ := Γ) ⟨c, p⟩) fun x =>
      bif x.2 then (acrossGap (x.1, false)).1 else x.1 where
  injective_half _ _ h := sigma_mk_injective
    (β := fun c : Fin Γ.coupons => Port fun top => (Γ.legs c top).length) (Leg.injective_tip h)
  mem_range_half h := by
    constructor
    · rintro ⟨⟨c, p⟩, rfl, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, rfl, rfl⟩
  surjective_gap p := ⟨(p, false), rfl⟩
  gap_eq_iff x y := by
    have hb : ∀ o top : Bool, ((o != top) != top) = o := by decide
    refine (gap_eq_iff (N := acrossGap) (fun x => ?_)
      (fun x => Leg.next_snd (Γ := Γ) (⟨c, x.1⟩, x.2)) x y).trans (or_congr_right ?_)
    · simp only [acrossGap, hb, Prod.mk.eta, nextSide_nextSide]
    · change _ ↔ cross ((Leg.tip (Γ := Γ) ⟨c, x.1⟩, !x.2), .stop true) = _
      rw [cross_leg (Γ := Γ) (⟨c, x.1⟩, !x.2)]
      constructor
      · intro h
        change some (((Leg.tip (Γ := Γ) ⟨c, (acrossGap (x.1, !x.2)).1⟩,
          (acrossGap (x.1, !x.2)).2), _) : Γ.Flank × SheetSide) = _
        rw [h]
        rfl
      · intro h
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Prod.fst (Option.some.inj h))
        have h₃ : (acrossGap (x.1, !x.2)).1 = y.1 := sigma_mk_injective
          (β := fun c : Fin Γ.coupons => Port fun top => (Γ.legs c top).length)
            (Leg.injective_tip h₁)
        exact Prod.ext h₃ h₂

/-- The number of the corner at a stratum of the triangles next to it. -/
def cornerIndex (s z : Bool) : Fin 3 :=
  bif s then bif z then 2 else 0 else 1

theorem cornerBit_eq_iff {s z near : Bool} {m : Fin 3} :
    cornerBit (s == z) near m = (s, z) ↔ m = cornerIndex s z ∧ s = near := by
  revert s z near m
  decide

theorem place_rim (s z : Bool) : (SheetSide.rim z).place (s == z) =
    (s, (cornerIndex s z).succAbove (bif z then 0 else 1)) := by
  revert s z
  decide

theorem place_stop (s z : Bool) : (SheetSide.stop s).place (s == z) =
    (s, (cornerIndex s z).succAbove (bif z then 1 else 0)) := by
  revert s z
  decide

namespace IsAround

variable {e : Γ.Stratum} {κ β : Type} {half : κ → Fin Γ.arcs × Bool} {gap : κ × Bool → β}
  (H : IsAround e half gap) (A : Γ.StripMap) (z : Bool)

include H in
theorem injective_flank : Function.Injective fun x : κ × Bool => ((half x.1, !x.2) : Γ.Flank) :=
  fun _ _ h => Prod.ext (H.injective_half (congrArg Prod.fst h))
    (Bool.not_inj (congrArg Prod.snd h))

/-- The middles of the edges at a stratum, along the halves of arcs and in the gaps. -/
def middle : κ ⊕ β → W.W :=
  Sum.elim (fun p => A.middle ((half p, true), .rim z)) fun b =>
    A.middle ((half (Function.surjInv H.surjective_gap b).1,
      !(Function.surjInv H.surjective_gap b).2), .stop e.isRight)

theorem middle_rim (x : κ × Bool) :
    A.middle ((half x.1, !x.2), .rim z) = H.middle A z (.inl x.1) := by
  refine A.middle_eq_iff.2 ?_
  cases x.2
  exacts [.inl rfl, .inr rfl]

theorem middle_stop (x : κ × Bool) :
    A.middle ((half x.1, !x.2), .stop e.isRight) = H.middle A z (.inr (gap x)) := by
  refine A.middle_eq_iff.2 (((H.gap_eq_iff _ _).1
    (Function.surjInv_eq H.surjective_gap (gap x)).symm).imp_left fun h => ?_)
  rw [← h]

theorem injective_middle : Function.Injective (H.middle A z) := by
  have hne : ∀ p b, H.middle A z (.inl p) ≠ H.middle A z (.inr b) := fun p b h => by
    rcases A.middle_eq_iff.1 h with h | h
    · exact SheetSide.noConfusion (congrArg Prod.snd h)
    · exact SheetSide.noConfusion (congrArg Prod.snd (Option.some.inj h))
  rintro (p | b) (p' | b') h
  · rcases A.middle_eq_iff.1 h with h | h
    · exact congrArg _ (H.injective_half (congrArg (fun x : Γ.Flank × SheetSide => x.1.1) h))
    · exact congrArg _ (H.injective_half (congrArg (fun x : Γ.Flank × SheetSide => x.1.1)
        (Option.some.inj h)))
  · exact (hne _ _ h).elim
  · exact (hne _ _ h.symm).elim
  · have h := (H.gap_eq_iff _ _).2 ((A.middle_eq_iff.1 h).imp_left fun h => ?_)
    · rwa [Function.surjInv_eq H.surjective_gap, Function.surjInv_eq H.surjective_gap,
        ← Sum.inr_injective.eq_iff] at h
    · exact H.injective_flank (congrArg Prod.fst h)

end IsAround

end RibbonGraph

namespace ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ} {P : ColouredCobordism M N}
  {a : Frame M} {b : Frame N} (d : P.Choice a b) {e : P.graph.Stratum} {κ β : Type}
  {half : κ → Fin P.graph.arcs × Bool} {gap : κ × Bool → β}

variable (e) in
/-- The diagonals next to the corner in front of a stratum or behind it do not end there. -/
def IsClear (z : Bool) : Prop :=
  ∀ h, RibbonGraph.IsAt h e → ∀ o, d.rises (h, o) = (e.isRight == z)

variable {d} {z : Bool} (hz : d.IsClear e z)

include hz

/-- **The triangles with a corner at a stratum.** -/
theorem face_vertex_eq_iff {j : d.region.Index} {m : Fin 3} :
    d.region.face j (stdSimplex.vertex m) = P.graph.thick e (1 / 2, 1 / 2, outward z) ↔
      m = RibbonGraph.cornerIndex e.isRight z ∧
        ∃ h o, RibbonGraph.IsAt h e ∧ .inl ((h, o), e.isRight) = j := by
  have hn := RibbonGraph.thick_centre_notMem_boundary e z
  rcases j with ⟨⟨h, o⟩, near⟩ | t | t
  · change d.strips.face d.rises _ _ = _ ↔ _
    rw [RibbonGraph.StripMap.face_vertex]
    refine RibbonGraph.sheet_eq_thick_iff.trans ?_
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [Prod.mk.eta, hz _ h₂, RibbonGraph.cornerBit_eq_iff] at h₁
      exact ⟨h₁.1, h, o, h₂, by rw [h₁.2]⟩
    · rintro ⟨h₁, h', o', h₂, h₃⟩
      cases h₃
      rw [Prod.mk.eta, hz _ h₂, RibbonGraph.cornerBit_eq_iff]
      exact ⟨⟨h₁, rfl⟩, h₂⟩
  · refine iff_of_false (fun h => hn (h ▸ P.source.mem_boundary _)) ?_
    rintro ⟨-, h, o, -, h'⟩
    cases h'
  · refine iff_of_false (fun h => hn (h ▸ P.target.mem_boundary _)) ?_
    rintro ⟨-, h, o, -, h'⟩
    cases h'

variable (H : P.graph.IsAround e half gap)

include H in
/-- The middles of the sides at a stratum. -/
theorem face_side (x : κ × Bool) {L : RibbonGraph.SheetSide} {i : Fin 3}
    (hL : L.place (e.isRight == z) = (e.isRight, i)) :
    d.region.face (.inl ((half x.1, !x.2), e.isRight)) (sideMiddlePoint i) =
      d.strips.middle ((half x.1, !x.2), L) := by
  have h := d.strips.face_sideMiddlePoint d.rises (half x.1, !x.2) L
  rw [hz _ ((H.mem_range_half _).2 ⟨_, rfl⟩), hL] at h
  exact h

include H in
theorem exists_side (j : d.region.Index) (m : Fin 3)
    (h : d.region.face j (stdSimplex.vertex m) = P.graph.thick e (1 / 2, 1 / 2, outward z)) :
    m = RibbonGraph.cornerIndex e.isRight z ∧
      ∃ x : κ × Bool, .inl ((half x.1, !x.2), e.isRight) = j := by
  obtain ⟨hm, h, o, h', rfl⟩ := (face_vertex_eq_iff hz).1 h
  obtain ⟨p, rfl⟩ := (H.mem_range_half _).1 h'
  exact ⟨hm, (p, !o), by rw [Bool.not_not]⟩

omit hz

/-- **The triangles with a corner in front of a stratum.** -/
def frontStar (hz : d.IsClear e true) :
    d.region.Star (P.graph.copy e : P.space.W) (RibbonGraph.cornerIndex e.isRight true) (κ × Bool)
      κ β where
  tri x := .inl ((half x.1, !x.2), e.isRight)
  injective_tri _ _ h := H.injective_flank (congrArg Prod.fst (Sum.inl_injective h))
  face_vertex _ := (face_vertex_eq_iff hz).2 ⟨rfl, _, _, (H.mem_range_half _).2 ⟨_, rfl⟩, rfl⟩
  exists_tri := exists_side hz H
  fst x := x.1
  snd := gap
  surjective_fst p := ⟨(p, true), rfl⟩
  surjective_snd := H.surjective_gap
  mid := H.middle d.strips true
  injective_mid := H.injective_middle _ _
  face_fst x := (face_side hz H x (RibbonGraph.place_rim _ _)).trans (H.middle_rim _ _ x)
  face_snd x := (face_side hz H x (RibbonGraph.place_stop _ _)).trans (H.middle_stop _ _ x)

/-- **The triangles with a corner behind a stratum.** -/
def backStar (hz : d.IsClear e false) :
    d.region.Star (P.graph.thick e (1 / 2, 1 / 2, -1)) (RibbonGraph.cornerIndex e.isRight false)
      (κ × Bool) β κ where
  tri x := .inl ((half x.1, !x.2), e.isRight)
  injective_tri _ _ h := H.injective_flank (congrArg Prod.fst (Sum.inl_injective h))
  face_vertex _ := (face_vertex_eq_iff hz).2 ⟨rfl, _, _, (H.mem_range_half _).2 ⟨_, rfl⟩, rfl⟩
  exists_tri := exists_side hz H
  fst := gap
  snd x := x.1
  surjective_fst := H.surjective_gap
  surjective_snd p := ⟨(p, true), rfl⟩
  mid := H.middle d.strips false ∘ Sum.swap
  injective_mid := (H.injective_middle _ _).comp (Equiv.sumComm β κ).injective
  face_fst x := (face_side hz H x (RibbonGraph.place_stop _ _)).trans (H.middle_stop _ _ x)
  face_snd x := (face_side hz H x (RibbonGraph.place_rim _ _)).trans (H.middle_rim _ _ x)

variable (d)

/-- **The four triangles with a corner in front of an arc.** -/
def arcFront (r : Fin P.graph.arcs) (hr : ∀ e o, d.rises ((r, e), o) = false) :
    d.region.Star (P.graph.copy (.inl r) : P.space.W) 1 (Bool × Bool) Bool Bool :=
  frontStar (RibbonGraph.isAround_arc r) (by rintro ⟨r, e⟩ rfl o; exact hr e o)

/-- **The four triangles with a corner behind an arc.** -/
def arcBack (r : Fin P.graph.arcs) (hr : ∀ e o, d.rises ((r, e), o) = true) :
    d.region.Star (P.graph.thick (.inl r) (1 / 2, 1 / 2, -1)) 1 (Bool × Bool) Bool Bool :=
  backStar (RibbonGraph.isAround_arc r) (by rintro ⟨r, e⟩ rfl o; exact hr e o)

/-- **The triangles with a corner in front of a coupon.** -/
def couponFront (c : Fin P.graph.coupons)
    (hc : ∀ (l : P.graph.Leg) (o : Bool), l.1 = c → d.rises (l.tip, o) = true) :
    d.region.Star (P.graph.copy (.inr c) : P.space.W) 2
      (Port (fun top => (P.graph.legs c top).length) × Bool)
      (Port fun top => (P.graph.legs c top).length) (Port fun top => (P.graph.legs c top).length) :=
  frontStar (RibbonGraph.isAround_coupon c) (by rintro _ ⟨l, rfl, hl⟩ o; exact hc l o hl)

/-- **The triangles with a corner behind a coupon.** -/
def couponBack (c : Fin P.graph.coupons)
    (hc : ∀ (l : P.graph.Leg) (o : Bool), l.1 = c → d.rises (l.tip, o) = false) :
    d.region.Star (P.graph.thick (.inr c) (1 / 2, 1 / 2, -1)) 0
      (Port (fun top => (P.graph.legs c top).length) × Bool)
      (Port fun top => (P.graph.legs c top).length) (Port fun top => (P.graph.legs c top).length) :=
  backStar (RibbonGraph.isAround_coupon c) (by rintro _ ⟨l, rfl, hl⟩ o; exact hc l o hl)

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
