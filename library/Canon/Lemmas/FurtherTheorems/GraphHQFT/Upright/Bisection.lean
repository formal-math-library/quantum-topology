/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cut
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Heights

/-!
# Upright graphs with a bead on every arc

Every arc of an upright graph is cut at a small coupon with one input and one output, its bead.  A
bead may be anywhere in its arc, and at other heights on every line of this arc.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Bisection`: beads on the arcs of an upright graph.
* `FurtherTheorems.GraphHQFT.UprightGraph.Bisection.graph`: the graph with these coupons.
* `FurtherTheorems.GraphHQFT.UprightGraph.Bisection.refinement`: it is a refinement.
-/

open Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FurtherTheory.GraphHQFT (IsThick within)
open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2}

/-- **Beads** on the arcs of an upright graph: embedded boxes whose middle thirds run on the lines
of these arcs, at the heights `height`, and which are disjoint from the graph otherwise. -/
structure Bisection (Γ : UprightGraph W) where
  /-- The thickened bead. -/
  bead : Γ.Arc → ℝ × ℝ × ℝ → W.W
  /-- The height in the arc of a point in the middle third of the bead. -/
  height : Γ.Arc → ℝ × ℝ × ℝ → ℝ
  isThick : ∀ r, IsThick W ∅ (bead r)
  height_mem : ∀ r, ∀ p ∈ box, height r p ∈ Ioo (0 : ℝ) 1
  exists_eq_arc : ∀ r, ∃ η > 0, IsHeight (height r) η ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-η) (1 + η), ∀ z ∈ Icc (-1 : ℝ) 1,
      bead r (portPlace 1 0 s, t, z) = Γ.arc r (s, height r (s, t, z), z)
  disjoint_bead : ∀ r r', r ≠ r' → Disjoint (bead r '' box) (bead r' '' box)
  disjoint_coupon : ∀ r c, Disjoint (bead r '' box) (Γ.coupon c '' box)
  eq_of_arc : ∀ r r', ∀ p ∈ box, ∀ q ∈ box, Γ.arc r p = bead r' q →
    r = r' ∧ q.1 ∈ Icc (1 / 3 : ℝ) (2 / 3)

namespace Bisection

variable {Γ : UprightGraph W} (B : Γ.Bisection)

/-- A piece of an arc: the one with its start (`true`) or that with its end. -/
abbrev _root_.FurtherTheorems.GraphHQFT.UprightGraph.Piece (Γ : UprightGraph W) : Type :=
  Γ.Arc × Bool

theorem exists_heights (x : Γ.Piece) : ∃ (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ IsHeight f ρ ∧
    (∀ p ∈ wideBox ρ, 0 < inward (!x.2) (f p)) ∧
    (∀ p ∈ wideBox ρ, |p.2.1 - level !x.2| < ρ →
      f p = B.height x.1 (p.1, level x.2 + 3 * (p.2.1 - level !x.2), p.2.2)) ∧
    ∀ p : ℝ × ℝ × ℝ, |p.2.1 - level x.2| < ρ → f p = p.2.1 := by
  obtain ⟨η, hη, hh, -⟩ := B.exists_eq_arc x.1
  exact exists_height hη hh (B.height_mem x.1) x.2

/-- The heights of a piece in its arc. -/
def heights (x : Γ.Piece) : ℝ × ℝ × ℝ → ℝ :=
  (B.exists_heights x).choose

/-- At its end the piece has the heights of the arc. -/
theorem heights_level (x : Γ.Piece) (s z : ℝ) : B.heights x (s, level x.2, z) = level x.2 := by
  obtain ⟨ρ, hρ, -, -, -, h⟩ := (B.exists_heights x).choose_spec
  exact h _ (by simpa using hρ)

/-- At its bead the piece has the heights of the bead. -/
theorem heights_not_level (x : Γ.Piece) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    B.heights x (s, level !x.2, z) = B.height x.1 (s, level x.2, z) := by
  obtain ⟨ρ, hρ, -, -, h, -⟩ := (B.exists_heights x).choose_spec
  refine (h _ (box_subset_wideBox hρ ⟨hs, level_mem _, hz⟩) (by simpa using hρ)).trans ?_
  simp

theorem strictMonoOn_heights (x : Γ.Piece) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : StrictMonoOn (fun t => B.heights x (s, t, z)) (Icc 0 1) := by
  obtain ⟨ρ, hρ, hh, -⟩ := (B.exists_heights x).choose_spec
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, (s, t, z) ∈ wideBox ρ := fun t ht =>
    box_subset_wideBox hρ ⟨hs, ht, hz⟩
  exact (hh.strictMonoOn (hb 0 (by simp)).1 (hb 0 (by simp)).2.2).mono fun t ht => (hb t ht).2.1

theorem strictMonoOn_height (r : Γ.Arc) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : StrictMonoOn (fun t => B.height r (s, t, z)) (Icc 0 1) := by
  obtain ⟨η, hη, hh, -⟩ := B.exists_eq_arc r
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, (s, t, z) ∈ wideBox η := fun t ht =>
    box_subset_wideBox hη ⟨hs, ht, hz⟩
  exact (hh.strictMonoOn (hb 0 (by simp)).1 (hb 0 (by simp)).2.2).mono fun t ht => (hb t ht).2.1

/-- The piece with the start of an arc is above the bead. -/
theorem le_heights (r : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    B.height r (p.1, 1, p.2.2) ≤ B.heights (r, true) p ∧
      (B.heights (r, true) p = B.height r (p.1, 1, p.2.2) → p.2.1 = 0) := by
  have h₀ : B.heights (r, true) (p.1, 0, p.2.2) = B.height r (p.1, 1, p.2.2) :=
    B.heights_not_level (r, true) hp.1 hp.2.2
  have hm := B.strictMonoOn_heights (r, true) hp.1 hp.2.2
  rw [← h₀]
  exact ⟨hm.monotoneOn (by simp) hp.2.1 hp.2.1.1, fun e => hm.injOn hp.2.1 (by simp) e⟩

/-- The piece with the end of an arc is below the bead. -/
theorem heights_le (r : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    B.heights (r, false) p ≤ B.height r (p.1, 0, p.2.2) ∧
      (B.heights (r, false) p = B.height r (p.1, 0, p.2.2) → p.2.1 = 1) := by
  have h₀ : B.heights (r, false) (p.1, 1, p.2.2) = B.height r (p.1, 0, p.2.2) :=
    B.heights_not_level (r, false) hp.1 hp.2.2
  have hm := B.strictMonoOn_heights (r, false) hp.1 hp.2.2
  rw [← h₀]
  exact ⟨hm.monotoneOn hp.2.1 (by simp) hp.2.1.2, fun e => hm.injOn hp.2.1 (by simp) e⟩

theorem heights_mem (x : Γ.Piece) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    B.heights x p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨r, e⟩ := x
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, B.height r (p.1, t, p.2.2) ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    B.height_mem r (p.1, t, p.2.2) ⟨hp.1, ht, hp.2.2⟩
  have hm := (B.strictMonoOn_heights (r, e) hp.1 hp.2.2).monotoneOn
  have h₁ := B.heights_level (r, e) p.1 p.2.2
  cases e
  · exact ⟨h₁.ge.trans (hm (level_mem false) hp.2.1 hp.2.1.1),
      (B.heights_le r hp).1.trans (hb 0 (by simp)).2.le⟩
  · exact ⟨(hb 1 (by simp)).1.le.trans (B.le_heights r hp).1,
      (hm hp.2.1 (level_mem true) hp.2.1.2).trans h₁.le⟩

/-- The number of inputs of a coupon. -/
def size : Γ.Coupon ⊕ Γ.Arc → ℕ :=
  Sum.elim Γ.size fun _ => 1

/-- The piece of an arc at a place on the bottom (`false`) or the top of a coupon. -/
def leg (top : Bool) : (c : Γ.Coupon ⊕ Γ.Arc) × Fin (size c) → Γ.Piece
  | ⟨.inl c, i⟩ => (Γ.leg top ⟨c, i⟩, !top)
  | ⟨.inr r, _⟩ => (r, top)

theorem injective_leg (top : Bool) : (leg (Γ := Γ) top).Injective := by
  rintro ⟨c | r, i⟩ ⟨c' | r', i'⟩ h
  · have h := Γ.injective_leg top (a₁ := ⟨c, i⟩) (a₂ := ⟨c', i'⟩) (congrArg Prod.fst h)
    cases h
    rfl
  · exact (Bool.not_ne_self top (congrArg Prod.snd h)).elim
  · exact (Bool.not_ne_self top (congrArg Prod.snd h).symm).elim
  · obtain rfl : r = r' := congrArg Prod.fst h
    obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
    rfl

theorem mem_range_leg {x : Γ.Piece} {e : Bool} :
    x ∈ range (leg !e) ↔ (x.2 = e → x.1 ∈ range (Γ.leg !e)) := by
  obtain ⟨r, e'⟩ := x
  constructor
  · rintro ⟨⟨c | r', i⟩, h⟩ rfl
    · exact ⟨⟨c, i⟩, congrArg Prod.fst h⟩
    · exact (Bool.not_ne_self _ (congrArg Prod.snd h)).elim
  · intro h
    by_cases he : e' = e
    · subst he
      obtain ⟨⟨c, i⟩, rfl⟩ := h rfl
      exact ⟨⟨.inl c, i⟩, Prod.ext rfl (Bool.not_not _)⟩
    · exact ⟨⟨.inr r, (0 : Fin 1)⟩, Prod.ext rfl (Bool.eq_not.2 he).symm⟩

/-- The thickened pieces of the arcs. -/
def piece (x : Γ.Piece) : ℝ × ℝ × ℝ → W.W :=
  Γ.arc x.1 ∘ withHeight (B.heights x)

theorem isThick_piece (x : Γ.Piece) : IsThick W {e | x ∉ range (leg !e)} (B.piece x) := by
  obtain ⟨ρ, hρ, hh, h₀, -, h₁⟩ := (B.exists_heights x).choose_spec
  refine isThick_withHeight (Γ.isThick_arc x.1) hρ hh fun i => ?_
  by_cases hi : x.2 = i
  · subst hi
    exact .inr ⟨not_congr (Iff.trans (by simp) mem_range_leg.symm), B.heights_level x⟩
  · obtain rfl : i = !x.2 := Bool.eq_not.2 (Ne.symm hi)
    exact .inl ⟨not_not.2 (mem_range_leg.2 fun h => (hi h).elim), h₀⟩

/-- The thickened coupons. -/
def coupon : Γ.Coupon ⊕ Γ.Arc → ℝ × ℝ × ℝ → W.W :=
  Sum.elim Γ.coupon B.bead

/-- A piece of an arc continues its coupon straight. -/
theorem piece_eq_coupon (top : Bool) (a : (c : Γ.Coupon ⊕ Γ.Arc) × Fin (size c)) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      B.piece (leg top a) (s, level (!top) + t, z) =
        B.coupon a.1 (portPlace (size a.1) a.2 s, level top + 3 * t, z) := by
  obtain ⟨c | r, i⟩ := a
  · obtain ⟨ρ, hρ, -, -, -, h⟩ := (B.exists_heights (Γ.leg top ⟨c, i⟩, !top)).choose_spec
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon top ⟨c, i⟩
    refine ⟨min δ ρ, lt_min hδ hρ, fun s hs z hz t ht => Eq.trans ?_
      (H s hs z hz t (ht.trans_le (min_le_left _ _)))⟩
    exact congrArg (fun t => Γ.arc _ (s, t, z)) (h _ (by
      simpa using ht.trans_le (min_le_right _ _)))
  · obtain ⟨ρ, hρ, -, -, h, -⟩ := (B.exists_heights (r, top)).choose_spec
    obtain ⟨η, hη, -, H⟩ := B.exists_eq_arc r
    refine ⟨min (η / 3) ρ, by positivity, fun s hs z hz t ht => ?_⟩
    have ht₁ := abs_lt.1 (ht.trans_le (min_le_left _ _))
    have ht₂ := abs_lt.1 (ht.trans_le (min_le_right _ _))
    obtain ⟨h₂, h₃⟩ := level_mem top
    obtain ⟨h₄, h₅⟩ := level_mem !top
    have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.2
    have hq := H s hs (level top + 3 * t) ⟨by linarith, by linarith⟩ z hz
    refine Eq.trans ?_ (hq.symm.trans (by simp only [hi]; rfl))
    refine congrArg (fun t => Γ.arc _ (s, t, z)) ((h _ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
      ⟨by linarith, by linarith⟩, by linarith [hz.1], by linarith [hz.2]⟩ ?_).trans ?_)
    · simpa using ht.trans_le (min_le_right _ _)
    · simp

/-- The pieces and the bead take up the whole arc. -/
theorem exists_heights_eq (r : Γ.Arc) {s t z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : (∃ e, ∃ u ∈ Icc (0 : ℝ) 1, B.heights (r, e) (s, u, z) = t) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, B.height r (s, u, z) = t := by
  have key : ∀ {h : ℝ × ℝ × ℝ → ℝ} {η : ℝ}, 0 < η → IsHeight h η →
      Icc (h (s, 0, z)) (h (s, 1, z)) ⊆ (fun u => h (s, u, z)) '' Icc 0 1 := fun hη hh =>
    intermediate_value_Icc zero_le_one <| hh.contDiffOn.continuousOn.comp
      (f := fun u => (s, u, z)) (by fun_prop) fun u hu => box_subset_wideBox hη ⟨hs, hu, hz⟩
  obtain ⟨η, hη, hh, -⟩ := B.exists_eq_arc r
  obtain ⟨ρ, hρ, hh₀, -⟩ := (B.exists_heights (r, false)).choose_spec
  obtain ⟨ρ', hρ', hh₁, -⟩ := (B.exists_heights (r, true)).choose_spec
  rcases le_total t (B.height r (s, 0, z)) with h₂ | h₂
  · exact .inl ⟨false, key hρ hh₀ ⟨(B.heights_level (r, false) s z).trans_le ht.1,
      h₂.trans_eq (B.heights_not_level (r, false) hs hz).symm⟩⟩
  rcases le_total t (B.height r (s, 1, z)) with h₃ | h₃
  · exact .inr (key hη hh ⟨h₂, h₃⟩)
  · exact .inl ⟨true, key hρ' hh₁ ⟨(B.heights_not_level (r, true) hs hz).trans_le h₃,
      ht.2.trans_eq (B.heights_level (r, true) s z).symm⟩⟩

theorem withHeight_mem (x : Γ.Piece) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    withHeight (B.heights x) p ∈ box :=
  ⟨hp.1, B.heights_mem x hp, hp.2.2⟩

theorem piece_disjoint {x x' : Γ.Piece} (hx : x ≠ x') :
    Disjoint (B.piece x '' box) (B.piece x' '' box) := by
  have key : ∀ r, Disjoint (B.piece (r, true) '' box) (B.piece (r, false) '' box) := by
    refine fun r => disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have h := (Γ.isThick_arc _).injOn_box (B.withHeight_mem _ hq) (B.withHeight_mem _ hp) e
    obtain ⟨h₁, h₂, h₃⟩ : q.1 = p.1 ∧ B.heights (r, false) q = B.heights (r, true) p ∧
      q.2.2 = p.2.2 := by simpa [withHeight] using h
    have h₄ := (B.heights_le r hq).1
    rw [h₁, h₂, h₃] at h₄
    exact ((B.le_heights r hp).1.trans h₄).not_gt
      (B.strictMonoOn_height r hp.1 hp.2.2 (by simp) (by simp) one_pos)
  obtain ⟨r, e⟩ := x
  obtain ⟨r', e'⟩ := x'
  by_cases h : r = r'
  · subst h
    have he : e ≠ e' := fun he => hx (congrArg (Prod.mk r) he)
    cases e <;> cases e'
    exacts [(he rfl).elim, (key r).symm, key r, (he rfl).elim]
  · refine (Γ.arc_disjoint _ _ h).mono ?_ ?_ <;> rintro _ ⟨p, hp, rfl⟩
    exacts [⟨_, B.withHeight_mem (r, e) hp, rfl⟩, ⟨_, B.withHeight_mem (r', e') hp, rfl⟩]

/-- A point of an arc on a bead is in its middle third. -/
theorem exists_of_arc {r r' : Γ.Arc} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (e : Γ.arc r p = B.bead r' q) :
    r = r' ∧ q = (portPlace 1 0 p.1, q.2.1, p.2.2) ∧ p.2.1 = B.height r' (p.1, q.2.1, p.2.2) := by
  obtain ⟨rfl, hq₁, hq₂⟩ := B.eq_of_arc _ _ p hp q hq e
  obtain ⟨η, hη, -, H⟩ := B.exists_eq_arc r
  have hs : 3 * q.1 - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have H := H _ hs q.2.1 ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩ q.2.2 hq.2.2
  rw [show portPlace 1 0 (3 * q.1 - 1) = q.1 by norm_num [portPlace]] at H
  have h := (Γ.isThick_arc _).injOn_box hp
    (show (_, B.height r _, _) ∈ box from ⟨hs, Ioo_subset_Icc_self (B.height_mem r
      (3 * q.1 - 1, q.2.1, q.2.2) ⟨hs, hq.2⟩), hq.2.2⟩) (e.trans H)
  obtain ⟨h₁, h⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h
  refine ⟨rfl, Prod.ext ?_ (Prod.ext rfl h₃.symm), ?_⟩
  · rw [h₁]
    norm_num [portPlace]
  · rw [h₁, h₃]
    exact h₂

/-- A piece of an arc meets a coupon only where it starts or ends. -/
theorem piece_coupon (x : Γ.Piece) (c : Γ.Coupon ⊕ Γ.Arc) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (e : B.piece x p = B.coupon c q) :
    ∃ top i, leg top ⟨c, i⟩ = x ∧ p.2.1 = level !top := by
  obtain ⟨r, e'⟩ := x
  rcases c with c | r'
  · have hm := (B.strictMonoOn_heights (r, e') hp.1 hp.2.2).injOn
    obtain ⟨top, i, hi, ht⟩ := Γ.arc_coupon _ _ _ (B.withHeight_mem (r, e') hp) _ hq e
    replace ht : B.heights (r, e') p = level !top := ht
    obtain rfl | rfl : e' = top ∨ e' = !top := by cases e' <;> cases top <;> simp
    · have hb := B.height_mem r (p.1, level e', p.2.2) ⟨hp.1, level_mem _, hp.2.2⟩
      cases e'
      · exact (((B.heights_le r hp).1.trans_lt hb.2).ne ht).elim
      · exact ((hb.1.trans_le (B.le_heights r hp).1).ne' ht).elim
    · exact ⟨top, i, congrArg (·, !top) hi, hm hp.2.1 (level_mem _)
        (ht.trans (B.heights_level (r, !top) _ _).symm)⟩
  · obtain ⟨rfl, -, h⟩ := B.exists_of_arc (B.withHeight_mem (r, e') hp) hq e
    replace h : B.heights (r, e') p = B.height r (p.1, q.2.1, p.2.2) := h
    have hm := (B.strictMonoOn_height r hp.1 hp.2.2).monotoneOn
    refine ⟨e', (0 : Fin 1), rfl, ?_⟩
    cases e'
    · exact (B.heights_le r hp).2 (le_antisymm (B.heights_le r hp).1
        ((hm (by simp) hq.2.1 hq.2.1.1).trans h.ge))
    · exact (B.le_heights r hp).2 (le_antisymm (h.trans_le (hm hq.2.1 (by simp) hq.2.1.2))
        (B.le_heights r hp).1)

/-- **The graph with the beads as coupons.** -/
def graph : UprightGraph W where
  Arc := Γ.Piece
  Coupon := Γ.Coupon ⊕ Γ.Arc
  finite_arc := inferInstance
  finite_coupon := inferInstance
  size := size
  size_pos c := by
    cases c
    exacts [Γ.size_pos _, one_pos]
  leg := leg
  injective_leg := injective_leg
  arc := B.piece
  coupon := B.coupon
  isThick_coupon c := by
    cases c
    exacts [Γ.isThick_coupon _, B.isThick _]
  isThick_arc := B.isThick_piece
  arc_eq_coupon := B.piece_eq_coupon
  coupon_disjoint := by
    rintro (c | r) (c' | r') h
    exacts [Γ.coupon_disjoint c c' fun e => h (congrArg Sum.inl e), (B.disjoint_coupon r' c).symm,
      B.disjoint_coupon r c', B.disjoint_bead r r' fun e => h (congrArg Sum.inr e)]
  arc_disjoint x x' := B.piece_disjoint
  arc_coupon x c p hp q hq := B.piece_coupon x c hp hq

/-- Every arc of this graph meets a bead. -/
theorem isTied : B.graph.IsTied := fun x => ⟨x.2, ⟨.inr x.1, (0 : Fin 1)⟩, rfl⟩

/-- A free end of a piece of an arc is one of the arc. -/
theorem piece_free {x : Γ.Piece} {e : Bool} (hx : x ∉ range (B.graph.leg !e)) : x.2 = e ∧
    x.1 ∉ range (Γ.leg !e) ∧ ∀ s z, B.piece x (s, level e, z) = Γ.arc x.1 (s, level e, z) := by
  obtain ⟨h₁, h₂⟩ := Classical.not_imp.1 (mt mem_range_leg.2 hx)
  subst h₁
  exact ⟨rfl, h₂, fun s z => congrArg (fun t => Γ.arc x.1 (s, t, z)) (B.heights_level x s z)⟩

/-- The lines of an arc are on those of its pieces and of its bead. -/
theorem exists_arc_eq (r : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (∃ e, ∃ u ∈ Icc (0 : ℝ) 1, B.piece (r, e) (p.1, u, p.2.2) = Γ.arc r p) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, B.bead r (portPlace 1 0 p.1, u, p.2.2) = Γ.arc r p := by
  obtain ⟨e, u, hu, h⟩ | ⟨u, hu, h⟩ := B.exists_heights_eq r hp.1 hp.2.1 hp.2.2
  · exact .inl ⟨e, u, hu, congrArg (fun t => Γ.arc r (p.1, t, p.2.2)) h⟩
  · obtain ⟨η, hη, -, H⟩ := B.exists_eq_arc r
    refine .inr ⟨u, hu, ?_⟩
    rw [H p.1 hp.1 u ⟨by linarith [hu.1], by linarith [hu.2]⟩ p.2.2 hp.2.2, h]

/-- The graph with beads contains the graph. -/
theorem support_subset : Γ.support ⊆ B.graph.support := by
  rintro _ (h | h)
  · obtain ⟨c, h⟩ := mem_iUnion.1 h
    exact .inl (mem_iUnion.2 ⟨.inl c, h⟩)
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h
    have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨e, u, hu, h⟩ | ⟨u, hu, h⟩ :=
      B.exists_arc_eq r (p := (1 / 2, t, 0)) ⟨hs, ht, by norm_num⟩
    · exact .inr (mem_iUnion.2 ⟨(r, e), (1 / 2, u, 0), ⟨rfl, hu, rfl⟩, h⟩)
    · exact .inl (mem_iUnion.2 ⟨.inr r, (portPlace 1 0 (1 / 2), u, 0),
        ⟨portPlace_mem (0 : Fin 1) hs, hu, rfl⟩, h⟩)

/-- **The graph with beads is a refinement.** -/
def refinement : B.graph.Refinement Γ id where
  continuous := continuous_id
  injective := injective_id
  mapsTo_boundary := mapsTo_id _
  mapsTo_support := B.support_subset
  arc := Prod.fst
  coupon := .inl
  injective_coupon := Sum.inl_injective
  size_eq _ := rfl
  arc_leg _ _ _ := rfl
  coupon_eq _ _ _ := rfl
  arc_eq x q hq := ⟨_, B.heights_mem x hq, rfl⟩
  size_inserted := by
    rintro (c | b) h
    exacts [(h ⟨c, rfl⟩).elim, rfl]
  arc_inserted := by
    rintro (c | b) h i i'
    exacts [(h ⟨c, rfl⟩).elim, rfl]
  coupon_inserted := by
    rintro (c | r) h i s hs t ht z hz
    · exact (h ⟨c, rfl⟩).elim
    · obtain ⟨η, hη, -, H⟩ := B.exists_eq_arc r
      exact ⟨_, Ioo_subset_Icc_self (B.height_mem r (s, t, z) ⟨hs, ht, hz⟩),
        H s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz⟩

end Bisection

end FurtherTheorems.GraphHQFT.UprightGraph

end
