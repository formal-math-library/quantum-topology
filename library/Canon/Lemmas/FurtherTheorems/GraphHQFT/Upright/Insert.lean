/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Box
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Splice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Coupons inserted in an upright graph

A coupon with one input and one output is inserted in an arc near one of its ends.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Beads`: coupons on the arcs of an upright graph.
* `FurtherTheorems.GraphHQFT.UprightGraph.Beads.graph`: the graph with these coupons.
* `FurtherTheorems.GraphHQFT.UprightGraph.Beads.refinement`: it refines the graph.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FurtherTheory.GraphHQFT.RibbonGraph (level_mem portPlace_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- Two increasing functions are joined between `0` and `1`. -/
theorem exists_joinHeight {f : Bool → ℝ → ℝ} (hf : ∀ e, ContDiff ℝ ∞ (f e))
    (hd : ∀ e t, 0 < deriv (f e) t) (h : f false 0 < f true 1) : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
    (∀ t, 0 < deriv τ t) ∧ ∃ δ > 0, ∀ e t, |t| < δ → τ (level e + t) = f e (level e + t) := by
  set d := f true 1 - f false 0 with hd'
  have hd₀ : 0 < d := sub_pos.2 h
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1
    ((hf false).continuous.continuousAt.eventually_lt_const
      (show f false 0 < f false 0 + d / 4 by linarith))
  obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.1
    ((hf true).continuous.continuousAt.eventually_const_lt
      (show f true 1 - d / 4 < f true 1 by linarith))
  obtain ⟨c, hc, hca, hcb, hc₁⟩ : ∃ c > 0, 2 * c < a ∧ 2 * c < b ∧ 2 * c < 1 / 4 := by
    refine ⟨min (min a b) (1 / 4) / 3, by positivity, ?_, ?_, ?_⟩
    · have := (min_le_left (min a b) (1 / 4)).trans (min_le_left a b)
      linarith
    · have := (min_le_left (min a b) (1 / 4)).trans (min_le_right a b)
      linarith
    · have := min_le_right (min a b) (1 / 4 : ℝ)
      linarith
  have hm : ∀ t, HasDerivAt (fun t : ℝ => f false 0 + d / 4 + d / 2 * t) (d / 2) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (d / 2)).const_add (f false 0 + d / 4)
  obtain ⟨φ, hφ, hφd, hφ₀, hφ₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := c) (b := 2 * c) (f₀ := f false) (f₁ := fun t => f false 0 + d / 4 + d / 2 * t)
    (by linarith) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) (hf false).contDiffOn
    (by fun_prop) (fun t _ => hd false t) (fun t _ => by rw [(hm t).deriv]; positivity)
    fun t ht => by
      have := ha' (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      have := mul_nonneg (half_pos hd₀).le (hc.le.trans ht.1)
      linarith
  obtain ⟨τ, hτ, hτd, hτ₀, hτ₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 - 2 * c) (b := 1 - c) (f₀ := φ) (f₁ := f true)
    (by linarith) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) hφ.contDiffOn
    (hf true).contDiffOn (fun t _ => hφd t) (fun t _ => hd true t)
    fun t ht => by
      have := hb' (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      have : d / 2 * t ≤ d / 2 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) (half_pos hd₀).le
      rw [hφ₁ t (by linarith [ht.1])]
      linarith
  refine ⟨τ, hτ, hτd, c, hc, fun e t ht => ?_⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  cases e
  · have h₀ : level false = 0 := rfl
    rw [h₀, zero_add, hτ₀ _ (by linarith), hφ₀ _ (by linarith)]
  · have h₀ : level true = 1 := rfl
    exact hτ₁ _ (by linarith)

namespace UprightGraph

variable {W : HQFT.Cobordism.{0} 2}

/-- **Coupons on the arcs** of an upright graph, each with one input and one output and near one end
of an arc. -/
structure Beads (Γ : UprightGraph W) where
  /-- The ends near which there is a coupon. -/
  tips : Set (Γ.Arc × Bool)
  /-- The thickened coupon. -/
  coupon : tips → ℝ × ℝ × ℝ → W.W
  isThick : ∀ i, IsThick W ∅ (coupon i)
  /-- The height in the arc of a level of the coupon. -/
  height : tips → ℝ → ℝ
  contDiff_height : ∀ i, ContDiff ℝ ∞ (height i)
  deriv_height_pos : ∀ i t, 0 < deriv (height i) t
  height_mem : ∀ i e, inward i.1.2 (height i (level e)) ∈ Ioo (0 : ℝ) (1 / 2)
  /-- The arc passes the middle third of the coupon. -/
  coupon_eq : ∀ i, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Ioo (-δ) (1 + δ),
    coupon i (portPlace 1 0 s, t, z) = Γ.arc i.1.1 (s, height i t, z)
  disjoint : ∀ i j, i ≠ j → Disjoint (coupon i '' box) (coupon j '' box)
  disjoint_coupon : ∀ i c, Disjoint (coupon i '' box) (Γ.coupon c '' box)
  exists_of_arc_eq : ∀ r i, ∀ p ∈ box, ∀ q ∈ box, Γ.arc r p = coupon i q →
    i.1.1 = r ∧ ∃ t ∈ Icc (0 : ℝ) 1, p.2.1 = height i t

namespace Beads

variable {Γ : UprightGraph W} (B : Γ.Beads)

instance : Finite B.tips :=
  Subtype.finite

/-- The arcs between the coupons: what is left of an arc, and its pieces at the ends near which a
coupon is inserted. -/
abbrev Piece : Type :=
  Γ.Arc ⊕ B.tips

/-- The arc of which an arc is a piece. -/
def base : B.Piece → Γ.Arc :=
  Sum.elim id fun i => i.1.1

/-- The piece at the bottom (`false`) or the top of a new coupon. -/
def side (i : B.tips) (top : Bool) : B.Piece :=
  if i.1.2 = top then .inr i else .inl i.1.1

theorem base_side (i : B.tips) (top : Bool) : B.base (B.side i top) = i.1.1 := by
  rw [side]
  split_ifs <;> rfl

open scoped Classical in
/-- The new coupon at an end of a piece. -/
def neighbour (r : B.Piece) (e : Bool) : Option B.tips :=
  if h : ∃ i, B.side i (!e) = r then some h.choose else none

theorem injective_side (top : Bool) : Function.Injective (B.side · top) := by
  intro i j h
  simp only [side] at h
  split_ifs at h with hi hj hj
  · exact Sum.inr_injective h
  · exact Subtype.ext (Prod.ext (Sum.inl_injective h) (by
      rw [Bool.eq_not.2 hi, Bool.eq_not.2 hj]))

theorem neighbour_eq_some {r : B.Piece} {e : Bool} {i : B.tips} :
    B.neighbour r e = some i ↔ B.side i (!e) = r := by
  rw [neighbour]
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun hi => hi ▸ h.choose_spec, fun hi => B.injective_side _ (h.choose_spec.trans hi.symm)⟩
  · simp only [false_iff]
    exact fun hi => h ⟨i, hi⟩

/-- The height in the arc near an end of a piece. -/
def germ (r : B.Piece) (e : Bool) : ℝ → ℝ :=
  (B.neighbour r e).elim id fun i t => B.height i (level (!e) + 3 * (t - level e))

theorem germ_of_none {r : B.Piece} {e : Bool} (h : B.neighbour r e = none) : B.germ r e = id := by
  rw [germ, h]
  rfl

theorem germ_of_side {r : B.Piece} {e : Bool} {i : B.tips} (h : B.side i (!e) = r) (t : ℝ) :
    B.germ r e t = B.height i (level (!e) + 3 * (t - level e)) := by
  rw [germ, B.neighbour_eq_some.2 h]
  rfl

theorem contDiff_germ (r : B.Piece) (e : Bool) : ContDiff ℝ ∞ (B.germ r e) := by
  rw [germ]
  cases B.neighbour r e with
  | none => exact contDiff_id
  | some i => exact (B.contDiff_height i).comp (by fun_prop)

theorem deriv_germ_pos (r : B.Piece) (e : Bool) (t : ℝ) : 0 < deriv (B.germ r e) t := by
  rw [germ]
  cases B.neighbour r e with
  | none => simp
  | some i =>
    have h : HasDerivAt (fun t : ℝ => level (!e) + 3 * (t - level e)) 3 t := by
      simpa using (((hasDerivAt_id t).sub_const (level e)).const_mul 3).const_add (level !e)
    have h' := ((B.contDiff_height i).differentiable (by simp)
      (level (!e) + 3 * (t - level e))).hasDerivAt.comp t h
    exact h'.deriv ▸ mul_pos (B.deriv_height_pos i _) three_pos

theorem height_mem_Ioo (i : B.tips) (e : Bool) : B.height i (level e) ∈ Ioo (0 : ℝ) 1 := by
  have h := B.height_mem i e
  cases hi : i.1.2 <;> rw [hi] at h
  · exact ⟨h.1, h.2.trans one_half_lt_one⟩
  · have h₁ : 0 < 1 - B.height i (level e) := h.1
    have h₂ : 1 - B.height i (level e) < 1 / 2 := h.2
    constructor <;> linarith

theorem germ_level {r : B.Piece} {e : Bool} {i : B.tips} (h : B.side i (!e) = r) :
    B.germ r e (level e) = B.height i (level !e) := by
  rw [B.germ_of_side h, sub_self, mul_zero, add_zero]

theorem germ_mem_Ioo {r : B.Piece} {e : Bool} (h : B.neighbour r e ≠ none) :
    B.germ r e (level e) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
  exact B.germ_level (B.neighbour_eq_some.1 hi) ▸ B.height_mem_Ioo i _

theorem germ_lt_germ (r : B.Piece) : B.germ r false 0 < B.germ r true 1 := by
  have h₀ : level false = 0 := rfl
  have h₁ : level true = 1 := rfl
  by_cases hl : B.neighbour r false = none
  · rw [B.germ_of_none hl]
    by_cases hu : B.neighbour r true = none
    · rw [B.germ_of_none hu]
      exact zero_lt_one
    · exact h₁ ▸ (B.germ_mem_Ioo hu).1
  · by_cases hu : B.neighbour r true = none
    · rw [B.germ_of_none hu]
      exact h₀ ▸ (B.germ_mem_Ioo hl).2
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hl
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hu
      have hi := B.neighbour_eq_some.1 hi
      have hj := B.neighbour_eq_some.1 hj
      have hij : i.1.2 = false ∧ j.1.2 = true := by
        have h := hi.trans hj.symm
        simp only [side] at h
        split_ifs at h with hi hj hj
        · cases h
          exact absurd (hi.symm.trans hj) (by simp)
        · exact ⟨by simpa using hi, by simpa using hj⟩
      have m₁ := B.height_mem i true
      have m₂ := B.height_mem j false
      rw [hij.1] at m₁
      rw [hij.2] at m₂
      have m₁ : B.height i (level true) < 1 / 2 := m₁.2
      have m₂ : 1 - B.height j (level false) < 1 / 2 := m₂.2
      refine (B.germ_level hi).trans_lt (lt_of_lt_of_eq ?_ (B.germ_level hj).symm)
      simp only [Bool.not_false, Bool.not_true]
      linarith

/-- The height in the arc along a piece. -/
def pieceHeight (r : B.Piece) : ℝ → ℝ :=
  (exists_joinHeight (B.contDiff_germ r) (B.deriv_germ_pos r) (B.germ_lt_germ r)).choose

theorem contDiff_pieceHeight (r : B.Piece) : ContDiff ℝ ∞ (B.pieceHeight r) :=
  (exists_joinHeight (B.contDiff_germ r) (B.deriv_germ_pos r) (B.germ_lt_germ r)).choose_spec.1

theorem deriv_pieceHeight_pos (r : B.Piece) (t : ℝ) : 0 < deriv (B.pieceHeight r) t :=
  (exists_joinHeight (B.contDiff_germ r) (B.deriv_germ_pos r) (B.germ_lt_germ r)).choose_spec.2.1 t

theorem strictMono_pieceHeight (r : B.Piece) : StrictMono (B.pieceHeight r) :=
  strictMono_of_deriv_pos (B.deriv_pieceHeight_pos r)

theorem exists_pieceHeight_eq (r : B.Piece) : ∃ δ > 0, ∀ e t, |t| < δ →
    B.pieceHeight r (level e + t) = B.germ r e (level e + t) :=
  (exists_joinHeight (B.contDiff_germ r) (B.deriv_germ_pos r) (B.germ_lt_germ r)).choose_spec.2.2

theorem pieceHeight_level (r : B.Piece) (e : Bool) :
    B.pieceHeight r (level e) = B.germ r e (level e) := by
  obtain ⟨δ, hδ, h⟩ := B.exists_pieceHeight_eq r
  simpa using h e 0 (by simpa using hδ)

theorem pieceHeight_of_none {r : B.Piece} {e : Bool} (h : B.neighbour r e = none) :
    B.pieceHeight r (level e) = level e := by
  rw [pieceHeight_level, B.germ_of_none h, id]

theorem pieceHeight_level_mem (r : B.Piece) (e : Bool) :
    B.pieceHeight r (level e) ∈ Icc (0 : ℝ) 1 := by
  by_cases h : B.neighbour r e = none
  · rw [B.pieceHeight_of_none h]
    exact level_mem e
  · rw [B.pieceHeight_level]
    exact Ioo_subset_Icc_self (B.germ_mem_Ioo h)

theorem pieceHeight_mem (r : B.Piece) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    B.pieceHeight r t ∈ Icc (0 : ℝ) 1 :=
  ⟨(B.pieceHeight_level_mem r false).1.trans ((B.strictMono_pieceHeight r).monotone ht.1),
    ((B.strictMono_pieceHeight r).monotone ht.2).trans (B.pieceHeight_level_mem r true).2⟩

/-- The arc of the new graph. -/
def arc (r : B.Piece) : ℝ × ℝ × ℝ → W.W :=
  Γ.arc (B.base r) ∘ lift (B.pieceHeight r)

/-- A piece is a thick box, with its ends on the boundary if there is no coupon. -/
theorem isThick_arc (r : B.Piece) :
    IsThick W {e | B.base r ∉ range (Γ.leg !e) ∧ B.neighbour r e = none} (B.arc r) := by
  obtain ⟨U, hU, hbU, H⟩ := exists_isThick_comp (Γ.isThick_arc (B.base r))
  have hc := (B.contDiff_pieceHeight r).continuous
  have hm := B.strictMono_pieceHeight r
  set V : Set (ℝ × ℝ × ℝ) := {p | (B.neighbour r false ≠ none → 0 < B.pieceHeight r p.2.1) ∧
    (B.neighbour r true ≠ none → B.pieceHeight r p.2.1 < 1)} with hV
  have ho : ∀ {P : Prop} {q : ℝ × ℝ × ℝ → Prop}, IsOpen {p | q p} → IsOpen {p | P → q p} := by
    intro P q h
    by_cases hP : P <;> simp [hP, h]
  have hVo : IsOpen V := (ho (isOpen_lt continuous_const (hc.comp (by fun_prop)))).inter
    (ho (isOpen_lt (hc.comp (by fun_prop)) continuous_const))
  have hpos : ∀ {e}, B.neighbour r e ≠ none → B.pieceHeight r (level e) ∈ Ioo (0 : ℝ) 1 :=
    fun h => B.pieceHeight_level r _ ▸ B.germ_mem_Ioo h
  refine H hVo (fun p hp => ⟨fun h => (hpos h).1.trans_le (hm.monotone hp.2.1.1),
    fun h => (hm.monotone hp.2.1.2).trans_lt (hpos h).2⟩)
    (contDiff_lift (B.contDiff_pieceHeight r)).contDiffOn ?_ (fun p _ => ?_) ?_ ?_
  · rintro ⟨s, t, z⟩ - ⟨s', t', z'⟩ - h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    exact congrArg (fun t => (s, t, z)) (hm.injective h)
  · rw [det_fderiv_lift (B.contDiff_pieceHeight r)]
    exact B.deriv_pieceHeight_pos r _
  · exact fun p hp => hbU ⟨hp.1, B.pieceHeight_mem r hp.2.1, hp.2.2⟩
  · rintro p ⟨hpV, hp⟩
    have key : ∀ e, B.base r ∉ range (Γ.leg !e) → B.neighbour r e = none →
        B.pieceHeight r (level e) = level e ∧ (e = false → 0 ≤ p.2.1) ∧ (e = true → p.2.1 ≤ 1) :=
      fun e he h => ⟨B.pieceHeight_of_none h, by rintro rfl; exact hp.1 ⟨he, h⟩,
        by rintro rfl; exact hp.2 ⟨he, h⟩⟩
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · by_cases hn : B.neighbour r false = none
      · obtain ⟨h₁, h₂, -⟩ := key false h hn
        exact h₁.ge.trans (hm.monotone (h₂ rfl))
      · exact (hpV.1 hn).le
    · by_cases hn : B.neighbour r true = none
      · obtain ⟨h₁, -, h₂⟩ := key true h hn
        exact (hm.monotone (h₂ rfl)).trans h₁.le
      · exact (hpV.2 hn).le
    · constructor
      · rintro ⟨e, he, h⟩
        have hn : B.neighbour r e = none := by
          by_contra hn
          cases e
          · exact (hpV.1 hn).ne' h
          · exact (hpV.2 hn).ne h
        exact ⟨e, ⟨he, hn⟩, hm.injective (h.trans (B.pieceHeight_of_none hn).symm)⟩
      · rintro ⟨e, ⟨he, hn⟩, h⟩
        exact ⟨e, he, (congrArg _ h).trans (B.pieceHeight_of_none hn)⟩

/-- The coupons and the new coupons. -/
abbrev Coupon : Type :=
  Γ.Coupon ⊕ B.tips

/-- The number of inputs, and of outputs, of a coupon. -/
def size : B.Coupon → ℕ :=
  Sum.elim Γ.size fun _ => 1

theorem side_eq_inl {i : B.tips} {top : Bool} {r : Γ.Arc} (h : B.side i top = .inl r) :
    i.1 = (r, !top) := by
  rw [side] at h
  split_ifs at h with hi
  exact Prod.ext (Sum.inl_injective h) (Bool.eq_not.2 hi)

/-- What is left of an arc meets the new coupons near its ends. -/
theorem neighbour_inl_eq_none_iff {r : Γ.Arc} {e : Bool} :
    B.neighbour (.inl r) e = none ↔ (r, e) ∉ B.tips := by
  rw [← not_iff_not, not_not, ← ne_eq, Option.ne_none_iff_exists']
  simp only [B.neighbour_eq_some]
  constructor
  · rintro ⟨i, hi⟩
    have h := B.side_eq_inl hi
    rw [Bool.not_not] at h
    exact h ▸ i.2
  · exact fun h => ⟨⟨(r, e), h⟩, if_neg (Bool.not_ne_self e).symm⟩

/-- The piece between a new coupon and the end near which it is inserted meets it at its other end
only. -/
theorem neighbour_inr_eq_none_iff {i : B.tips} {e : Bool} :
    B.neighbour (.inr i) e = none ↔ i.1.2 = e := by
  rw [← not_iff_not, ← ne_eq, Option.ne_none_iff_exists', ← ne_eq, ← Bool.eq_not]
  simp only [B.neighbour_eq_some]
  refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨i, if_pos h⟩⟩
  rw [side] at hj
  split_ifs at hj with h
  exact Sum.inr_injective hj ▸ h

open scoped Classical in
/-- The piece at an end of an arc. -/
def tip (r : Γ.Arc) (e : Bool) : B.Piece :=
  if h : (r, e) ∈ B.tips then .inr ⟨(r, e), h⟩ else .inl r

theorem tip_of_notMem {r : Γ.Arc} {e : Bool} (h : (r, e) ∉ B.tips) : B.tip r e = .inl r :=
  dif_neg h

theorem base_tip (r : Γ.Arc) (e : Bool) : B.base (B.tip r e) = r := by
  rw [tip]
  split_ifs <;> rfl

theorem neighbour_tip (r : Γ.Arc) (e : Bool) : B.neighbour (B.tip r e) e = none := by
  rw [tip]
  split_ifs with h
  exacts [B.neighbour_inr_eq_none_iff.2 rfl, B.neighbour_inl_eq_none_iff.2 h]

theorem tip_base {r : B.Piece} {e : Bool} (h : B.neighbour r e = none) :
    B.tip (B.base r) e = r := by
  rcases r with r | i
  · exact B.tip_of_notMem (B.neighbour_inl_eq_none_iff.1 h)
  · obtain rfl := B.neighbour_inr_eq_none_iff.1 h
    exact dif_pos i.2

/-- The piece at a place on the bottom (`false`) or the top of a coupon. -/
def leg (top : Bool) : (c : B.Coupon) × Fin (B.size c) → B.Piece
  | ⟨.inl c, i⟩ => B.tip (Γ.leg top ⟨c, i⟩) !top
  | ⟨.inr i, _⟩ => B.side i top

theorem tip_ne_side (top : Bool) (r : Γ.Arc) (i : B.tips) : B.tip r (!top) ≠ B.side i top :=
  fun h => Option.eq_none_iff_forall_ne_some.1 (B.neighbour_tip r !top) i
    (B.neighbour_eq_some.2 (by rw [Bool.not_not, h]))

theorem injective_leg (top : Bool) : (B.leg top).Injective := by
  rintro ⟨c | i, j⟩ ⟨c' | i', j'⟩ h
  · have h := congrArg B.base h
    simp only [leg, base_tip] at h
    cases Γ.injective_leg top h
    rfl
  · exact (B.tip_ne_side top _ _ h).elim
  · exact (B.tip_ne_side top _ _ h.symm).elim
  · obtain rfl := B.injective_side top h
    exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) j j')

theorem mem_range_leg {r : B.Piece} {e : Bool} :
    r ∈ range (B.leg !e) ↔ B.base r ∈ range (Γ.leg !e) ∨ B.neighbour r e ≠ none := by
  constructor
  · rintro ⟨⟨c | i, j⟩, rfl⟩
    exacts [.inl ⟨_, (B.base_tip _ _).symm⟩,
      .inr (Option.ne_none_iff_exists'.2 ⟨i, B.neighbour_eq_some.2 rfl⟩)]
  · intro h
    by_cases hn : B.neighbour r e = none
    · obtain ⟨⟨c, j⟩, h⟩ := h.resolve_right (not_not.2 hn)
      refine ⟨⟨.inl c, j⟩, (congrArg (B.tip · !!e) h).trans ?_⟩
      rw [Bool.not_not, B.tip_base hn]
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hn
      exact ⟨⟨.inr i, (0 : Fin 1)⟩, B.neighbour_eq_some.1 hi⟩

theorem pieceHeight_side (i : B.tips) (top : Bool) :
    B.pieceHeight (B.side i top) (level !top) = B.height i (level top) := by
  rw [pieceHeight_level, B.germ_level (i := i) (by rw [Bool.not_not]), Bool.not_not]

theorem strictMono_height (i : B.tips) : StrictMono (B.height i) :=
  strictMono_of_deriv_pos (B.deriv_height_pos i)

theorem eq_level {r : B.Piece} {e : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : B.pieceHeight r t = level e) : B.neighbour r e = none ∧ t = level e := by
  have hm := B.strictMono_pieceHeight r
  have hn : B.neighbour r e = none := by
    by_contra hn
    have hp := B.germ_mem_Ioo hn
    rw [← pieceHeight_level] at hp
    cases e
    · exact (hp.1.trans_le (hm.monotone ht.1)).ne' h
    · exact ((hm.monotone ht.2).trans_lt hp.2).ne h
  exact ⟨hn, hm.injective (h.trans (B.pieceHeight_of_none hn).symm)⟩

theorem height_lt {i : B.tips} (hi : i.1.2 = false) {u : ℝ} (hu : u ≤ 1) :
    B.height i u < 1 / 2 := by
  have h := (B.height_mem i true).2
  rw [hi] at h
  exact ((B.strictMono_height i).monotone hu).trans_lt h

theorem lt_height {i : B.tips} (hi : i.1.2 = true) {u : ℝ} (hu : 0 ≤ u) :
    1 / 2 < B.height i u := by
  have h := (B.height_mem i false).2
  rw [hi] at h
  have h : 1 - B.height i 0 < 1 / 2 := h
  have := (B.strictMono_height i).monotone hu
  linarith

theorem pieceHeight_inr_lt {j : B.tips} (hj : j.1.2 = false) {t : ℝ} (ht : t ≤ 1) :
    B.pieceHeight (.inr j) t < 1 / 2 := by
  have h := B.pieceHeight_side j false
  rw [side, if_pos hj] at h
  exact ((B.strictMono_pieceHeight _).monotone ht).trans_lt
    (h.trans_lt (B.height_lt hj zero_le_one))

theorem lt_pieceHeight_inr {j : B.tips} (hj : j.1.2 = true) {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 < B.pieceHeight (.inr j) t := by
  have h := B.pieceHeight_side j true
  rw [side, if_pos hj] at h
  exact ((B.lt_height hj zero_le_one).trans_eq h.symm).trans_le
    ((B.strictMono_pieceHeight _).monotone ht)

/-- A piece of the arc of a new coupon is next to it or the piece at the other end. -/
theorem side_or {r : B.Piece} {i : B.tips} (hr : B.base r = i.1.1) :
    (∃ top, B.side i top = r) ∨ ∃ j, r = .inr j ∧ j.1.2 = !i.1.2 := by
  rcases r with r | j
  · exact .inl ⟨!i.1.2, (if_neg (by simp)).trans (congrArg Sum.inl hr.symm)⟩
  · by_cases h : j.1.2 = i.1.2
    · obtain rfl : j = i := Subtype.ext (Prod.ext hr h)
      exact .inl ⟨j.1.2, if_pos rfl⟩
    · exact .inr ⟨j, rfl, Bool.eq_not.2 h⟩

/-- A piece that passes the heights of a new coupon ends or starts there. -/
theorem exists_side_of_eq {r : B.Piece} {i : B.tips} (hr : B.base r = i.1.1) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (h : B.pieceHeight r t = B.height i u) :
    ∃ top, B.side i top = r ∧ t = level !top := by
  have hi := B.strictMono_height i
  obtain ⟨top, rfl⟩ | ⟨j, rfl, hj⟩ := B.side_or hr
  · have hm := B.strictMono_pieceHeight (B.side i top)
    have hs := B.pieceHeight_side i top
    refine ⟨top, rfl, ?_⟩
    cases top
    · exact hm.injective (le_antisymm (hm.monotone ht.2)
        (hs.trans_le ((hi.monotone hu.1).trans h.ge)))
    · exact hm.injective (le_antisymm (h.trans_le ((hi.monotone hu.2).trans hs.ge))
        (hm.monotone ht.1))
  · exfalso
    cases hi' : i.1.2 <;> rw [hi'] at hj
    · exact ((B.height_lt hi' hu.2).trans (B.lt_pieceHeight_inr hj ht.1)).ne' h
    · exact ((B.pieceHeight_inr_lt hj ht.2).trans (B.lt_height hi' hu.1)).ne h

/-- The pieces below and above a new coupon. -/
theorem pieceHeight_side_lt (i : B.tips) {t t' : ℝ} (ht : t ≤ 1) (ht' : 0 ≤ t') :
    B.pieceHeight (B.side i false) t < B.pieceHeight (B.side i true) t' :=
  (((B.strictMono_pieceHeight _).monotone ht).trans_eq (B.pieceHeight_side i false)).trans_lt
    ((B.strictMono_height i zero_lt_one).trans_le ((B.pieceHeight_side i true).ge.trans
      ((B.strictMono_pieceHeight _).monotone ht')))

/-- Different pieces of an arc have different heights. -/
theorem pieceHeight_ne {r r' : B.Piece} (hr : r ≠ r') (hb : B.base r = B.base r') {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    B.pieceHeight r t ≠ B.pieceHeight r' t' := by
  have key : ∀ {r : B.Piece} {i : B.tips} {t t' : ℝ}, r ≠ .inr i → B.base r = i.1.1 →
      t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → B.pieceHeight r t ≠ B.pieceHeight (.inr i) t' := by
    intro r i t t' hr hb ht ht'
    have hi : B.side i i.1.2 = .inr i := if_pos rfl
    obtain ⟨top, rfl⟩ | ⟨j, rfl, hj⟩ := B.side_or hb
    · have htop : i.1.2 = !top := Bool.eq_not.2 fun h => hr (h ▸ hi)
      rw [← hi, htop]
      cases top
      · exact (B.pieceHeight_side_lt i ht.2 ht'.1).ne
      · exact (B.pieceHeight_side_lt i ht'.2 ht.1).ne'
    · cases hi' : i.1.2 <;> rw [hi'] at hj
      · exact ((B.pieceHeight_inr_lt hi' ht'.2).trans (B.lt_pieceHeight_inr hj ht.1)).ne'
      · exact ((B.pieceHeight_inr_lt hj ht.2).trans (B.lt_pieceHeight_inr hi' ht'.1)).ne
  rcases r with r | i <;> rcases r' with r' | i'
  · exact (hr (congrArg Sum.inl hb)).elim
  · exact key hr hb ht ht'
  · exact (key hr.symm hb.symm ht' ht).symm
  · exact key hr hb ht ht'

/-- **The graph with the new coupons.** -/
def graph : UprightGraph W where
  Arc := B.Piece
  Coupon := B.Coupon
  finite_arc := inferInstance
  finite_coupon := inferInstance
  size := B.size
  size_pos c := by
    cases c
    exacts [Γ.size_pos _, one_pos]
  leg := B.leg
  injective_leg := B.injective_leg
  arc := B.arc
  coupon := Sum.elim Γ.coupon B.coupon
  isThick_coupon c := by
    cases c
    exacts [Γ.isThick_coupon _, B.isThick _]
  isThick_arc r := by
    have h := B.isThick_arc r
    rwa [show {e | B.base r ∉ range (Γ.leg !e) ∧ B.neighbour r e = none} =
      {e | r ∉ range (B.leg !e)} from ext fun e => by
        simp [B.mem_range_leg, -mem_range]] at h
  arc_eq_coupon top a := by
    obtain ⟨δ, hδ, h⟩ := B.exists_pieceHeight_eq (B.leg top a)
    rcases a with ⟨c | i, j⟩
    · obtain ⟨δ', hδ', h'⟩ := Γ.arc_eq_coupon top ⟨c, j⟩
      refine ⟨min δ δ', lt_min hδ hδ', fun s hs z hz t ht => ?_⟩
      have h₁ := h (!top) t (ht.trans_le (min_le_left _ _))
      rw [show B.germ (B.leg top ⟨.inl c, j⟩) (!top) = id from
        B.germ_of_none (B.neighbour_tip _ _), id] at h₁
      refine Eq.trans ?_ (h' s hs z hz t (ht.trans_le (min_le_right _ _)))
      change Γ.arc (B.base (B.tip _ _)) (s, B.pieceHeight _ _, z) = _
      rw [h₁, base_tip]
    · obtain ⟨δ', hδ', h'⟩ := B.coupon_eq i
      refine ⟨min δ (δ' / 3), by positivity, fun s hs z hz t ht => ?_⟩
      have h₁ := h (!top) t (ht.trans_le (min_le_left _ _))
      rw [show B.germ (B.leg top ⟨.inr i, j⟩) (!top) (level (!top) + t) = _ from
        B.germ_of_side (i := i) (by rw [Bool.not_not]; rfl) _, Bool.not_not,
        add_sub_cancel_left] at h₁
      have ht' := abs_lt.1 (ht.trans_le (min_le_right _ _))
      have h₂ := h' s hs z hz (level top + 3 * t) (by
        cases top <;> constructor <;> norm_num [level] <;> linarith)
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
      refine Eq.trans ?_ h₂.symm
      change Γ.arc (B.base (B.side i top)) (s, B.pieceHeight _ _, z) = _
      rw [h₁, base_side]
  coupon_disjoint c c' h := by
    rcases c with c | i <;> rcases c' with c' | i'
    · exact Γ.coupon_disjoint c c' fun e => h (congrArg _ e)
    · exact (B.disjoint_coupon i' c).symm
    · exact B.disjoint_coupon i c'
    · exact B.disjoint i i' fun e => h (congrArg _ e)
  arc_disjoint r r' h := by
    have hm : ∀ r, B.arc r '' box ⊆ Γ.arc (B.base r) '' box := fun r => by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨lift (B.pieceHeight r) p, ⟨hp.1, B.pieceHeight_mem r hp.2.1, hp.2.2⟩, rfl⟩
    by_cases hb : B.base r = B.base r'
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      have e : Γ.arc (B.base r') (lift (B.pieceHeight r') q) =
        Γ.arc (B.base r) (lift (B.pieceHeight r) p) := e
      rw [hb] at e
      have := (Γ.isThick_arc _).injOn_box
        (show lift (B.pieceHeight r') q ∈ box from ⟨hq.1, B.pieceHeight_mem r' hq.2.1, hq.2.2⟩)
        (show lift (B.pieceHeight r) p ∈ box from ⟨hp.1, B.pieceHeight_mem r hp.2.1, hp.2.2⟩) e
      exact B.pieceHeight_ne h hb hp.2.1 hq.2.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this).symm
    · exact (Γ.arc_disjoint _ _ hb).mono (hm r) (hm r')
  arc_coupon r c p hp q hq h := by
    have hp' : lift (B.pieceHeight r) p ∈ box := ⟨hp.1, B.pieceHeight_mem r hp.2.1, hp.2.2⟩
    rcases c with c | i
    · obtain ⟨top, j, hj, ht⟩ := Γ.arc_coupon (B.base r) c _ hp' q hq h
      obtain ⟨hn, ht⟩ := B.eq_level hp.2.1 ht
      exact ⟨top, j, (congrArg (B.tip · !top) hj).trans (B.tip_base hn), ht⟩
    · obtain ⟨hi, u, hu, ht⟩ := B.exists_of_arc_eq (B.base r) i _ hp' q hq h
      obtain ⟨top, hs, ht⟩ := B.exists_side_of_eq hi.symm hp.2.1 hu ht
      exact ⟨top, (0 : Fin 1), hs, ht⟩

/-- The pieces and the new coupons take up the whole arc. -/
theorem exists_height_eq (r : Γ.Arc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ r', B.base r' = r ∧ t ∈ B.pieceHeight r' '' Icc 0 1) ∨
      ∃ i : B.tips, i.1.1 = r ∧ t ∈ B.height i '' Icc 0 1 := by
  have hp : ∀ r', Icc (B.pieceHeight r' (level false)) (B.pieceHeight r' (level true)) ⊆
      B.pieceHeight r' '' Icc 0 1 := fun r' =>
    intermediate_value_Icc zero_le_one (B.contDiff_pieceHeight r').continuous.continuousOn
  have hh : ∀ i, Icc (B.height i (level false)) (B.height i (level true)) ⊆
      B.height i '' Icc 0 1 := fun i =>
    intermediate_value_Icc zero_le_one (B.contDiff_height i).continuous.continuousOn
  have key : ∀ {e}, B.pieceHeight (.inl r) (level e) ≠ level e → ∃ i : B.tips, i.1 = (r, e) ∧
      B.pieceHeight (.inl r) (level e) = B.height i (level !e) ∧
        B.pieceHeight (.inr i) (level !e) = B.height i (level e) ∧
          B.pieceHeight (.inr i) (level e) = level e := by
    intro e h
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 fun hn => h (B.pieceHeight_of_none hn)
    have hi := B.neighbour_eq_some.1 hi
    have he := B.side_eq_inl hi
    rw [Bool.not_not] at he
    have h₁ := B.pieceHeight_side i !e
    have h₂ := B.pieceHeight_side i e
    have h₃ := B.pieceHeight_of_none (B.neighbour_inr_eq_none_iff.2 (rfl : i.1.2 = _))
    rw [hi, Bool.not_not] at h₁
    rw [side, if_pos (congrArg Prod.snd he)] at h₂
    rw [he] at h₃
    exact ⟨i, he, h₁, h₂, h₃⟩
  rcases lt_or_ge t (B.pieceHeight (.inl r) (level false)) with h | h
  · obtain ⟨i, hi, h₁, h₂, h₃⟩ := key (ht.1.trans_lt h).ne'
    rcases le_or_gt t (B.height i (level false)) with h' | h'
    · exact .inl ⟨.inr i, congrArg Prod.fst hi, hp _ ⟨h₃.trans_le ht.1, h'.trans_eq h₂.symm⟩⟩
    · exact .inr ⟨i, congrArg Prod.fst hi, hh i ⟨h'.le, (h.trans_eq h₁).le⟩⟩
  · rcases le_or_gt t (B.pieceHeight (.inl r) (level true)) with h' | h'
    · exact .inl ⟨.inl r, rfl, hp _ ⟨h, h'⟩⟩
    · obtain ⟨i, hi, h₁, h₂, h₃⟩ := key (h'.trans_le ht.2).ne
      rcases le_or_gt (B.height i (level true)) t with h | h
      · exact .inl ⟨.inr i, congrArg Prod.fst hi, hp _ ⟨h₂.trans_le h, ht.2.trans_eq h₃.symm⟩⟩
      · exact .inr ⟨i, congrArg Prod.fst hi, hh i ⟨(h₁.symm.trans_lt h').le, h.le⟩⟩

/-- The graph with the new coupons contains the graph. -/
theorem support_subset : Γ.support ⊆ B.graph.support := by
  rintro _ (h | h)
  · obtain ⟨c, h⟩ := mem_iUnion.1 h
    exact .inl (mem_iUnion.2 ⟨.inl c, h⟩)
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h
    obtain ⟨r', rfl, u, hu, rfl⟩ | ⟨i, rfl, u, hu, rfl⟩ := B.exists_height_eq r ht
    · exact .inr (mem_iUnion.2 ⟨r', (1 / 2, u, 0), ⟨rfl, hu, rfl⟩, rfl⟩)
    · obtain ⟨δ, hδ, h⟩ := B.coupon_eq i
      have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      exact .inl (mem_iUnion.2 ⟨.inr i, (portPlace 1 0 (1 / 2), u, 0),
        ⟨portPlace_mem (0 : Fin 1) hs, hu, rfl⟩, h _ hs 0 (by norm_num) u
          ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩)

/-- **The graph with the new coupons refines the graph.** -/
def refinement : B.graph.Refinement Γ id where
  continuous := continuous_id
  injective := Function.injective_id
  mapsTo_boundary := mapsTo_id _
  mapsTo_support := B.support_subset
  arc := B.base
  coupon := Sum.inl
  injective_coupon := Sum.inl_injective
  size_eq _ := rfl
  arc_leg _ _ _ := B.base_tip _ _
  coupon_eq _ _ _ := rfl
  arc_eq r q hq := ⟨_, B.pieceHeight_mem r hq.2.1, rfl⟩
  size_inserted c hc := by
    cases c
    exacts [(hc ⟨_, rfl⟩).elim, rfl]
  arc_inserted c hc i i' := by
    cases c
    exacts [(hc ⟨_, rfl⟩).elim, (B.base_side _ true).trans (B.base_side _ false).symm]
  coupon_inserted c hc i s hs t ht z hz := by
    rcases c with c | j
    · exact (hc ⟨_, rfl⟩).elim
    · obtain ⟨δ, hδ, h⟩ := B.coupon_eq j
      have hm := (B.strictMono_height j).monotone
      refine ⟨B.height j t, ⟨(B.height_mem_Ioo j false).1.le.trans (hm ht.1),
        (hm ht.2).trans (B.height_mem_Ioo j true).2.le⟩, ?_⟩
      refine (h s hs z hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans ?_
      exact congrArg (Γ.arc · (s, B.height j t, z)) (B.base_side j false).symm

end Beads

end UprightGraph

end FurtherTheorems.GraphHQFT

end
