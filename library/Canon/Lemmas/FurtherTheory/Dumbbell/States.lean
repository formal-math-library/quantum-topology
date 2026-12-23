/-
The two states of the dumbbell with loops coloured one and stick coloured two.
-/
import Canon.Lemmas.FurtherTheory.Dumbbell.Curves
import Canon.Lemmas.Skein.RingTwoStrands

/-!
# States of the dumbbell

The dumbbell has two loops joined by a stick.  Colour the loops one and the stick two.  With the
straight diagram on the stick the state is one curve round both holes; with the turnback it is one
curve round each hole.

## Main results

* `FurtherTheory.Dumbbell.isState_around`: the curve round both holes is the straight state.
* `FurtherTheory.Dumbbell.isState_apart`: the two curves are the turnback state.
-/

open scoped Manifold ContDiff
open Set Skein Skein.StripGraph Skein.RingGraph
open Skein.StripGraphExamples (dumbbell dumbbellStrip centre post three_le_arch)
open Skein.LadderGraph (rung)

noncomputable section

namespace FurtherTheory.Dumbbell

/-- The loops are coloured one and the stick two. -/
def colour : Fin 3 → ℕ := ![1, 1, 2]

/-- The factor of the curve round both holes. -/
def aroundQ (x : ℝ) : ℝ := (17 / 160 + 63 / 160 * x ^ 4) / (47 + x ^ 4)

/-- The factor of a curve round one hole. -/
def apartQ (x : ℝ) : ℝ := (13 + 27 * x ^ 2) / 320

/-- The factors are positive and smooth. -/
theorem factor_spec :
    (∀ x, 0 < aroundQ x) ∧ (∀ x, 0 < apartQ x) ∧ ContDiff ℝ ∞ aroundQ ∧ ContDiff ℝ ∞ apartQ := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · exact div_pos (by positivity) (by positivity)
  · exact div_pos (by positivity) (by positivity)
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 4))).div
      (contDiff_const.add (contDiff_id.pow 4)) fun x => by positivity
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).div_const _

/-- The squared height of the curve round both holes. -/
def aroundSq (x : ℝ) : ℝ := (x + 5) * (5 - x) * aroundQ x

/-- The squared height of a curve round one hole, at the distance `x` from the middle. -/
def apartSq (x : ℝ) : ℝ := (x - 1 / 2) * (5 - x) * apartQ x

/-- The curve round both holes. -/
def around : Set Plane := oval (-5) 5 aroundQ

/-- The curve round the left or the right hole. -/
def side (b : Bool) : Set Plane :=
  oval (if b then 1 / 2 else -5) (if b then 5 else -(1 / 2)) apartQ

/-- The two curves, one round each hole. -/
def apart : Set Plane := side false ∪ side true

/-- The curve round both holes, read outwards on one side. -/
theorem mem_around_iff (b : Bool) (p : Plane) :
    p ∈ around ↔ sign b * p 0 ∈ Icc (-5 : ℝ) 5 ∧ p 1 ^ 2 = aroundSq (sign b * p 0) := by
  cases b <;> simp [around, oval, aroundSq, aroundQ, sign, mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h⟩ <;>
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;> rw [h] <;> ring

/-- A curve round one hole, read outwards. -/
theorem mem_side_iff (b : Bool) (p : Plane) :
    p ∈ side b ↔ sign b * p 0 ∈ Icc (1 / 2 : ℝ) 5 ∧ p 1 ^ 2 = apartSq (sign b * p 0) := by
  cases b <;> simp [side, oval, apartSq, apartQ, sign, mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h⟩ <;>
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;> rw [h] <;> ring

/-- The curve `C` leaves the stick at `1/2` and goes round the hole of the side `b` through the
middles of the ends of the arch: its squared height over the distance `x` from the middle is
`g x`. -/
structure GoesRound (C : Set Plane) (g : ℝ → ℝ) (b : Bool) : Prop where
  /-- The curve on this side. -/
  mem_iff : ∀ p : Plane, 1 ≤ sign b * p 0 → (p ∈ C ↔ sign b * p 0 ≤ 5 ∧ p 1 ^ 2 = g (sign b * p 0))
  /-- Continuity of the squared height. -/
  continuous : Continuous g
  /-- The height at the post's inner side. -/
  at_one : g 1 = 1 / 4
  /-- The height at the ends of the arch. -/
  at_three : g 3 = 4
  /-- The curve turns round at distance five. -/
  at_five : g 5 = 0
  /-- It stays off the axis in the post, and inside it. -/
  post_bounds : ∀ x ∈ Icc (1 : ℝ) 3, g x ∈ Ioc 0 9
  /-- It stays in the arch. -/
  arch_bounds : ∀ x ∈ Icc (3 : ℝ) 5, 0 ≤ g x ∧ g x + (x - 3) ^ 2 ∈ Icc (9 / 4 : ℝ) (25 / 4)

/-- The curve round both holes goes round either. -/
theorem goesRound_around (b : Bool) : GoesRound around aroundSq b where
  mem_iff p hp := by
    rw [mem_around_iff b]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by linarith, h.1⟩, h.2⟩⟩
  continuous := (((continuous_id.add continuous_const).mul (continuous_const.sub continuous_id)).mul
    factor_spec.2.2.1.continuous)
  at_one := by norm_num [aroundSq, aroundQ]
  at_three := by norm_num [aroundSq, aroundQ]
  at_five := by norm_num [aroundSq]
  post_bounds x hx := by
    have hd : (0 : ℝ) < 47 + x ^ 4 := by positivity
    refine ⟨mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.2])) (factor_spec.1 x), ?_⟩
    have h4 : x ^ 4 ≤ 81 := by
      calc x ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 4
        _ = 81 := by norm_num
    have hq : aroundQ x ≤ 1 / 4 := by
      rw [aroundQ, div_le_iff₀ hd]; linarith
    have : (x + 5) * (5 - x) ≤ 24 := by nlinarith [hx.1]
    unfold aroundSq
    nlinarith [factor_spec.1 x, hx.1, hx.2]
  arch_bounds x hx := by
    have hd : (0 : ℝ) < 47 + x ^ 4 := by positivity
    have hp : (0 : ℝ) ≤ (x + 5) * (5 - x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    have h4 : (81 : ℝ) ≤ x ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx.1 4
    have hlow : 1 / 4 ≤ aroundQ x := by rw [aroundQ, le_div_iff₀ hd]; linarith
    have hhigh : aroundQ x ≤ 63 / 160 := by rw [aroundQ, div_le_iff₀ hd]; linarith
    refine ⟨mul_nonneg hp (factor_spec.1 x).le, ?_, ?_⟩ <;> unfold aroundSq
    · nlinarith [sq_nonneg (x - 4)]
    · rcases le_total x (7 / 2) with h | h
      · have hq : aroundQ x ≤ 7 / 20 := by
          have : x ^ 4 ≤ (7 / 2) ^ 4 := pow_le_pow_left₀ (by linarith [hx.1]) h 4
          rw [aroundQ, div_le_iff₀ hd]; linarith
        nlinarith [mul_nonneg hp (show 0 ≤ 7 / 20 - aroundQ x by linarith),
          mul_nonneg (show (0 : ℝ) ≤ x - 3 by linarith [hx.1])
            (show (0 : ℝ) ≤ 7 / 2 - x by linarith)]
      · nlinarith [mul_nonneg hp (show 0 ≤ 63 / 160 - aroundQ x by linarith),
          mul_nonneg (show (0 : ℝ) ≤ x - 7 / 2 by linarith)
            (show (0 : ℝ) ≤ 5 - x by linarith [hx.2])]

/-- A curve round one hole goes round it. -/
theorem goesRound_apart (b : Bool) : GoesRound apart apartSq b where
  mem_iff p hp := by
    have h : p ∈ apart ↔ p ∈ side b := by
      refine ⟨fun h => ?_, fun h => by cases b; exacts [Or.inl h, Or.inr h]⟩
      rcases h with h | h <;> cases b <;> try exact h
      all_goals
        rw [mem_side_iff] at h
        simp [sign] at hp h
        linarith [h.1.1]
    rw [h, mem_side_iff]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by linarith, h.1⟩, h.2⟩⟩
  continuous := (((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).mul
    factor_spec.2.2.2.continuous)
  at_one := by norm_num [apartSq, apartQ]
  at_three := by norm_num [apartSq, apartQ]
  at_five := by norm_num [apartSq]
  post_bounds x hx := by
    refine ⟨mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.2])) (factor_spec.2.1 x), ?_⟩
    have : apartQ x ≤ 4 / 5 := by unfold apartQ; nlinarith [hx.1, hx.2]
    have : (x - 1 / 2) * (5 - x) ≤ 6 := by nlinarith [sq_nonneg (x - 11 / 4)]
    unfold apartSq
    nlinarith [factor_spec.2.1 x, hx.1, hx.2]
  arch_bounds x hx := by
    have hp : (0 : ℝ) ≤ (x - 1 / 2) * (5 - x) :=
      mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    refine ⟨mul_nonneg hp (factor_spec.2.1 x).le, ?_, ?_⟩ <;> unfold apartSq apartQ
    · nlinarith [mul_nonneg hp (show (0 : ℝ) ≤ x ^ 2 - 9 by nlinarith [hx.1]),
        sq_nonneg (x - 4)]
    · nlinarith [sq_nonneg (x - 4), sq_nonneg (x - 21 / 5), mul_nonneg hp (sq_nonneg (x - 21 / 5)),
        mul_nonneg (show (0 : ℝ) ≤ x - 3 by linarith [hx.1])
          (show (0 : ℝ) ≤ 5 - x by linarith [hx.2])]

/-- The sign of the right side is `1`. -/
theorem sign_true : sign true = 1 := rfl

/-- The sign of the left side is `-1`. -/
theorem sign_false : sign false = -1 := rfl

/-- The upper or the lower point of the squared height `g` at the distance `x`. -/
def point (g : ℝ → ℝ) (b up : Bool) (x : ℝ) : Plane :=
  !₂[sign b * x, sign up * Real.sqrt (g x)]

/-- The part of the upper or lower half over the distances `[u, v]`. -/
def half (g : ℝ → ℝ) (b up : Bool) (u v : ℝ) : Set Plane := point g b up '' Icc u v

/-- A half is compact and preconnected. -/
theorem half_spec {g : ℝ → ℝ} (hg : Continuous g) (b up : Bool) (u v : ℝ) :
    IsCompact (half g b up u v) ∧ IsPreconnected (half g b up u v) := by
  have hc : Continuous (point g b up) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact ⟨isCompact_Icc.image hc, isPreconnected_Icc.image _ hc.continuousOn⟩

/-- The points over distances in `[u, v]` with squared height `g` are the two halves. -/
theorem eq_halves {g : ℝ → ℝ} {b : Bool} {u v : ℝ} (h0 : ∀ x ∈ Icc u v, 0 ≤ g x) :
    {p : Plane | sign b * p 0 ∈ Icc u v ∧ p 1 ^ 2 = g (sign b * p 0)} =
      half g b true u v ∪ half g b false u v := by
  have hb : sign b * sign b = 1 := by cases b <;> simp [sign]
  ext p
  constructor
  · rintro ⟨hx, hy⟩
    rw [← Real.sq_sqrt (h0 _ hx)] at hy
    have hp : ∀ up, p 1 = sign up * Real.sqrt (g (sign b * p 0)) → p ∈ half g b up u v :=
      fun up h => ⟨_, hx, by
        ext i
        fin_cases i
        · simp [point, ← mul_assoc, hb]
        · simp [point, h]⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with h | h
    · exact Or.inl (hp true (by simp [sign, h]))
    · exact Or.inr (hp false (by simp [sign, h]))
  · have hs : ∀ up, sign up ^ 2 = 1 := fun up => by cases up <;> simp [sign]
    rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;>
      simp [point, ← mul_assoc, hb, mul_pow, Real.sq_sqrt (h0 x hx), hs, hx.1, hx.2]

/-- Where the curve stays off the axis the two halves are disjoint. -/
theorem disjoint_halves {g : ℝ → ℝ} {b : Bool} {u v : ℝ} (h0 : ∀ x ∈ Icc u v, 0 < g x) :
    Disjoint (half g b true u v) (half g b false u v) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have h1 := congrArg (fun p : Plane => p 1) he
  simp [point, sign] at h1
  linarith [Real.sqrt_pos.2 (h0 x hx), Real.sqrt_pos.2 (h0 y hy)]

/-- Two halves that meet on the axis are preconnected. -/
theorem isPreconnected_halves {g : ℝ → ℝ} (hg : Continuous g) (b : Bool) {u v w : ℝ}
    (hw : w ∈ Icc u v) (h0 : g w = 0) :
    IsPreconnected (half g b true u v ∪ half g b false u v) :=
  (half_spec hg b true u v).2.union (point g b true w) (mem_image_of_mem _ hw)
    ⟨w, hw, by simp [point, h0]⟩ (half_spec hg b false u v).2

/-- The value of a point of the curve. -/
theorem mem_half_iff {g : ℝ → ℝ} {b up : Bool} {u v : ℝ} {p : Plane} :
    p ∈ half g b up u v ↔
      sign b * p 0 ∈ Icc u v ∧ p 1 = sign up * Real.sqrt (g (sign b * p 0)) := by
  have hb : sign b * sign b = 1 := by cases b <;> simp [sign]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [point, ← mul_assoc, hb, hx.1, hx.2]
  · rintro ⟨hx, hy⟩
    exact ⟨_, hx, by ext i; fin_cases i <;> simp [point, ← mul_assoc, hb, hy]⟩

/-- Two disjoint compact preconnected pieces, each meeting the points `P` in a pair. -/
theorem pairs_of_pieces {S T P : Set Plane} (hS : IsCompact S ∧ IsPreconnected S)
    (hT : IsCompact T ∧ IsPreconnected T) (hd : Disjoint S T) {x : Plane} (hx : x ∈ S ∪ T) :
    connectedComponentIn (S ∪ T) x ∩ P = S ∩ P ∨ connectedComponentIn (S ∪ T) x ∩ P = T ∩ P := by
  rcases hx with h | h
  · left; rw [RingGraph.connectedComponentIn_union hS.1 hT.1 hS.2 hd h]
  · right
    rw [union_comm, RingGraph.connectedComponentIn_union hT.1 hS.1 hT.2 hd.symm h]

/-- The strip of the stick. -/
theorem mem_stick_iff (p : Plane) :
    p ∈ dumbbell.strip 2 '' (Icc 0 1 ×ˢ Icc (-1) 1) ↔
      p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp [dumbbell, dumbbellStrip]
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1, hq.2.2⟩
  · rintro ⟨hx, hy⟩
    refine ⟨((p 0 + 1) / 2, p 1), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩, ?_⟩
    ext i
    fin_cases i <;> simp [dumbbell, dumbbellStrip]
    ring

/-- The strip of the loop on the side `b`. -/
def archEdge (b : Bool) : Fin 3 := if b then 1 else 0

/-- The vertex on the side `b`. -/
def postVertex (b : Bool) : Fin 2 := if b then 1 else 0

/-- An arch is the outer half of its ring. -/
theorem mem_arch_iff (b : Bool) (p : Plane) :
    p ∈ dumbbell.strip (archEdge b) '' (Icc 0 1 ×ˢ Icc (-1) 1) ↔
      3 ≤ sign b * p 0 ∧ (sign b * p 0 - 3) ^ 2 + p 1 ^ 2 ∈ Icc (9 / 4 : ℝ) (25 / 4) := by
  have hb : sign b * sign b = 1 := by cases b <;> simp [sign]
  have hstrip : dumbbell.strip (archEdge b) = StripGraphExamples.arch b := by cases b <;> rfl
  rw [hstrip]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨three_le_arch b hq.1, ?_⟩
    have hn := norm_halfPlane b q
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
      (zero_lt_one.trans (radius_mem_Ioo _).1).le] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    have hr := image_radius ▸ mem_image_of_mem radius hq.2
    have : (sign b * StripGraphExamples.arch b q 0 - 3) ^ 2 + StripGraphExamples.arch b q 1 ^ 2 =
        radius q.2 ^ 2 := by
      rw [← hn]
      simp [StripGraphExamples.arch, centre]
      linear_combination (9 * (sign b * sign b - 1) + 6 * sign b * halfPlane b q 0 +
        halfPlane b q 0 ^ 2) * hb
    rw [this]
    constructor <;> nlinarith [hr.1, hr.2]
  · rintro ⟨h3, hr⟩
    set y : Plane := p - centre b with hy
    have hy0 : sign b * y 0 = sign b * p 0 - 3 := by
      simp [hy, centre]; linear_combination (-3) * hb
    have hy1 : y 1 = p 1 := by simp [hy, centre]
    have hn : ‖y‖ ^ 2 = (sign b * p 0 - 3) ^ 2 + p 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← hy0, ← hy1]
      simp only [Real.norm_eq_abs, sq_abs]
      linear_combination (-(y 0) ^ 2) * hb
    have hm : ‖y‖ ∈ Icc (3 / 2 : ℝ) (5 / 2) := by
      constructor <;> nlinarith [norm_nonneg y, hr.1, hr.2]
    have hu := (RingGraph.image_union).superset
      (show (⟨y, by constructor <;> linarith [hm.1, hm.2]⟩ : region) ∈ _ from hm)
    obtain ⟨b', q, hq, he⟩ : ∃ b', ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, halfPlane b' q = y := by
      rcases hu with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
      · exact ⟨true, q, hq, congrArg Subtype.val he⟩
      · exact ⟨false, q, hq, congrArg Subtype.val he⟩
    refine ⟨q, hq, ?_⟩
    suffices halfPlane b q = y by rw [StripGraphExamples.arch, this, hy, add_sub_cancel]
    rw [← he]
    by_cases hbb : b = b'
    · rw [hbb]
    have h0 := halfPlane_apply_zero b' q
    rw [he] at h0
    have hpos : 0 ≤ radius q.2 * Real.sin (Real.pi * q.1) :=
      mul_nonneg (zero_lt_one.trans (radius_mem_Ioo _).1).le (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hq.1.1) (mul_le_of_le_one_right Real.pi_pos.le hq.1.2))
    have hs : radius q.2 * Real.sin (Real.pi * q.1) = 0 := by
      cases b <;> cases b' <;> simp [sign] at hbb hy0 h0 h3 <;> linarith
    ext i
    fin_cases i
    · show halfPlane b q 0 = halfPlane b' q 0
      rw [halfPlane_apply_zero, halfPlane_apply_zero]
      linear_combination (sign b - sign b') * hs
    · simp [halfPlane_apply_one]

/-- The points where the cables cross the ends of the strips. -/
theorem endPoint_eq (b : Bool) :
    dumbbell.endPoint colour (archEdge b) false = (fun _ => !₂[sign b * 3, 2]) ∧
      dumbbell.endPoint colour (archEdge b) true = (fun _ => !₂[sign b * 3, -2]) ∧
      dumbbell.endPoint colour 2 b = (fun k : Fin 2 => !₂[sign b, sign (decide (k = 1)) / 2]) := by
  refine ⟨funext fun k => ?_, funext fun k => ?_, funext fun k => ?_⟩
  iterate 2
    have hk : (k : ℕ) = 0 := by
      have := k.2
      cases b <;> simp [colour, archEdge] at this <;> omega
    ext i
    cases b <;> fin_cases i <;>
      simp [endPoint, dumbbell, dumbbellStrip, StripGraphExamples.arch, centre, halfPlane, archEdge,
        colour,
        cableCentre, radius, sign, hk]
  change Fin 2 at k
  ext i
  fin_cases k <;> cases b <;> fin_cases i <;>
    simp [endPoint, dumbbell, dumbbellStrip, colour, cableCentre, sign] <;> norm_num

/-- The points of a vertex. -/
theorem vertexPoints_eq (b : Bool) :
    dumbbell.vertexPoints colour (postVertex b) =
      {p | (sign b * p 0 = 3 ∧ (p 1 = 2 ∨ p 1 = -2)) ∨
        (sign b * p 0 = 1 ∧ (p 1 = 1 / 2 ∨ p 1 = -(1 / 2)))} := by
  have hh : dumbbell.halfEdges (postVertex b) =
      {(archEdge b, false), (archEdge b, true), (2, b)} := by
    cases b <;> simp only [halfEdges, dumbbell, postVertex, archEdge] <;> decide
  have hb : sign b * sign b = 1 := by cases b <;> simp [sign]
  obtain ⟨h0, h1, h2⟩ := endPoint_eq b
  have hcol : 0 < colour (archEdge b) := by cases b <;> simp [colour, archEdge]
  ext p
  constructor
  · rintro ⟨h, hh', k, rfl⟩
    rw [hh] at hh'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh'
    rcases hh' with rfl | rfl | rfl
    · rw [h0]; simp [← mul_assoc, hb]
    · rw [h1]; simp [← mul_assoc, hb]
    · rw [h2]
      change Fin 2 at k
      fin_cases k <;> simp [hb, sign_true, sign_false]; norm_num
  · have hp : ∀ y : ℝ, sign b * p 0 = 3 → p 1 = y → p = !₂[sign b * 3, y] := fun y hx hy => by
      ext i; fin_cases i <;> simp [← hx, ← mul_assoc, hb, hy]
    have hq : ∀ y : ℝ, sign b * p 0 = 1 → p 1 = y → p = !₂[sign b, y] := fun y hx hy => by
      ext i
      fin_cases i
      · simp; linear_combination sign b * hx - p 0 * hb
      · simp [hy]
    rintro (⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩)
    · exact ⟨(archEdge b, false), by simp [hh], ⟨0, hcol⟩, by rw [h0, hp _ hx hy]⟩
    · exact ⟨(archEdge b, true), by simp [hh], ⟨0, hcol⟩, by rw [h1, hp _ hx hy]⟩
    · exact ⟨(2, b), by simp [hh], (1 : Fin 2), by rw [h2, hq _ hx hy]; simp [sign]⟩
    · exact ⟨(2, b), by simp [hh], (0 : Fin 2), by rw [h2, hq _ hx hy]; simp [sign]; norm_num⟩

namespace GoesRound

variable {C : Set Plane} {g : ℝ → ℝ} {b : Bool}

/-- The curve in the arch is one piece through the two ends. -/
theorem arch_piece (h : GoesRound C g b) (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e))
    (x : Plane) (hx : x ∈ C ∩ dumbbell.strip (archEdge b) '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∃ a, connectedComponentIn (C ∩ dumbbell.strip (archEdge b) '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
        range (dumbbell.diagramPoint colour (archEdge b)) =
      {dumbbell.diagramPoint colour (archEdge b) a,
        dumbbell.diagramPoint colour (archEdge b) ((D (archEdge b)).1 a)} := by
  have hset : C ∩ dumbbell.strip (archEdge b) '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      half g b true 3 5 ∪ half g b false 3 5 := by
    rw [← eq_halves fun y hy => (h.arch_bounds y hy).1]
    ext p
    rw [mem_inter_iff, mem_arch_iff]
    constructor
    · rintro ⟨hC, h3, -⟩
      obtain ⟨h5, hy⟩ := (h.mem_iff p (by linarith)).1 hC
      exact ⟨⟨h3, h5⟩, hy⟩
    · rintro ⟨hu, hy⟩
      refine ⟨(h.mem_iff p (by linarith [hu.1])).2 ⟨hu.2, hy⟩, hu.1, ?_⟩
      rw [hy, add_comm]
      exact (h.arch_bounds _ hu).2
  rw [hset] at hx ⊢
  rw [(isPreconnected_halves h.continuous b (right_mem_Icc.2 (by norm_num)) h.at_five
    ).connectedComponentIn hx]
  have hcol : colour (archEdge b) = 1 := by cases b <;> rfl
  have hk : ∀ k : Fin (colour (archEdge b)), k = ⟨0, hcol ▸ Nat.one_pos⟩ := fun k =>
    Fin.ext (by have := k.2; simp only; omega)
  have hsub : Subsingleton
      (TemperleyLiebB.Diagram (colour (archEdge b)) (colour (archEdge b))) := by
    rw [hcol]
    exact Fintype.card_le_one_iff_subsingleton.1 (by decide)
  refine ⟨Sum.inl ⟨0, hcol ▸ Nat.one_pos⟩, ?_⟩
  rw [Subsingleton.elim (D (archEdge b)) (TemperleyLiebB.Diagram.id _)]
  obtain ⟨h0, h1, -⟩ := endPoint_eq b
  have hs : Real.sqrt (g 3) = 2 := by
    rw [h.at_three, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb : sign b * sign b = 1 := by cases b <;> simp [sign]
  ext p
  constructor
  · rintro ⟨-, (k | k), rfl⟩
    · exact Or.inl (by rw [hk k])
    · exact Or.inr (by rw [hk k]; rfl)
  · rintro (rfl | rfl)
    · refine ⟨Or.inl ?_, mem_range_self _⟩
      rw [mem_half_iff, diagramPoint, Sum.elim_inl, h0]
      simp [← mul_assoc, hb, hs, sign_true]; norm_num
    · refine ⟨Or.inr ?_, mem_range_self _⟩
      show dumbbell.endPoint colour (archEdge b) true _ ∈ _
      rw [mem_half_iff, h1]
      simp [← mul_assoc, hb, hs, sign_false]; norm_num

/-- The curve in a post is two pieces, each from the arch to the stick. -/
theorem post_piece (h : GoesRound C g b) (x : Plane)
    (hx : x ∈ C ∩ dumbbell.disc (postVertex b)) :
    ∃ e ∈ dumbbell.halfEdges (postVertex b), ∃ e' ∈ dumbbell.halfEdges (postVertex b), e ≠ e' ∧
      ∃ k k', connectedComponentIn (C ∩ dumbbell.disc (postVertex b)) x ∩
          dumbbell.vertexPoints colour (postVertex b) =
        {dumbbell.endPoint colour e.1 e.2 k, dumbbell.endPoint colour e'.1 e'.2 k'} := by
  have hpost : ∀ p : Plane, p ∈ dumbbell.disc (postVertex b) ↔
      sign b * p 0 ∈ Icc (1 : ℝ) 3 ∧ p 1 ∈ Icc (-3 : ℝ) 3 := fun p => by
    cases b <;> simp [dumbbell, postVertex, post, LadderGraph.box, sign, mem_Icc]
    intro _ _
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hset : C ∩ dumbbell.disc (postVertex b) = half g b true 1 3 ∪ half g b false 1 3 := by
    rw [← eq_halves fun y hy => (h.post_bounds y hy).1.le]
    ext p
    rw [mem_inter_iff, hpost]
    constructor
    · rintro ⟨hC, hu, -⟩
      exact ⟨hu, ((h.mem_iff p hu.1).1 hC).2⟩
    · rintro ⟨hu, hy⟩
      refine ⟨(h.mem_iff p hu.1).2 ⟨by linarith [hu.2], hy⟩, hu, ?_⟩
      have := (h.post_bounds _ hu).2
      exact abs_le.1 (abs_le_of_sq_le_sq (by rw [hy]; linarith) (by norm_num))
  have hd : Disjoint (half g b true 1 3) (half g b false 1 3) :=
    disjoint_halves fun y hy => (h.post_bounds y hy).1
  obtain ⟨h0, h1, h2⟩ := endPoint_eq b
  have hb : sign b * sign b = 1 := by cases b <;> simp [sign]
  have hs : Real.sqrt (g 3) = 2 := by
    rw [h.at_three, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs' : Real.sqrt (g 1) = 1 / 2 := by
    rw [h.at_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpair : ∀ up : Bool, half g b up 1 3 ∩ dumbbell.vertexPoints colour (postVertex b) =
      {!₂[sign b * 3, sign up * 2], !₂[sign b, sign up / 2]} := by
    intro up
    rw [vertexPoints_eq]
    ext p
    constructor
    · rintro ⟨hp, hv⟩
      obtain ⟨-, hy⟩ := mem_half_iff.1 hp
      rcases hv with ⟨hu, -⟩ | ⟨hu, -⟩ <;> rw [hu] at hy
      · left
        rw [hs] at hy
        ext i
        fin_cases i
        · simp; linear_combination sign b * hu - p 0 * hb
        · simp [hy]
      · right
        rw [hs'] at hy
        ext i
        fin_cases i
        · simp; linear_combination sign b * hu - p 0 * hb
        · simp [hy]; ring
    · rintro (rfl | rfl) <;> refine ⟨mem_half_iff.2 ?_, ?_⟩ <;>
        simp [← mul_assoc, hb, hs, hs'] <;> cases up <;> simp [sign] <;> norm_num
  have hcol : 0 < colour (archEdge b) := by cases b <;> simp [colour, archEdge]
  have hh : dumbbell.halfEdges (postVertex b) =
      {(archEdge b, false), (archEdge b, true), (2, b)} := by
    cases b <;> simp only [halfEdges, dumbbell, postVertex, archEdge] <;> decide
  have hne : ∀ e, ((archEdge b, e) : Fin 3 × Bool) ≠ (2, b) := fun e he => by
    cases b <;> simp [archEdge] at he
  rw [hset] at hx ⊢
  rcases pairs_of_pieces (P := dumbbell.vertexPoints colour (postVertex b))
    (half_spec h.continuous b true 1 3) (half_spec h.continuous b false 1 3) hd hx with hc | hc
  · refine ⟨(archEdge b, false), by simp [hh], (2, b), by simp [hh], hne _, ⟨0, hcol⟩,
      (1 : Fin 2), ?_⟩
    rw [hc, hpair, h0, h2]; simp [sign]
  · refine ⟨(archEdge b, true), by simp [hh], (2, b), by simp [hh], hne _, ⟨0, hcol⟩,
      (0 : Fin 2), ?_⟩
    rw [hc, hpair, h1, h2]; simp [sign]

/-- The curve crosses the two ends of the arch in their middles. -/
theorem arch_ends (h : GoesRound C g b) (e : Bool) :
    C ∩ (fun s => dumbbell.strip (archEdge b) (if e then 1 else 0, s)) '' Icc (-1) 1 =
      range (dumbbell.endPoint colour (archEdge b) e) := by
  have hb : sign b * sign b = 1 := by cases b <;> simp [sign]
  have hpt : ∀ s : ℝ, dumbbell.strip (archEdge b) (if e then 1 else 0, s) =
      !₂[sign b * 3, (if e then -1 else 1) * radius s] := fun s => by
    ext i
    cases b <;> cases e <;> fin_cases i <;>
      simp [dumbbell, dumbbellStrip, StripGraphExamples.arch, centre, halfPlane, archEdge, sign]
  have hend : ∀ k, dumbbell.endPoint colour (archEdge b) e k =
      !₂[sign b * 3, (if e then -2 else 2)] := fun k => by
    obtain ⟨h0, h1, -⟩ := endPoint_eq b
    cases e
    · rw [h0]; rfl
    · rw [h1]; rfl
  have hcol : 0 < colour (archEdge b) := by cases b <;> simp [colour, archEdge]
  have hmem : ∀ y : ℝ, !₂[sign b * 3, y] ∈ C ↔ y ^ 2 = 4 := fun y => by
    rw [h.mem_iff _ (by simp [← mul_assoc, hb])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc, hb, one_mul, h.at_three]
    norm_num
  ext p
  constructor
  · rintro ⟨hC, s, -, rfl⟩
    simp only [hpt] at hC ⊢
    rw [hmem] at hC
    have hr : radius s = 2 := by
      have := (radius_mem_Ioo s).1
      cases e <;> simp at hC <;> nlinarith
    exact ⟨⟨0, hcol⟩, by rw [hend, hr]; cases e <;> simp⟩
  · rintro ⟨k, rfl⟩
    rw [hend]
    refine ⟨(hmem _).2 (by cases e <;> norm_num), 0, by norm_num, ?_⟩
    simp only [hpt]
    rw [radius_zero]
    cases e <;> simp

/-- The curve crosses the end of the stick in the two points of the cable. -/
theorem stick_ends (h : GoesRound C g b) :
    C ∩ (fun s => dumbbell.strip 2 (if b then 1 else 0, s)) '' Icc (-1) 1 =
      range (dumbbell.endPoint colour 2 b) := by
  have hb : sign b * sign b = 1 := by cases b <;> simp [sign]
  have hpt : ∀ s : ℝ, dumbbell.strip 2 (if b then 1 else 0, s) = !₂[sign b, s] := fun s => by
    ext i
    cases b <;> fin_cases i <;> simp [dumbbell, dumbbellStrip, sign]
    norm_num
  have hmem : ∀ y : ℝ, !₂[sign b, y] ∈ C ↔ y ^ 2 = (1 / 2) ^ 2 := fun y => by
    rw [h.mem_iff _ (by simp [hb])]
    simp [hb, h.at_one]
    norm_num
  rw [(endPoint_eq b).2.2]
  ext p
  constructor
  · rintro ⟨hC, s, -, rfl⟩
    simp only [hpt] at hC ⊢
    rw [hmem, sq_eq_sq_iff_eq_or_eq_neg] at hC
    rcases hC with rfl | rfl
    · exact ⟨(1 : Fin 2), by simp [sign]⟩
    · exact ⟨(0 : Fin 2), by simp [sign]; norm_num⟩
  · rintro ⟨k, rfl⟩
    change Fin 2 at k
    refine ⟨(hmem _).2 ?_, sign (decide (k = 1)) / 2, ?_, hpt _⟩
    · cases decide (k = 1) <;> norm_num [sign]
    · cases decide (k = 1) <;> norm_num [sign]

/-- On this side beyond the stick the curve lies in the graph. -/
theorem mem_support (h : GoesRound C g b) {p : Plane} (hp : p ∈ C) (h1 : 1 ≤ sign b * p 0) :
    p ∈ dumbbell.support := by
  obtain ⟨h5, hy⟩ := (h.mem_iff p h1).1 hp
  rcases le_total (sign b * p 0) 3 with h3 | h3
  · refine Or.inl (mem_iUnion.2 ⟨postVertex b, ?_⟩)
    have hy' := abs_le.1 (abs_le_of_sq_le_sq (show p 1 ^ 2 ≤ (3 : ℝ) ^ 2 by
      rw [hy]; linarith [(h.post_bounds _ ⟨h1, h3⟩).2]) (by norm_num))
    cases b <;> simp [dumbbell, postVertex, post, LadderGraph.box, sign, mem_Icc] at h1 h3 ⊢ <;>
      exact ⟨⟨by linarith, by linarith⟩, hy'⟩
  · refine Or.inr (mem_iUnion.2 ⟨archEdge b, (mem_arch_iff b p).2 ⟨h3, ?_⟩⟩)
    rw [hy, add_comm]
    exact (h.arch_bounds _ ⟨h3, h5⟩).2

end GoesRound

/-- A set is a state as soon as it goes round both holes, lies over the stick between `-1` and
`1` within its strip, and is paired there as the diagram says. -/
theorem isState_of_goesRound {C : Set Plane} {g : ℝ → ℝ} (h : ∀ b, GoesRound C g b)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e))
    (hmid : ∀ p ∈ C, p 0 ∈ Icc (-1 : ℝ) 1 → p 1 ∈ Icc (-1 : ℝ) 1)
    (hstick : ∀ x ∈ C ∩ dumbbell.strip 2 '' (Icc 0 1 ×ˢ Icc (-1) 1), ∃ a,
      connectedComponentIn (C ∩ dumbbell.strip 2 '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
          range (dumbbell.diagramPoint colour 2) =
        {dumbbell.diagramPoint colour 2 a, dumbbell.diagramPoint colour 2 ((D 2).1 a)}) :
    dumbbell.IsState colour D C := by
  refine ⟨fun p hp => ?_, fun e b => ?_, fun e => ?_, fun v => ?_⟩
  · rcases le_total 1 (p 0) with h1 | h1
    · exact (h true).mem_support hp (by simpa [sign] using h1)
    rcases le_total (p 0) (-1) with h2 | h2
    · exact (h false).mem_support hp (by simp [sign]; linarith)
    · exact Or.inr (mem_iUnion.2 ⟨2, (mem_stick_iff p).2 ⟨⟨h2, h1⟩, hmid p hp ⟨h2, h1⟩⟩⟩)
  · fin_cases e
    · exact (h false).arch_ends b
    · exact (h true).arch_ends b
    · exact (h b).stick_ends
  · fin_cases e
    · exact (h false).arch_piece D
    · exact (h true).arch_piece D
    · exact hstick
  · fin_cases v
    · exact (h false).post_piece
    · exact (h true).post_piece

/-- The points of the stick's two cables. -/
theorem stick_points (c : Fin 2 ⊕ Fin 2) :
    dumbbell.diagramPoint colour 2 c =
      !₂[sign c.isRight, sign (decide (c.elim id id = 1)) / 2] := by
  rcases c with k | k
  · exact congrFun (endPoint_eq false).2.2 k
  · exact congrFun (endPoint_eq true).2.2 k

/-- The curve round both holes is the state of the straight diagram. -/
theorem isState_around (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e))
    (hD : D 2 = TemperleyLiebB.Diagram.id 2) : dumbbell.IsState colour D around := by
  have hb : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < aroundSq x ∧ aroundSq x ≤ 1 := fun x hx => by
    have h4 : x ^ 4 ≤ 1 := by
      have h2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [sq_nonneg x]
    have hq : aroundQ x ≤ 1 / 80 := by
      rw [aroundQ, div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ x ^ 4 by positivity]
    refine ⟨mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.2])) (factor_spec.1 x), ?_⟩
    unfold aroundSq
    nlinarith [factor_spec.1 x, sq_nonneg x]
  have hrange : ∀ p ∈ around, p 0 ∈ Icc (-1 : ℝ) 1 → p 1 ∈ Icc (-1 : ℝ) 1 := fun p hp hx => by
    have h := ((mem_around_iff true p).1 hp).2
    simp [sign] at h
    exact abs_le.1 (abs_le_of_sq_le_sq (show p 1 ^ 2 ≤ (1 : ℝ) ^ 2 by
      rw [h]; linarith [(hb _ hx).2]) zero_le_one)
  refine isState_of_goesRound goesRound_around D hrange fun x hx => ?_
  have hset : around ∩ dumbbell.strip 2 '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      half aroundSq true true (-1) 1 ∪ half aroundSq true false (-1) 1 := by
    rw [← eq_halves fun y hy => (hb y hy).1.le]
    ext p
    rw [mem_inter_iff, mem_stick_iff, mem_around_iff true]
    simp only [sign, if_true, one_mul, mem_ofPred_eq]
    refine ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩,
      h.1, hrange p ((mem_around_iff true p).2 ?_) h.1⟩⟩
    simpa [sign] using And.intro (⟨by linarith [h.1.1], by linarith [h.1.2]⟩ :
      p 0 ∈ Icc (-5 : ℝ) 5) h.2
  have hd : Disjoint (half aroundSq true true (-1) 1) (half aroundSq true false (-1) 1) :=
    disjoint_halves fun y hy => (hb y hy).1
  have hs : ∀ c : Bool, Real.sqrt (aroundSq (sign c)) = 1 / 2 := fun c => by
    have : aroundSq (sign c) = (1 / 2) ^ 2 := by
      cases c <;> norm_num [aroundSq, aroundQ, sign]
    rw [this, Real.sqrt_sq (by norm_num)]
  have hpair : ∀ up : Bool, half aroundSq true up (-1) 1 ∩
      range (dumbbell.diagramPoint colour 2) =
      {dumbbell.diagramPoint colour 2 (Sum.inl (if up then 1 else 0 : Fin 2)),
        dumbbell.diagramPoint colour 2 (Sum.inr (if up then 1 else 0 : Fin 2))} := by
    intro up
    ext p
    constructor
    · rintro ⟨hp, c, rfl⟩
      change Fin 2 ⊕ Fin 2 at c
      obtain ⟨-, hy⟩ := mem_half_iff.1 hp
      rw [stick_points] at hy
      simp only [sign, if_true, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hy
      rcases c with k | k <;> fin_cases k <;> cases up <;>
        first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | (exfalso; norm_num [sign] at hy
           have := hs false; have := hs true; simp [sign] at *; linarith)
    · rintro (rfl | rfl) <;> refine ⟨?_, mem_range_self _⟩ <;>
        rw [mem_half_iff] <;> erw [stick_points] <;> have hf := hs false <;> have ht := hs true <;>
        simp only [sign_true, sign_false] at hf ht <;> cases up <;>
        norm_num [sign_true, sign_false, hf, ht, Sum.isRight, Sum.elim]
  rw [hset] at hx ⊢
  rw [hD]
  rcases pairs_of_pieces (P := range (dumbbell.diagramPoint colour 2))
    (half_spec (goesRound_around true).continuous true true (-1) 1)
    (half_spec (goesRound_around true).continuous true false (-1) 1) hd hx with hc | hc
  · exact ⟨Sum.inl (1 : Fin 2), by rw [hc, hpair]; rfl⟩
  · exact ⟨Sum.inl (0 : Fin 2), by rw [hc, hpair]; rfl⟩

/-- The two curves round one hole each are the state of the turnback. -/
theorem isState_apart (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e))
    (hD : D 2 = TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1)) :
    dumbbell.IsState colour D apart := by
  have hb : ∀ x ∈ Icc (1 / 2 : ℝ) 1, 0 ≤ apartSq x ∧ apartSq x ≤ 1 := fun x hx => by
    have hp : 0 ≤ (x - 1 / 2) * (5 - x) :=
      mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    refine ⟨mul_nonneg hp (factor_spec.2.1 x).le, ?_⟩
    have : apartQ x ≤ 1 / 8 := by unfold apartQ; nlinarith [hx.1, hx.2]
    have : (x - 1 / 2) * (5 - x) ≤ 3 := by nlinarith [hx.1, hx.2]
    unfold apartSq
    nlinarith [factor_spec.2.1 x]
  have hcases : ∀ p ∈ apart, p 0 ∈ Icc (-1 : ℝ) 1 → ∃ c,
      sign c * p 0 ∈ Icc (1 / 2 : ℝ) 1 ∧ p 1 ^ 2 = apartSq (sign c * p 0) := by
    rintro p (h | h) hx <;> rw [mem_side_iff] at h
    · exact ⟨false, ⟨h.1.1, by simp [sign]; linarith [hx.1]⟩, h.2⟩
    · exact ⟨true, ⟨h.1.1, by simp [sign]; linarith [hx.2]⟩, h.2⟩
  have hrange : ∀ p ∈ apart, p 0 ∈ Icc (-1 : ℝ) 1 → p 1 ∈ Icc (-1 : ℝ) 1 := fun p hp hx => by
    obtain ⟨c, hc, hy⟩ := hcases p hp hx
    exact abs_le.1 (abs_le_of_sq_le_sq (show p 1 ^ 2 ≤ (1 : ℝ) ^ 2 by
      rw [hy]; linarith [(hb _ hc).2]) zero_le_one)
  refine isState_of_goesRound goesRound_apart D hrange fun x hx => ?_
  let cap : Bool → Set Plane := fun c =>
    half apartSq c true (1 / 2) 1 ∪ half apartSq c false (1 / 2) 1
  have hcap : ∀ c, cap c = {p | sign c * p 0 ∈ Icc (1 / 2 : ℝ) 1 ∧
      p 1 ^ 2 = apartSq (sign c * p 0)} := fun c => (eq_halves fun y hy => (hb y hy).1).symm
  have hset : apart ∩ dumbbell.strip 2 '' (Icc 0 1 ×ˢ Icc (-1) 1) = cap false ∪ cap true := by
    ext p
    rw [mem_inter_iff, mem_stick_iff, mem_union, hcap, hcap]
    constructor
    · rintro ⟨hp, hx, -⟩
      obtain ⟨c, hc⟩ := hcases p hp hx
      cases c
      exacts [Or.inl hc, Or.inr hc]
    · intro hp
      obtain ⟨c, hu, hy⟩ : ∃ c, sign c * p 0 ∈ Icc (1 / 2 : ℝ) 1 ∧
          p 1 ^ 2 = apartSq (sign c * p 0) := hp.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      have hC : p ∈ apart := by
        have := (mem_side_iff c p).2 ⟨⟨hu.1, by linarith [hu.2]⟩, hy⟩
        cases c
        exacts [Or.inl this, Or.inr this]
      have hx : p 0 ∈ Icc (-1 : ℝ) 1 := by
        cases c <;> simp [sign] at hu <;> constructor <;> linarith [hu.1, hu.2]
      exact ⟨hC, hx, hrange p hC hx⟩
  have hd : Disjoint (cap false) (cap true) := by
    rw [hcap, hcap, disjoint_left]
    rintro p ⟨h1, -⟩ ⟨h2, -⟩
    simp [sign] at h1 h2
    linarith [h1.1, h2.1]
  have hcont := (goesRound_apart true).continuous
  have hspec : ∀ c, IsCompact (cap c) ∧ IsPreconnected (cap c) := fun c =>
    ⟨(half_spec hcont c true _ _).1.union (half_spec hcont c false _ _).1,
      isPreconnected_halves hcont c (left_mem_Icc.2 (by norm_num)) (by norm_num [apartSq])⟩
  have hpair : ∀ c : Bool, cap c ∩ range (dumbbell.diagramPoint colour 2) =
      {dumbbell.diagramPoint colour 2 (if c then Sum.inr (0 : Fin 2) else Sum.inl (0 : Fin 2)),
        dumbbell.diagramPoint colour 2
          (if c then Sum.inr (1 : Fin 2) else Sum.inl (1 : Fin 2))} := by
    intro c
    rw [hcap]
    ext p
    constructor
    · rintro ⟨⟨hu, -⟩, d, rfl⟩
      change Fin 2 ⊕ Fin 2 at d
      rw [stick_points] at hu
      rcases d with k | k <;> fin_cases k <;> cases c <;>
        first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | (exfalso; simp [sign] at hu; linarith)
    · rintro (rfl | rfl) <;> refine ⟨?_, mem_range_self _⟩ <;> rw [mem_ofPred_eq] <;>
        erw [stick_points] <;>
        cases c <;> norm_num [sign, apartSq, apartQ, Sum.isRight, Sum.elim]
  rw [hset] at hx ⊢
  rw [hD]
  rcases pairs_of_pieces (P := range (dumbbell.diagramPoint colour 2))
    (hspec false) (hspec true) hd hx with hc | hc
  · exact ⟨Sum.inl (0 : Fin 2), by rw [hc, hpair]; rfl⟩
  · exact ⟨Sum.inr (0 : Fin 2), by rw [hc, hpair]; rfl⟩

end FurtherTheory.Dumbbell

end
