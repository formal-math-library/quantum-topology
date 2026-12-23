import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.IntermediateValue

/-!
# The rim of the mouth of a leg

The mouth of a leg is a rectangle, half of width `7/32` either way and of height one either way.
Its rim has one coordinate on each sheet, growing to the left on that sheet, with the middle of
the left side at `2`, that of the right side at `-2` and the middle of the other sheet at `4` and
`-4`. The points of the curves on a sheet and the places half way between neighbours cut the rim
into arcs, two for each point, one to each side.

## Main definitions

* `LatticeConjectures.Skein.rimPoint`: the point of the rim with a given coordinate.
* `LatticeConjectures.Skein.rimBefore`: the place half way before a point.
* `LatticeConjectures.Skein.rimParam`: the arc from a point to a place half way.

## Main results

* `LatticeConjectures.Skein.rimParam_eq_cases`, `LatticeConjectures.Skein.rimPoint_eq_cases`: when
  two points of arcs are equal.
* `LatticeConjectures.Skein.exists_rimPoint_eq`, `LatticeConjectures.Skein.exists_rimParam_eq`:
  the arcs cover the rim.
-/

open Set

noncomputable section

namespace LatticeConjectures.Skein

/-- A number cut to between `-1` and `1`. -/
def clampUnit (a : ℝ) : ℝ :=
  max (-1) (min 1 a)

/-- The point of the rim at the coordinate `ω` of the sheet `top`. -/
def rimPoint (top : Bool) (ω : ℝ) : ℝ × ℝ :=
  (-(7 / 32) * clampUnit (|ω + 2| - |ω - 2| - ω),
    (if top then 1 else -1) * clampUnit (2 - |ω|))

/-- The coordinate of the point number `i` of `m` points on a sheet. -/
def rimPos (m i : ℕ) : ℝ :=
  8 / 7 * (((i : ℝ) + 1) / ((m : ℝ) + 1) - 1 / 2)

/-- The end of the range of a sheet: half way round when the other sheet has points. -/
def rimEnd (m' : ℕ) : ℝ :=
  if 0 < m' then 2 else 4

/-- The place half way before the point number `i`, for `i` up to the number `m` of points of the
sheet, the other sheet having `m'` points. -/
def rimBefore (m m' i : ℕ) : ℝ :=
  if i = 0 then -rimEnd m' else if i < m then (rimPos m (i - 1) + rimPos m i) / 2 else rimEnd m'

/-- The place half way after (`true`) or before a point. -/
def rimHalf (m m' i : ℕ) (side : Bool) : ℝ :=
  if side then rimBefore m m' (i + 1) else rimBefore m m' i

/-- The arc from a point to a place half way, at even speed up to the offset `δ`. -/
def rimParam (δ : ℝ) (m m' i : ℕ) (side : Bool) (q : ℝ) : ℝ :=
  let a := rimPos m i + (if side then δ else -δ)
  if q ≤ 1 / 2 then rimPos m i + 2 * q * (if side then δ else -δ)
  else (2 - 2 * q) * a + (2 * q - 1) * rimHalf m m' i side

/-- The offsets that keep arcs of neighbours apart. -/
def IsRimOffset (δ : ℝ) (m : ℕ) : Prop :=
  0 < δ ∧ δ < 1 ∧ (2 ≤ m → δ < 4 / 7 / ((m : ℝ) + 1))

/-- Cutting is the identity between the bounds. -/
theorem clampUnit_of_mem {a : ℝ} (h₁ : -1 ≤ a) (h₂ : a ≤ 1) : clampUnit a = a := by
  rw [clampUnit, min_eq_right h₂, max_eq_right h₁]

/-- Cutting above the bounds. -/
theorem clampUnit_of_one_le {a : ℝ} (h : 1 ≤ a) : clampUnit a = 1 := by
  rw [clampUnit, min_eq_left h, max_eq_right (by norm_num)]

/-- Cutting below the bounds. -/
theorem clampUnit_of_le {a : ℝ} (h : a ≤ -1) : clampUnit a = -1 := by
  rw [clampUnit, min_eq_right (by linarith), max_eq_left h]

/-- The rim is continuous. -/
theorem continuous_rimPoint (top : Bool) : Continuous (rimPoint top) := by
  unfold rimPoint clampUnit
  fun_prop

/-- The middle of the near sheet. -/
theorem rimPoint_of_abs_le_one (top : Bool) {ω : ℝ} (h : |ω| ≤ 1) :
    rimPoint top ω = (-(7 / 32) * ω, if top then 1 else -1) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [rimPoint, abs_of_nonneg (by linarith : 0 ≤ ω + 2), abs_of_nonpos (by linarith : ω - 2 ≤ 0),
    clampUnit_of_mem (by linarith) (by linarith), clampUnit_of_one_le (by linarith)]
  ring_nf

/-- The left side. -/
theorem rimPoint_of_mem_left (top : Bool) {ω : ℝ} (h₁ : 1 ≤ ω) (h₂ : ω ≤ 3) :
    rimPoint top ω = (-(7 / 32), (if top then 1 else -1) * (2 - ω)) := by
  rw [rimPoint, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ω),
    clampUnit_of_mem (by linarith) (by linarith : (2 : ℝ) - ω ≤ 1), clampUnit_of_one_le]
  · ring_nf
  · rw [abs_of_nonneg (by linarith : 0 ≤ ω + 2)]
    rcases abs_cases (ω - 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith

/-- The left half of the far sheet. -/
theorem rimPoint_of_mem_far (top : Bool) {ω : ℝ} (h₁ : 3 ≤ ω) (h₂ : ω ≤ 4) :
    rimPoint top ω = (-(7 / 32) * (4 - ω), -(if top then 1 else -1)) := by
  rw [rimPoint, abs_of_nonneg (by linarith : 0 ≤ ω + 2), abs_of_nonneg (by linarith : 0 ≤ ω - 2),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ ω), clampUnit_of_mem (by linarith) (by linarith),
    clampUnit_of_le (by linarith)]
  ring_nf

/-- The rim is symmetrical. -/
theorem rimPoint_neg (top : Bool) (ω : ℝ) :
    rimPoint top (-ω) = (-(rimPoint top ω).1, (rimPoint top ω).2) := by
  have h : ∀ a, clampUnit (-a) = -clampUnit a := fun a => by
    rcases le_total a (-1) with h | h
    · rw [clampUnit_of_le h, clampUnit_of_one_le (by linarith)]; ring
    rcases le_total a 1 with h' | h'
    · rw [clampUnit_of_mem h h', clampUnit_of_mem (by linarith) (by linarith)]
    · rw [clampUnit_of_one_le h', clampUnit_of_le (by linarith)]
  simp only [rimPoint, abs_neg]
  rw [show |-ω + 2| = |ω - 2| by rw [← abs_neg]; ring_nf,
    show |-ω - 2| = |ω + 2| by rw [← abs_neg]; ring_nf,
    show |ω - 2| - |ω + 2| - -ω = -(|ω + 2| - |ω - 2| - ω) by ring, h]
  ring_nf

/-- The two sheets meet at the middles of the sides. -/
theorem rimPoint_two (top : Bool) {ω : ℝ} (h : ω = 2 ∨ ω = -2) :
    rimPoint top ω = rimPoint (!top) ω := by
  have e : clampUnit (2 - |ω|) = 0 := by
    rcases h with rfl | rfl <;> norm_num [clampUnit]
  simp only [rimPoint, e, mul_zero]

/-- The ends of a sheet meet. -/
theorem rimPoint_four (top : Bool) : rimPoint top (-4) = rimPoint top 4 := by
  norm_num [rimPoint, clampUnit]

/-- The left coordinates give the left part of the rim, one point each. -/
theorem rimPoint_inj {top : Bool} {ω ω' : ℝ} (h : ω ∈ Ioc (-4) 4) (h' : ω' ∈ Ioc (-4) 4)
    (he : rimPoint top ω = rimPoint top ω') : ω = ω' := by
  have key : ∀ v : ℝ, v ∈ Icc (0 : ℝ) 4 → ∃ p : ℝ × ℝ, rimPoint top v = p ∧
      p.1 ≤ 0 ∧ (p.1 = 0 → v = 0 ∨ v = 4) ∧
      v = if p.2 * (if top then 1 else -1) = 1 then -(32 / 7) * p.1
        else if p.2 * (if top then 1 else -1) = -1 then 4 + 32 / 7 * p.1
        else 2 - p.2 * (if top then 1 else -1) := by
    intro v hv
    refine ⟨_, rfl, ?_⟩
    have hs : (if top then (1 : ℝ) else -1) * (if top then 1 else -1) = 1 := by
      cases top <;> norm_num
    rcases le_total v 1 with h1 | h1
    · rw [rimPoint_of_abs_le_one top (abs_le.2 ⟨by linarith [hv.1], h1⟩)]
      refine ⟨by linarith [hv.1], fun e => Or.inl (by linarith), ?_⟩
      rw [if_pos hs]; ring
    rcases le_total v 3 with h3 | h3
    · rw [rimPoint_of_mem_left top h1 h3]
      refine ⟨by norm_num, fun e => by norm_num at e, ?_⟩
      have : (if top then (1 : ℝ) else -1) * (2 - v) * (if top then 1 else -1) = 2 - v := by
        rw [mul_right_comm, hs, one_mul]
      simp only [this]
      split_ifs with e₁ e₂ <;> linarith
    · rw [rimPoint_of_mem_far top h3 hv.2]
      refine ⟨by linarith [hv.2], fun e => Or.inr (by linarith), ?_⟩
      rw [if_neg (by rw [neg_mul, hs]; norm_num), if_pos (by rw [neg_mul, hs])]
      ring
  have half : ∀ v v' : ℝ, v ∈ Icc (0 : ℝ) 4 → v' ∈ Icc (0 : ℝ) 4 →
      rimPoint top v = rimPoint top v' → v = v' := by
    intro v v' hv hv' e
    obtain ⟨p, hp, -, -, k⟩ := key v hv
    obtain ⟨p', hp', -, -, k'⟩ := key v' hv'
    obtain rfl : p = p' := hp.symm.trans (e.trans hp')
    exact k.trans k'.symm
  have mixed : ∀ v v' : ℝ, v ∈ Icc (0 : ℝ) 4 → v' ∈ Ioo (0 : ℝ) 4 →
      rimPoint top v ≠ rimPoint top (-v') := by
    intro v v' hv hv' e
    obtain ⟨p, hp, h₁, h₂, -⟩ := key v hv
    obtain ⟨p', hp', h₁', h₂', -⟩ := key v' ⟨hv'.1.le, hv'.2.le⟩
    rw [rimPoint_neg, hp, hp'] at e
    have e₁ : p.1 = -p'.1 := congrArg Prod.fst e
    rcases h₂' (by linarith) with r | r <;> linarith [hv'.1, hv'.2]
  rcases le_or_gt 0 ω with a | a <;> rcases le_or_gt 0 ω' with b | b
  · exact half ω ω' ⟨a, h.2⟩ ⟨b, h'.2⟩ he
  · exact absurd (by rwa [neg_neg]) (mixed ω (-ω') ⟨a, h.2⟩ ⟨by linarith, by linarith [h'.1]⟩)
  · exact absurd (by rw [neg_neg]; exact he.symm)
      (mixed ω' (-ω) ⟨b, h'.2⟩ ⟨by linarith, by linarith [h.1]⟩)
  · refine neg_injective (half (-ω) (-ω') ⟨by linarith, by linarith [h.1]⟩
      ⟨by linarith, by linarith [h'.1]⟩ ?_)
    rw [rimPoint_neg, rimPoint_neg, he]

/-- Coordinates up to the middles of the sides tell the sheets apart. -/
theorem rimPoint_ne {top : Bool} {ω ω' : ℝ} (h : ω ∈ Ioo (-2) 2) (h' : ω' ∈ Icc (-2) 2) :
    rimPoint top ω ≠ rimPoint (!top) ω' := by
  intro e
  have e₂ : (rimPoint top ω).2 = (rimPoint (!top) ω').2 := congrArg Prod.snd e
  have hpos : 0 < clampUnit (2 - |ω|) := by
    have : |ω| < 2 := abs_lt.2 ⟨by linarith [h.1], h.2⟩
    exact lt_max_of_lt_right (lt_min one_pos (by linarith))
  have hnn : 0 ≤ clampUnit (2 - |ω'|) :=
    le_max_of_le_right (le_min zero_le_one (by linarith [abs_le.2 ⟨h'.1, h'.2⟩]))
  cases top <;> simp only [rimPoint, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
    if_pos] at e₂ <;> linarith

/-- The gap between neighbouring points. -/
theorem rimPos_succ (m i : ℕ) : rimPos m (i + 1) = rimPos m i + 8 / 7 / ((m : ℝ) + 1) := by
  simp only [rimPos]
  push_cast
  ring

/-- A point of the sheet lies in its middle. -/
theorem abs_rimPos_lt {m i : ℕ} (hi : i < m) : |rimPos m i| < 4 / 7 := by
  have h₀ : (0 : ℝ) < ((i : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
  have h₁ : ((i : ℝ) + 1) / ((m : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (i : ℝ) < m := by exact_mod_cast hi
    linarith
  rw [abs_lt, rimPos]
  constructor <;> linarith

/-- The end is two or four. -/
theorem rimEnd_cases (m' : ℕ) : (0 < m' ∧ rimEnd m' = 2) ∨ (m' = 0 ∧ rimEnd m' = 4) := by
  unfold rimEnd
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

variable {δ : ℝ} {m m' i : ℕ}

/-- The place before a point and that after it lie apart from it by more than the offset. -/
theorem rimBefore_lt (hδ : IsRimOffset δ m) (hi : i < m) :
    rimBefore m m' i < rimPos m i - δ ∧ rimPos m i + δ < rimBefore m m' (i + 1) := by
  obtain ⟨h₀, h₁, h₂⟩ := hδ
  have hp := abs_lt.1 (abs_rimPos_lt hi)
  have he : 2 ≤ rimEnd m' := by rcases rimEnd_cases m' with h | h <;> linarith [h.2]
  constructor
  · unfold rimBefore
    rcases i with _ | j
    · rw [if_pos rfl]; linarith
    · rw [if_neg (Nat.succ_ne_zero j), if_pos hi, Nat.add_sub_cancel, rimPos_succ]
      have := h₂ (by omega)
      have e : (8 : ℝ) / 7 / ((m : ℝ) + 1) = 2 * (4 / 7 / ((m : ℝ) + 1)) := by ring
      linarith
  · unfold rimBefore
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
    split_ifs with h
    · rw [rimPos_succ]
      have := h₂ (by omega)
      have e : (8 : ℝ) / 7 / ((m : ℝ) + 1) = 2 * (4 / 7 / ((m : ℝ) + 1)) := by ring
      linarith
    · linarith

/-- The places half way grow. -/
theorem rimBefore_mono (hδ : IsRimOffset δ m) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    rimBefore m m' a ≤ rimBefore m m' b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have := rimBefore_lt (m' := m') hδ (i := b) (by omega)
    linarith [ih (by omega), hδ.1]

/-- The last place half way is the end. -/
theorem rimBefore_last (hm : 0 < m) : rimBefore m m' m = rimEnd m' := by
  simp [rimBefore, hm.ne']

/-- The places half way lie between the ends. -/
theorem rimBefore_mem (hδ : IsRimOffset δ m) (hm : 0 < m) {a : ℕ} (ha : a ≤ m) :
    rimBefore m m' a ∈ Icc (-rimEnd m') (rimEnd m') :=
  ⟨rimBefore_mono hδ a.zero_le ha, (rimBefore_mono hδ ha le_rfl).trans (rimBefore_last hm).le⟩

/-- An arc is continuous. -/
theorem continuous_rimParam (δ : ℝ) (m m' i : ℕ) (side : Bool) :
    Continuous (rimParam δ m m' i side) :=
  continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop) fun q hq => by
    subst hq
    ring

/-- The start of an arc. -/
theorem rimParam_zero (δ : ℝ) (m m' i : ℕ) (side : Bool) :
    rimParam δ m m' i side 0 = rimPos m i := by
  simp [rimParam]

/-- The end of an arc. -/
theorem rimParam_one (δ : ℝ) (m m' i : ℕ) (side : Bool) :
    rimParam δ m m' i side 1 = rimHalf m m' i side := by
  norm_num [rimParam]

/-- An arc after a point increases and one before it decreases. -/
theorem rimParam_monotone (hδ : IsRimOffset δ m) (hi : i < m) :
    StrictMono (rimParam δ m m' i true) ∧ StrictAnti (rimParam δ m m' i false) := by
  obtain ⟨h₁, h₂⟩ := rimBefore_lt (m' := m') hδ hi
  have h₀ := hδ.1
  constructor <;> intro q q' hqq <;>
    simp only [rimParam, rimHalf, if_true, if_false, Bool.false_eq_true] <;> split_ifs
  all_goals
    nlinarith [mul_pos (sub_pos.2 hqq) h₀, mul_pos (sub_pos.2 hqq) (sub_pos.2 h₁),
      mul_pos (sub_pos.2 hqq) (sub_pos.2 h₂)]

/-- An arc stays between its point and its place half way. -/
theorem rimParam_mem (hδ : IsRimOffset δ m) (hi : i < m) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    rimParam δ m m' i true q ∈ Icc (rimPos m i) (rimBefore m m' (i + 1)) ∧
      rimParam δ m m' i false q ∈ Icc (rimBefore m m' i) (rimPos m i) := by
  obtain ⟨ht, hf⟩ := rimParam_monotone (m' := m') hδ hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← rimParam_zero δ m m' i true]; exact ht.monotone hq.1
  · exact (ht.monotone hq.2).trans (rimParam_one δ m m' i true).le
  · exact (rimParam_one δ m m' i false).ge.trans (hf.antitone hq.2)
  · rw [← rimParam_zero δ m m' i false]; exact hf.antitone hq.1

/-- Every coordinate between the ends lies on an arc. -/
theorem exists_rimParam_eq (δ : ℝ) (hm : 0 < m) {ω : ℝ}
    (hω : ω ∈ Icc (-rimEnd m') (rimEnd m')) :
    ∃ i side q, i < m ∧ q ∈ Icc (0 : ℝ) 1 ∧ rimParam δ m m' i side q = ω := by
  classical
  have hex : ∃ b, ω ≤ rimBefore m m' (b + 1) :=
    ⟨m - 1, by rw [Nat.sub_add_cancel hm, rimBefore_last hm]; exact hω.2⟩
  have hb : Nat.find hex < m := lt_of_le_of_lt
    (Nat.find_le (by rw [Nat.sub_add_cancel hm, rimBefore_last hm]; exact hω.2))
    (Nat.sub_lt hm Nat.one_pos)
  have hlo : rimBefore m m' (Nat.find hex) ≤ ω := by
    by_cases h0 : Nat.find hex = 0
    · rw [h0]; exact hω.1
    · have h := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at h
      exact (not_le.1 h).le
  rcases le_total (rimPos m (Nat.find hex)) ω with h | h
  · obtain ⟨q, hq, e⟩ := intermediate_value_Icc zero_le_one
      (continuous_rimParam δ m m' (Nat.find hex) true).continuousOn
      (show ω ∈ _ by rw [rimParam_zero, rimParam_one]; exact ⟨h, Nat.find_spec hex⟩)
    exact ⟨_, true, q, hb, hq, e⟩
  · obtain ⟨q, hq, e⟩ := intermediate_value_Icc' zero_le_one
      (continuous_rimParam δ m m' (Nat.find hex) false).continuousOn
      (show ω ∈ _ by rw [rimParam_zero, rimParam_one]; exact ⟨hlo, h⟩)
    exact ⟨_, false, q, hb, hq, e⟩

/-- The places half way are different. -/
theorem rimBefore_lt_rimBefore (hδ : IsRimOffset δ m) {a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    rimBefore m m' a < rimBefore m m' b := by
  obtain ⟨h₁, h₂⟩ := rimBefore_lt (m' := m') hδ (i := a) (by omega)
  linarith [rimBefore_mono (m' := m') hδ (show a + 1 ≤ b by omega) hb, hδ.1]

/-- The other end of a side is its place half way. -/
theorem rimParam_eq_rimHalf_iff (hδ : IsRimOffset δ m) (hi : i < m) {side : Bool} {q : ℝ} :
    rimParam δ m m' i side q = rimHalf m m' i side ↔ q = 1 := by
  obtain ⟨ht, hf⟩ := rimParam_monotone (m' := m') hδ hi
  rw [← rimParam_one δ m m' i side]
  cases side
  · exact hf.injective.eq_iff
  · exact ht.injective.eq_iff

/-- Two points of arcs on one sheet are equal only at a point or at a place half way. -/
theorem rimParam_eq_cases (hδ : IsRimOffset δ m) {i j : ℕ} (hi : i < m) (hj : j < m)
    {side side' : Bool} {q q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1)
    (h : rimParam δ m m' i side q = rimParam δ m m' j side' q') :
    (i = j ∧ (side = side' ∧ q = q' ∨ q = 0 ∧ q' = 0)) ∨
      q = 1 ∧ q' = 1 ∧ (side = true ∧ side' = false ∧ j = i + 1 ∨
        side = false ∧ side' = true ∧ i = j + 1) := by
  wlog hij : i ≤ j generalizing i j side side' q q'
  · rcases this hj hi hq' hq h.symm (le_of_not_ge hij) with ⟨e, e'⟩ | ⟨e₁, e₂, e'⟩
    · exact Or.inl ⟨e.symm, e'.imp (fun r => ⟨r.1.symm, r.2.symm⟩) fun r => ⟨r.2, r.1⟩⟩
    · exact Or.inr ⟨e₂, e₁, e'.symm.imp (fun r => ⟨r.2.1, r.1, r.2.2⟩) fun r => ⟨r.2.1, r.1, r.2.2⟩⟩
  obtain ⟨ht, hf⟩ := rimParam_monotone (m' := m') hδ hi
  have hmem := rimParam_mem (m' := m') hδ hi hq
  have hmem' := rimParam_mem (m' := m') hδ hj hq'
  rcases hij.lt_or_eq with hlt | rfl
  · right
    obtain ⟨hb₁, hb₂⟩ := rimBefore_lt (m' := m') hδ hi
    obtain ⟨hc₁, hc₂⟩ := rimBefore_lt (m' := m') hδ hj
    have hmid := rimBefore_mono (m' := m') hδ (show i + 1 ≤ j from hlt) hj.le
    cases side
    · cases side' <;> linarith [hmem.2.2, hmem'.1.1, hmem'.2.1, hδ.1]
    cases side'
    · have e : rimBefore m m' (i + 1) = rimBefore m m' j := by
        linarith [hmem.1.2, hmem'.2.1]
      have hji : j = i + 1 := by
        by_contra hne
        exact (rimBefore_lt_rimBefore hδ (show i + 1 < j by omega) hj.le).ne e
      refine ⟨(rimParam_eq_rimHalf_iff (m' := m') (side := true) hδ hi).1 ?_,
        (rimParam_eq_rimHalf_iff (m' := m') (side := false) hδ hj).1 ?_,
        Or.inl ⟨rfl, rfl, hji⟩⟩ <;> simp only [rimHalf, if_true, if_false, Bool.false_eq_true] <;>
        linarith [hmem.1.2, hmem'.2.1]
    · linarith [hmem.1.2, hmem'.1.1, hδ.1]
  · left
    refine ⟨rfl, ?_⟩
    have hzero : ∀ s : Bool, ∀ r : ℝ, rimParam δ m m' i s r = rimPos m i → r = 0 := by
      intro s r e
      rw [← rimParam_zero δ m m' i s] at e
      cases s
      · exact hf.injective e
      · exact ht.injective e
    cases side <;> cases side'
    · exact Or.inl ⟨rfl, hf.injective h⟩
    · exact Or.inr ⟨hzero false q (by linarith [hmem.2.2, hmem'.1.1]),
        hzero true q' (by linarith [hmem.2.2, hmem'.1.1])⟩
    · exact Or.inr ⟨hzero true q (by linarith [hmem.1.1, hmem'.2.2]),
        hzero false q' (by linarith [hmem.1.1, hmem'.2.2])⟩
    · exact Or.inl ⟨rfl, ht.injective h⟩

/-- Only the last arc of a sheet comes to the upper end. -/
theorem rimParam_eq_end (hδ : IsRimOffset δ m) (hi : i < m) {side : Bool} {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (h : rimParam δ m m' i side q = rimEnd m') :
    i + 1 = m ∧ side = true ∧ q = 1 := by
  obtain ⟨hb₁, hb₂⟩ := rimBefore_lt (m' := m') hδ hi
  have hmem := rimParam_mem (m' := m') hδ hi hq
  have hlast := rimBefore_last (m' := m') (show 0 < m by omega)
  have hmono := rimBefore_mono (m' := m') hδ (show i + 1 ≤ m from hi) le_rfl
  cases side
  · linarith [hmem.2.2, hδ.1]
  have him : i + 1 = m := by
    by_contra hne
    have := rimBefore_lt_rimBefore (m' := m') hδ (show i + 1 < m by omega) le_rfl
    linarith [hmem.1.2]
  refine ⟨him, rfl, (rimParam_eq_rimHalf_iff (m' := m') (side := true) hδ hi).1 ?_⟩
  simpa [rimHalf, him, hlast] using h

/-- Only the first arc of a sheet comes to the lower end. -/
theorem rimParam_eq_neg_end (hδ : IsRimOffset δ m) (hi : i < m) {side : Bool} {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (h : rimParam δ m m' i side q = -rimEnd m') :
    i = 0 ∧ side = false ∧ q = 1 := by
  obtain ⟨hb₁, hb₂⟩ := rimBefore_lt (m' := m') hδ hi
  have hmem := rimParam_mem (m' := m') hδ hi hq
  have hzero : rimBefore m m' 0 = -rimEnd m' := if_pos rfl
  have hmono := rimBefore_mono (m' := m') hδ (Nat.zero_le i) hi.le
  cases side
  · have hi0 : i = 0 := by
      by_contra hne
      have := rimBefore_lt_rimBefore (m' := m') hδ (Nat.pos_of_ne_zero hne) hi.le
      linarith [hmem.2.1]
    subst hi0
    refine ⟨rfl, rfl, (rimParam_eq_rimHalf_iff (m' := m') (side := false) hδ hi).1 ?_⟩
    simpa [rimHalf, hzero] using h
  · linarith [hmem.1.1, hδ.1]

/-- Two coordinates of the two ranges give one point of the rim only at ends of the ranges. -/
theorem rimPoint_eq_cases {n : Bool → ℕ} {top top' : Bool} (ht : 0 < n top) (ht' : 0 < n top')
    {ω ω' : ℝ} (hω : ω ∈ Icc (-rimEnd (n !top)) (rimEnd (n !top)))
    (hω' : ω' ∈ Icc (-rimEnd (n !top')) (rimEnd (n !top')))
    (h : rimPoint top ω = rimPoint top' ω') :
    top = top' ∧ ω = ω' ∨
      (top' = !top ∧ ω = ω' ∧ (ω = rimEnd (n !top) ∨ ω = -rimEnd (n !top))) ∨
      top = top' ∧ n (!top) = 0 ∧
        (ω = rimEnd (n !top) ∧ ω' = -rimEnd (n !top) ∨
          ω = -rimEnd (n !top) ∧ ω' = rimEnd (n !top)) := by
  rcases Bool.eq_or_eq_not top' top with rfl | rfl
  · rcases rimEnd_cases (n !top') with ⟨hn, he⟩ | ⟨hn, he⟩ <;> rw [he] at hω hω'
    · exact Or.inl ⟨rfl, rimPoint_inj ⟨by linarith [hω.1], by linarith [hω.2]⟩
        ⟨by linarith [hω'.1], by linarith [hω'.2]⟩ h⟩
    · rcases hω.1.lt_or_eq with a | a <;> rcases hω'.1.lt_or_eq with b | b
      · exact Or.inl ⟨rfl, rimPoint_inj ⟨a, hω.2⟩ ⟨b, hω'.2⟩ h⟩
      · rw [← b, rimPoint_four] at h
        exact Or.inr (Or.inr ⟨rfl, hn, Or.inl ⟨(rimPoint_inj ⟨a, hω.2⟩ (by norm_num) h).trans
          he.symm, b.symm.trans (by rw [he])⟩⟩)
      · rw [← a, rimPoint_four] at h
        exact Or.inr (Or.inr ⟨rfl, hn, Or.inr ⟨a.symm.trans (by rw [he]),
          (rimPoint_inj (by norm_num) ⟨b, hω'.2⟩ h).symm.trans he.symm⟩⟩)
      · exact Or.inl ⟨rfl, a.symm.trans b⟩
  · rw [rimEnd, if_pos ht'] at hω
    rw [Bool.not_not, rimEnd, if_pos ht] at hω'
    have hend : ω = 2 ∨ ω = -2 := by
      by_contra hne
      rw [not_or] at hne
      exact rimPoint_ne ⟨hω.1.lt_of_ne (Ne.symm hne.2), hω.2.lt_of_ne hne.1⟩ hω' h
    rw [rimPoint_two top hend] at h
    have e := rimPoint_inj ⟨by linarith [hω.1], by linarith [hω.2]⟩
      ⟨by linarith [hω'.1], by linarith [hω'.2]⟩ h
    refine Or.inr (Or.inl ⟨rfl, e, ?_⟩)
    rwa [rimEnd, if_pos ht']

/-- Every point of the boundary of the rectangle has a coordinate in a range. -/
theorem exists_rimPoint_eq {n : Bool → ℕ} (hn : ∃ top, 0 < n top) {X Z : ℝ}
    (h : |X| ≤ 7 / 32 ∧ |Z| ≤ 1 ∧ (|X| = 7 / 32 ∨ |Z| = 1)) :
    ∃ top ω, 0 < n top ∧ ω ∈ Icc (-rimEnd (n !top)) (rimEnd (n !top)) ∧
      rimPoint top ω = (X, Z) := by
  wlog hX : X ≤ 0 generalizing X with H
  · obtain ⟨top, ω, h₁, h₂, h₃⟩ := H (X := -X) (by rwa [abs_neg]) (by linarith [not_le.1 hX])
    exact ⟨top, -ω, h₁, ⟨by linarith [h₂.2], by linarith [h₂.1]⟩, by
      rw [rimPoint_neg, h₃]; simp⟩
  obtain ⟨hx, hz, hb⟩ := h
  rw [abs_of_nonpos hX] at hx hb
  obtain ⟨hz₁, hz₂⟩ := abs_le.1 hz
  have key : ∀ top : Bool, ∃ ω, ω ∈ Icc (0 : ℝ) 4 ∧
      (0 ≤ (if top then Z else -Z) → ω ≤ 2) ∧ rimPoint top ω = (X, Z) := by
    intro top
    set W := if top then Z else -Z with hW
    have hWs : (if top then (1 : ℝ) else -1) * W = Z := by cases top <;> simp [W]
    have hWb : -1 ≤ W ∧ W ≤ 1 := by cases top <;> simp [W] <;> constructor <;> linarith
    by_cases h1 : W = 1
    · refine ⟨-(32 / 7) * X, ⟨by linarith, by linarith⟩, fun _ => by linarith, ?_⟩
      rw [rimPoint_of_abs_le_one top (abs_le.2 ⟨by linarith, by linarith⟩)]
      refine Prod.ext (by ring) ?_
      rw [← hWs, h1, mul_one]
    by_cases h2 : W = -1
    · refine ⟨4 + 32 / 7 * X, ⟨by linarith, by linarith⟩, fun h0 => by linarith, ?_⟩
      rw [rimPoint_of_mem_far top (by linarith) (by linarith)]
      refine Prod.ext (by ring) ?_
      rw [← hWs, h2, mul_neg_one]
    have hXe : X = -(7 / 32) := by
      rcases hb with hb | hb
      · linarith
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hb with e | e <;> cases top <;>
          simp [W, e] at h1 h2
    refine ⟨2 - W, ⟨by linarith [hWb.2], by linarith [hWb.1]⟩, fun h0 => by linarith, ?_⟩
    rw [rimPoint_of_mem_left top (by linarith [hWb.2]) (by linarith [hWb.1]), sub_sub_cancel, hWs,
      hXe]
  by_cases hboth : 0 < n true ∧ 0 < n false
  · rcases le_total 0 Z with hZ | hZ
    · obtain ⟨ω, hω, h2, he⟩ := key true
      have : ω ≤ 2 := h2 (by simpa using hZ)
      refine ⟨true, ω, hboth.1, ?_, he⟩
      rw [Bool.not_true, rimEnd, if_pos hboth.2]
      exact ⟨by linarith [hω.1], this⟩
    · obtain ⟨ω, hω, h2, he⟩ := key false
      have : ω ≤ 2 := h2 (by simpa using hZ)
      refine ⟨false, ω, hboth.2, ?_, he⟩
      rw [Bool.not_false, rimEnd, if_pos hboth.1]
      exact ⟨by linarith [hω.1], this⟩
  · obtain ⟨top, htop⟩ := hn
    obtain ⟨ω, hω, -, he⟩ := key top
    have h0 : n (!top) = 0 := by cases top <;> simp_all
    refine ⟨top, ω, htop, ?_, he⟩
    rw [h0, rimEnd, if_neg (lt_irrefl 0)]
    exact ⟨by linarith [hω.1], hω.2⟩

end LatticeConjectures.Skein
