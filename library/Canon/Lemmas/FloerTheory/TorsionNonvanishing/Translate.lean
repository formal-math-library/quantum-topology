/-
Small translates of the upper circles of a frame and the pieces of their windings.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Frame

/-!
# Small translates of wound circles

A translate of the core of a wound band by a small height runs through the dual band as a graph
over the height, at an angle within the gap.  After the twist it is the graph of that angle plus
the shift of the winding: it falls from no turns to `-n`, rises to `n`, stays there in the middle
and returns on the far side.  A translate is small when the graph is smooth and, wherever the
angle is outside the gap, moves in the direction of the winding.

## Main definitions

* `FloerTheory.TorsionNonvanishing.Piece`: the three winding pieces with their levels of turns.
* `FloerTheory.TorsionNonvanishing.WindFrame.translateRadius`, `windAngle`: the translate in the
  dual band, before and after the twist.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate`: the small translates.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.existsUnique_height`: on each piece the
  angle takes each value outside the gap at a level of the piece exactly once.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.exists_piece`: and nowhere else.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- The pieces of the winding: down on the near side, up, and back on the far side. -/
inductive Piece
  | fall
  | rise
  | far
  deriving DecidableEq

namespace Piece

/-- The height where a piece starts. -/
def lo : Piece → ℝ
  | fall => -19 / 20
  | rise => -17 / 20
  | far => 13 / 20

/-- The height where it ends. -/
def hi : Piece → ℝ
  | fall => -17 / 20
  | rise => -13 / 20
  | far => 17 / 20

/-- Its heights. -/
def heights (P : Piece) : Set ℝ :=
  Ioo P.lo P.hi

/-- Its turns at the start. -/
def first : Piece → ℤ → ℤ
  | fall, _ => 0
  | rise, n => -n
  | far, n => n

/-- Its turns at the end. -/
def last : Piece → ℤ → ℤ
  | fall, n => -n
  | rise, n => n
  | far, _ => 0

/-- The levels between which it runs. -/
def levels (P : Piece) (n : ℤ) : Finset ℤ :=
  Finset.Ico (min (P.first n) (P.last n)) (max (P.first n) (P.last n))

/-- The direction in which the turns go for a positive winding. -/
def sign : Piece → ℤ
  | fall => -1
  | rise => 1
  | far => -1

variable {n : ℤ} {t : ℝ}

/-- A piece starts before it ends. -/
theorem lo_lt_hi (P : Piece) : P.lo < P.hi := by
  cases P <;> norm_num [lo, hi]

/-- The pieces lie inside the windings. -/
theorem abs_lt_of_mem_Icc {P : Piece} (ht : t ∈ Icc P.lo P.hi) : |t| < 39 / 40 := by
  obtain ⟨h₁, h₂⟩ := ht
  cases P <;> simp only [lo, hi] at h₁ h₂ <;>
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The turns at the start. -/
theorem turns_lo (P : Piece) (n : ℤ) : turns n P.lo = P.first n := by
  cases P
  · simpa [lo, first] using turns_of_le (n := n) le_rfl
  · simpa [lo, first] using turns_turn (n := n)
  · exact turns_middle (by norm_num [lo]) le_rfl

/-- The turns at the end. -/
theorem turns_hi (P : Piece) (n : ℤ) : turns n P.hi = P.last n := by
  cases P
  · simpa [hi, last] using turns_turn (n := n)
  · exact turns_middle le_rfl (by norm_num [hi])
  · simpa [hi, last] using turns_of_ge (n := n) le_rfl

/-- The turns are `n` times those of one turn. -/
theorem _root_.FloerTheory.TorsionNonvanishing.turns_eq_mul (n : ℤ) (t : ℝ) :
    turns n t = n * turns 1 t := by
  simp [turns]

/-- On a piece the turns go strictly in its direction. -/
theorem sign_mul_deriv_turns_pos {P : Piece} (ht : t ∈ P.heights) :
    0 < P.sign * deriv (turns 1) t := by
  obtain ⟨h₁, h₂⟩ := ht
  cases P <;> simp only [lo, hi] at h₁ h₂
  · have e : turns 1 =ᶠ[𝓝 t] fun u => -Real.smoothStep (-19 / 20) (-17 / 20) u :=
      (eventually_le_nhds h₂).mono fun u hu => by simp [turns_fall hu]
    rw [e.deriv_eq, deriv.fun_neg]
    simpa [sign] using Real.deriv_smoothStep_pos h₁ h₂
  · have e : turns 1 =ᶠ[𝓝 t] fun u => 2 * Real.smoothStep (-17 / 20) (-13 / 20) u - 1 := by
      filter_upwards [eventually_ge_nhds h₁, eventually_le_nhds h₂] with u hu hu'
      simp [turns_rise hu (hu'.trans (by norm_num))]
    rw [e.deriv_eq, deriv_sub_const, deriv_const_mul_field]
    simpa [sign] using Real.deriv_smoothStep_pos h₁ h₂
  · have e : turns 1 =ᶠ[𝓝 t] fun u => 1 - Real.smoothStep (13 / 20) (17 / 20) u :=
      (eventually_ge_nhds h₁).mono fun u hu => by
        simp [turns_far ((by norm_num : (-13 / 20 : ℝ) ≤ 13 / 20).trans hu)]
    rw [e.deriv_eq, deriv_const_sub]
    simpa [sign] using Real.deriv_smoothStep_pos h₁ h₂

/-- On a closed piece the turns of one are strictly monotone in its direction. -/
theorem strictMonoOn_sign_mul_turns (P : Piece) :
    StrictMonoOn (fun u => P.sign * turns 1 u) (Icc P.lo P.hi) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_const.mul (contDiff_turns 1).continuous).continuousOn fun u hu => by
      rw [interior_Icc] at hu
      rw [deriv_const_mul_field]
      exact sign_mul_deriv_turns_pos hu

/-- On a piece with a winding the turns are injective. -/
theorem injOn_turns (P : Piece) (hn : n ≠ 0) : InjOn (turns n) (Icc P.lo P.hi) := fun u hu v hv h =>
  P.strictMonoOn_sign_mul_turns.injOn hu hv <| by
    rw [turns_eq_mul n u, turns_eq_mul n v] at h
    simp only [mul_left_cancel₀ (Int.cast_ne_zero.2 hn) h]

/-- On a piece the turns lie between those of its ends. -/
theorem turns_mem_uIcc {P : Piece} (ht : t ∈ Icc P.lo P.hi) :
    turns n t ∈ uIcc (P.first n : ℝ) (P.last n) := by
  rw [← P.turns_lo, ← P.turns_hi, turns_eq_mul n t, turns_eq_mul n P.lo, turns_eq_mul n P.hi]
  have hm := P.strictMonoOn_sign_mul_turns.monotoneOn
  have h₁ := hm (left_mem_Icc.2 P.lo_lt_hi.le) ht ht.1
  have h₂ := hm ht (right_mem_Icc.2 P.lo_lt_hi.le) ht.2
  simp only at h₁ h₂
  have hs : (P.sign : ℝ) = 1 ∨ (P.sign : ℝ) = -1 := by cases P <;> simp [sign]
  rw [mem_uIcc]
  rcases hs with hs | hs <;> rw [hs] at h₁ h₂ <;> rcases le_total (0 : ℝ) n with hn | hn
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩

end Piece

/-- A function with a positive derivative at each of its zeros has at most one on an interval. -/
theorem eq_of_deriv_pos_at_zeros {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ∀ t ∈ I, DifferentiableAt ℝ f t) (hpos : ∀ t ∈ I, f t = 0 → 0 < deriv f t)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hfa : f a = 0) (hfb : f b = 0) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha hfb hfa (le_of_not_ge hab)).symm
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hab hne
  have hsub : Icc a b ⊆ I := hI.out ha hb
  have hright : ∀ c ∈ Icc a b, f c = 0 → ∀ᶠ u in 𝓝[>] c, 0 < f u := fun c hc hfc => by
    have := eventually_nhdsWithin_sign_eq_of_deriv_pos (hpos c (hsub hc) hfc) hfc
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with u hu hcu
    exact sign_eq_one_iff.1 (hu.trans (sign_pos (sub_pos.2 (mem_Ioi.1 hcu))))
  have hleft : ∀ c ∈ Icc a b, f c = 0 → ∀ᶠ u in 𝓝[<] c, f u < 0 := fun c hc hfc => by
    have := eventually_nhdsWithin_sign_eq_of_deriv_pos (hpos c (hsub hc) hfc) hfc
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with u hu huc
    exact sign_eq_neg_one_iff.1 (hu.trans (sign_neg (sub_neg.2 (mem_Iio.1 huc))))
  have hcont : ContinuousOn f (Icc a b) := fun u hu =>
    (hf u (hsub hu)).continuousAt.continuousWithinAt
  obtain ⟨u, ⟨hau, hub⟩, hu⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioo_mem_nhdsGT hlt) (hright a (left_mem_Icc.2 hab) hfa))
  let Z : Set ℝ := Icc u b ∩ f ⁻¹' {0}
  have hZc : IsClosed Z :=
    (hcont.mono (Icc_subset_Icc_left hau.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hZb : BddBelow Z := ⟨u, fun z hz => hz.1.1⟩
  obtain ⟨⟨hcu, hcb⟩, hfc⟩ := hZc.csInf_mem ⟨b, right_mem_Icc.2 hub.le, hfb⟩ hZb
  set c := sInf Z
  have huc : u < c := lt_of_le_of_ne hcu fun e => hu.ne' (e ▸ hfc)
  obtain ⟨v, ⟨hv₁, hv₂⟩, hv⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioo_mem_nhdsLT huc) (hleft c ⟨hau.le.trans hcu, hcb⟩ hfc))
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hv₁.le
    (hcont.mono (Icc_subset_Icc hau.le (hv₂.le.trans hcb))) ⟨hv.le, hu.le⟩
  have : c ≤ w := csInf_le hZb ⟨⟨hw.1, hw.2.trans (hv₂.le.trans hcb)⟩, hfw⟩
  linarith [hw.2]

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- The angle, within the gap, at which the translate by `h` of a wound core is at a height of its
dual band. -/
def translateRadius (h : Fin d → ℝ → ℝ) (i : Fin k) (t : ℝ) : ℝ :=
  Classical.epsilon fun θ =>
    |θ| < F.gap ∧ F.dual i (θ, t) ∈ range (graphCircle (F.band (F.idx i)) (h (F.idx i)))

/-- The angle of the wound translate at a height of the dual band. -/
def windAngle (n : ℤ) (h : Fin d → ℝ → ℝ) (i : Fin k) (t : ℝ) : ℝ :=
  F.translateRadius h i t + turnShift n t

/-- The translates by `h` are *small* for `n` turns: in each dual band the translate is a smooth
graph over the height with angle in the gap, outside which the wound angle moves with the winding,
and near the dual circle its height is within half a turn of the middle of the rising piece. -/
structure IsSmallTranslate (n : ℤ) (h : Fin d → ℝ → ℝ) : Prop where
  /-- The heights are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (h j)
  /-- They are periodic. -/
  periodic : ∀ j, Periodic (h j) (2 * π)
  /-- They stay in the bands. -/
  abs_lt : ∀ j s, |h j s| < 1
  /-- A translate of a dual circle is between the levels `-1` and `1` of the rising piece. -/
  abs_turns : ∀ i s, |turns n (-3 / 4 + h (F.idx i) s / 4)| < 1 / 2
  /-- In a dual band the translate has one angle in the gap at each height. -/
  radius_mem : ∀ i t, |t| < 39 / 40 → |F.translateRadius h i t| < F.gap ∧
    F.dual i (F.translateRadius h i t, t) ∈ range (graphCircle (F.band (F.idx i)) (h (F.idx i)))
  /-- The angle is smooth. -/
  contDiffOn_radius : ∀ i, ContDiffOn ℝ ∞ (F.translateRadius h i) (Ioo (-39 / 40) (39 / 40))
  /-- The translate is nowhere else in the band. -/
  eq_radius : ∀ i (p : ℝ × ℝ), |p.2| < 39 / 40 →
    F.dual i p ∈ range (graphCircle (F.band (F.idx i)) (h (F.idx i))) →
      ∃ l : ℤ, p.1 = F.translateRadius h i p.2 + l * (2 * π)
  /-- Outside the gap the wound angle moves with the winding. -/
  deriv_pos : ∀ i (P : Piece), ∀ t ∈ P.heights,
    (∀ l : ℤ, F.gap ≤ |F.windAngle n h i t - l * (2 * π)|) →
      0 < (P.sign * n : ℤ) * deriv (F.windAngle n h i) t

/-- An angle in a period with none of its translates in the gap is outside the gap. -/
theorem mem_Ioo_of_gap {x : ℝ} (hx : x ∈ Ico 0 (2 * π)) (h : ∀ l : ℤ, F.gap < |x - l * (2 * π)|) :
    x ∈ Ioo F.gap (2 * π - F.gap) := by
  have h₀ := h 0
  have h₁ := h 1
  simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_one, one_mul] at h₀ h₁
  rw [abs_of_nonneg hx.1] at h₀
  rw [abs_of_neg (by linarith [hx.2])] at h₁
  exact ⟨h₀, by linarith⟩

/-- An angle outside the gap in a period is outside it in every period. -/
theorem gap_le_abs_sub {x : ℝ} (hx : x ∈ Ioo F.gap (2 * π - F.gap)) (l m : ℤ) :
    F.gap ≤ |x + l * (2 * π) - m * (2 * π)| := by
  rw [show x + l * (2 * π) - m * (2 * π) = x + (l - m : ℤ) * (2 * π) by push_cast; ring]
  rcases le_or_gt 0 (l - m) with hj | hj
  · have : (0 : ℝ) ≤ (l - m : ℤ) := by exact_mod_cast hj
    exact le_abs.2 (Or.inl (by nlinarith [hx.1, Real.two_pi_pos]))
  · have : ((l - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : l - m ≤ -1)
    exact le_abs.2 (Or.inr (by nlinarith [hx.2, Real.two_pi_pos]))

namespace IsSmallTranslate

variable {F} {n : ℤ} {h : Fin d → ℝ → ℝ} (hh : F.IsSmallTranslate n h) {i : Fin k}

include hh

/-- The wound angle is differentiable. -/
theorem differentiableAt_windAngle {t : ℝ} (ht : |t| < 39 / 40) :
    DifferentiableAt ℝ (F.windAngle n h i) t :=
  (((hh.contDiffOn_radius i).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [(_root_.abs_lt.1 ht).1],
        (_root_.abs_lt.1 ht).2⟩)).differentiableAt
    (by simp)).add
    (((contDiff_const.mul (contDiff_turns n)).differentiable (by simp)) t)

/-- The wound angle is within the gap of the shift. -/
theorem abs_windAngle_sub_lt {t : ℝ} (ht : |t| < 39 / 40) :
    |F.windAngle n h i t - turnShift n t| < F.gap := by
  simpa [windAngle] using (hh.radius_mem i t ht).1

/-- **On each piece each angle outside the gap is met once at each level.** -/
theorem existsUnique_height (i : Fin k) (P : Piece) {x : ℝ} (hx : x ∈ Ioo F.gap (2 * π - F.gap))
    {l : ℤ} (hl : l ∈ P.levels n) :
    ∃! t, t ∈ P.heights ∧ F.windAngle n h i t = x + l * (2 * π) := by
  have hπ := Real.two_pi_pos
  have hdiff : ∀ t ∈ Icc P.lo P.hi, DifferentiableAt ℝ (F.windAngle n h i) t := fun t ht =>
    hh.differentiableAt_windAngle (Piece.abs_lt_of_mem_Icc ht)
  have ha := _root_.abs_lt.1 (hh.abs_windAngle_sub_lt (i := i)
    (Piece.abs_lt_of_mem_Icc (left_mem_Icc.2 P.lo_lt_hi.le)))
  have hb := _root_.abs_lt.1 (hh.abs_windAngle_sub_lt (i := i)
    (Piece.abs_lt_of_mem_Icc (right_mem_Icc.2 P.lo_lt_hi.le)))
  rw [turnShift, Piece.turns_lo] at ha
  rw [turnShift, Piece.turns_hi] at hb
  obtain ⟨hmin, hmax⟩ := Finset.mem_Ico.1 hl
  have key : (F.windAngle n h i P.lo < x + l * (2 * π) ∧ x + l * (2 * π) < F.windAngle n h i P.hi) ∨
      (F.windAngle n h i P.hi < x + l * (2 * π) ∧ x + l * (2 * π) < F.windAngle n h i P.lo) := by
    rcases le_total (P.first n) (P.last n) with e | e
    · rw [min_eq_left e] at hmin
      rw [max_eq_right e] at hmax
      have : (P.first n : ℝ) ≤ l := by exact_mod_cast hmin
      have : (l : ℝ) + 1 ≤ P.last n := by exact_mod_cast hmax
      exact Or.inl ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · rw [min_eq_right e] at hmin
      rw [max_eq_left e] at hmax
      have : (P.last n : ℝ) ≤ l := by exact_mod_cast hmin
      have : (l : ℝ) + 1 ≤ P.first n := by exact_mod_cast hmax
      exact Or.inr ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hcont : ContinuousOn (F.windAngle n h i) (Icc P.lo P.hi) := fun t ht =>
    (hdiff t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, htx⟩ : x + l * (2 * π) ∈ F.windAngle n h i '' Ioo P.lo P.hi := by
    rcases key with hk | hk
    · exact intermediate_value_Ioo P.lo_lt_hi.le hcont hk
    · exact intermediate_value_Ioo' P.lo_lt_hi.le hcont hk
  refine ⟨t, ⟨ht, htx⟩, fun u hu => ?_⟩
  set c : ℝ := ((P.sign * n : ℤ) : ℝ)
  refine eq_of_deriv_pos_at_zeros (f := fun v => c * (F.windAngle n h i v - (x + l * (2 * π))))
    (I := P.heights) ordConnected_Ioo
    (fun v hv => ((hdiff v (Ioo_subset_Icc_self hv)).sub_const _).const_mul _)
    (fun v hv hv0 => ?_) hu.1 ht (by rw [hu.2, sub_self, mul_zero])
      (by rw [htx, sub_self, mul_zero])
  rw [deriv_const_mul_field, deriv_sub_const]
  refine hh.deriv_pos i P v hv fun m => ?_
  have hc : c ≠ 0 := by
    refine Int.cast_ne_zero.2 fun h0 => ?_
    have h0' : n = 0 := (mul_eq_zero.1 h0).resolve_left (by cases P <;> simp [Piece.sign])
    cases P <;> simp [h0', Piece.first, Piece.last] at hmin hmax <;> omega
  rw [sub_eq_zero.1 ((mul_eq_zero.1 hv0).resolve_left hc)]
  exact F.gap_le_abs_sub hx l m

/-- **An angle outside the gap is met only on the pieces, at their levels.** -/
theorem exists_piece (i : Fin k) {x t : ℝ} (hx : x ∈ Ioo F.gap (2 * π - F.gap))
    (ht : |t| < 39 / 40) {l : ℤ} (he : F.windAngle n h i t = x + l * (2 * π)) :
    ∃ P : Piece, t ∈ P.heights ∧ l ∈ P.levels n := by
  have hg := _root_.abs_lt.1 (hh.abs_windAngle_sub_lt (i := i) ht)
  rw [he, turnShift] at hg
  have hπ := Real.two_pi_pos
  have key : ∀ m : ℤ, turns n t ≠ m := fun m hm => by
    have := F.gap_le_abs_sub hx l m
    rw [le_abs] at this
    rw [hm] at hg
    rcases this with h' | h' <;> nlinarith
  obtain ⟨P, hP⟩ : ∃ P : Piece, t ∈ P.heights := by
    by_contra hno
    push Not at hno
    have h₁ := hno .fall
    have h₂ := hno .rise
    have h₃ := hno .far
    simp only [Piece.heights, Piece.lo, Piece.hi, mem_Ioo, not_and, not_lt] at h₁ h₂ h₃
    rcases le_or_gt t (-19 / 20) with c | c
    · exact key 0 (by simpa using turns_of_le c)
    rcases le_or_gt t (-17 / 20) with c' | c'
    · exact key (-n) (by simpa [le_antisymm c' (h₁ c)] using turns_turn (n := n))
    rcases le_or_gt t (13 / 20) with c'' | c''
    · exact key n (turns_middle (h₂ c') c'')
    · exact key 0 (by simpa using turns_of_ge (h₃ c''))
  refine ⟨P, hP, Finset.mem_Ico.2 ?_⟩
  rcases mem_uIcc.1 (Piece.turns_mem_uIcc (n := n) (Ioo_subset_Icc_self hP)) with ⟨c, c'⟩ | ⟨c, c'⟩
  all_goals
    constructor
    · by_contra! hlt
      have hlt' : (l : ℝ) + 1 ≤ min (P.first n : ℝ) (P.last n) := by exact_mod_cast hlt
      have := min_le_left (P.first n : ℝ) (P.last n)
      have := min_le_right (P.first n : ℝ) (P.last n)
      nlinarith [hx.2]
    · by_contra! hle
      have hle' : max (P.first n : ℝ) (P.last n) ≤ l := by exact_mod_cast hle
      have := le_max_left (P.first n : ℝ) (P.last n)
      have := le_max_right (P.first n : ℝ) (P.last n)
      nlinarith [hx.1]

end IsSmallTranslate

end WindFrame

end FloerTheory.TorsionNonvanishing
