/-
A crossing of a closed braid made straight on the torus.
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ConfLoopClosure
import Canon.Lemmas.Homfly.FramedSkein.Spanning.SwitchStrands
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Element
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Extend
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Crossing.Ball

/-!
# Straight strands at a crossing of a closed braid

In the loop of the torus of a closed braid the two strands which cross at a letter are moved,
over a short interval of angles about the middle of the letter, to straight lines of slopes
`1` and `-1`.

## Main results

* `Homfly.TorusLoop.straightY`, `Homfly.TorusLoop.straightY_lt`,
  `Homfly.TorusLoop.homotopic_straightY`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped ContDiff Topology

variable {n : ℕ} (w₁ w₂ : List (Fin (n - 1) × Bool)) (i : Fin (n - 1))

/-- The angle of the second circle at the place `m` across the braid. -/
def levelY (n : ℕ) (m : ℝ) : ℝ := Real.arctan (-((n : ℝ) - m))

/-- The levels grow with the place. -/
theorem levelY_strictMono (n : ℕ) : StrictMono (levelY n) := fun x y h =>
  Real.arctan_strictMono (by linarith)

/-- The angle of the middle of the letter. -/
def midAngle : ℝ := letterAngle w₁ w₂ * (w₁.length + 1 / 2)

/-- The strands in the two slots of the letter on straight lines through the crossing. -/
def crossY (k : Fin n) (θ : ℝ) : ℝ :=
  if (strandPerm w₁ k).val = i.val then levelY n (i.val + 1 / 2) + (θ - midAngle w₁ w₂)
  else if (strandPerm w₁ k).val = i.val + 1 then levelY n (i.val + 1 / 2) - (θ - midAngle w₁ w₂)
  else wordY (switchWord w₁ w₂ i true) k θ

/-- The angles over the first turn, straight within `w` of the crossing. -/
def straightFun (w : ℝ) (k : Fin n) (θ : ℝ) : ℝ :=
  wordY (switchWord w₁ w₂ i true) k θ + plateau w (θ - midAngle w₁ w₂) *
    (crossY w₁ w₂ i k θ - wordY (switchWord w₁ w₂ i true) k θ)

/-- The angles of the closed braid, straight at the crossing. -/
def straightY (w : ℝ) : Fin n → ℝ → ℝ :=
  extend (strandPerm (switchWord w₁ w₂ i true)) 0 0 (straightFun w₁ w₂ i w)

/-- The width `w` is small against the letter and the gaps between the slots. -/
def IsStraightWidth (w : ℝ) : Prop :=
  0 < w ∧ 4 * w ≤ letterAngle w₁ w₂ ∧ levelY n i.val + 4 * w < levelY n (i.val + 1 / 2) ∧
    levelY n (i.val + 1 / 2) + 4 * w < levelY n (i.val + 1)

/-- Small widths exist. -/
theorem exists_isStraightWidth : ∃ w, IsStraightWidth w₁ w₂ i w := by
  have h1 : levelY n i.val < levelY n (i.val + 1 / 2) := levelY_strictMono n (by linarith)
  have h2 : levelY n ((i.val : ℝ) + 1 / 2) < levelY n (i.val + 1) :=
    levelY_strictMono n (by linarith)
  refine ⟨min (letterAngle w₁ w₂ / 4) (min ((levelY n (i.val + 1 / 2) - levelY n i.val) / 8)
    ((levelY n (i.val + 1) - levelY n (i.val + 1 / 2)) / 8)),
    lt_min (by linarith [letterAngle_pos w₁ w₂]) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_⟩
  · linarith [min_le_left (letterAngle w₁ w₂ / 4)
      (min ((levelY n (i.val + 1 / 2) - levelY n i.val) / 8)
        ((levelY n (i.val + 1) - levelY n (i.val + 1 / 2)) / 8))]
  all_goals
    have e := min_le_right (letterAngle w₁ w₂ / 4)
      (min ((levelY n (i.val + 1 / 2) - levelY n i.val) / 8)
        ((levelY n (i.val + 1) - levelY n (i.val + 1 / 2)) / 8))
    linarith [min_le_left ((levelY n (i.val + 1 / 2) - levelY n i.val) / 8)
        ((levelY n (i.val + 1) - levelY n (i.val + 1 / 2)) / 8),
      min_le_right ((levelY n (i.val + 1 / 2) - levelY n i.val) / 8)
        ((levelY n (i.val + 1) - levelY n (i.val + 1 / 2)) / 8)]

variable {w₁ w₂ i} {w : ℝ}

/-- The window lies inside the letter, which lies inside the turn. -/
theorem window_subset (hw : IsStraightWidth w₁ w₂ i w) :
    letterAngle w₁ w₂ * w₁.length < midAngle w₁ w₂ - 3 / 2 * w ∧
      midAngle w₁ w₂ + 3 / 2 * w < letterAngle w₁ w₂ * (w₁.length + 1) ∧
      0 ≤ letterAngle w₁ w₂ * w₁.length ∧
      letterAngle w₁ w₂ * (w₁.length + 1) ≤ 2 * Real.pi := by
  have hδ := letterAngle_pos w₁ w₂
  have hm := letterAngle_mul w₁ w₂
  have h2 : 0 ≤ letterAngle w₁ w₂ * w₂.length := by positivity
  rw [midAngle]
  refine ⟨?_, ?_, by positivity, by linarith⟩ <;> linarith [hw.1, hw.2.1]

/-- Away from the window the straight angles are those of the closed braid. -/
theorem straightY_of_far (hw : IsStraightWidth w₁ w₂ i w) (k : Fin n) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * Real.pi)) (h : 3 / 2 * w ≤ |θ - midAngle w₁ w₂|) :
    straightY w₁ w₂ i w k θ = wordY (switchWord w₁ w₂ i true) k θ := by
  rw [straightY, extend_eq _ _ _ _ (by simpa using hθ), straightFun,
    plateau_eq_zero hw.1 h, zero_mul, add_zero]

/-- After a turn a straight angle is that of the next slot. -/
theorem straightY_add_two_pi (w : ℝ) (k : Fin n) (θ : ℝ) :
    straightY w₁ w₂ i w k (θ + 2 * Real.pi) =
      straightY w₁ w₂ i w (strandPerm (switchWord w₁ w₂ i true) k) θ :=
  extend_zero_add_two_pi _ _ _ _ _

/-- The straight angles are smooth. -/
theorem contDiff_straightY (hw : IsStraightWidth w₁ w₂ i w) (k : Fin n) :
    ContDiff ℝ ∞ (straightY w₁ w₂ i w k) := by
  obtain ⟨h1, h2, h3, h4⟩ := window_subset hw
  have hY : ∀ k, ContDiff ℝ ∞ (wordY (switchWord w₁ w₂ i true) k) :=
    (isLoop_word _).contDiff_y
  refine contDiff_extend (fun a => (hY a).add ?_) (fun a => ?_) k
  · refine ((contDiff_plateau w).comp (contDiff_id.sub contDiff_const)).mul (ContDiff.sub ?_ (hY a))
    unfold crossY
    split_ifs
    · exact contDiff_const.add (contDiff_id.sub contDiff_const)
    · exact contDiff_const.sub (contDiff_id.sub contDiff_const)
    · exact hY a
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (show 0 < midAngle w₁ w₂ - 3 / 2 * w by linarith),
      Metric.ball_mem_nhds (0 : ℝ)
        (show 0 < 2 * Real.pi - (midAngle w₁ w₂ + 3 / 2 * w) by linarith)] with θ hθ hθ'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hθ hθ'
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    rw [plateau_eq_zero hw.1 (le_trans (by linarith) (le_abs_self _)),
      plateau_eq_zero hw.1 (le_trans (by linarith) (neg_le_abs _)), wordY_add_two_pi]
    simp

/-- During the letter the angle of a strand of another slot is the level of its slot. -/
theorem straightY_other (k : Fin n) (hk : (strandPerm w₁ k).val ≠ i.val)
    (hk' : (strandPerm w₁ k).val ≠ i.val + 1) {θ : ℝ}
    (hθ : θ ∈ Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1)))
    (hw : IsStraightWidth w₁ w₂ i w) (hθ' : θ < 2 * Real.pi) :
    straightY w₁ w₂ i w k θ = levelY n (strandPerm w₁ k).val := by
  obtain ⟨-, -, h3, -⟩ := window_subset hw
  rw [straightY, extend_eq _ _ _ _ ⟨h3.trans hθ.1, by simpa using hθ'⟩]
  simp only [straightFun, crossY, if_neg hk, if_neg hk', sub_self, mul_zero, add_zero]
  rw [wordY, strandPos_switchWord_letter w₁ w₂ i true k hθ, halfTurn_other _ hk hk', levelY]
  simp [pagePos]

/-- During the letter its two strands stay between the levels of their slots; in the window they
stay near the crossing. -/
theorem straightY_pair (k : Fin n)
    (hk : (strandPerm w₁ k).val = i.val ∨ (strandPerm w₁ k).val = i.val + 1) {θ : ℝ}
    (hθ : θ ∈ Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1)))
    (hw : IsStraightWidth w₁ w₂ i w) (hθ' : θ < 2 * Real.pi) :
    straightY w₁ w₂ i w k θ ∈ Icc (levelY n i.val) (levelY n (i.val + 1)) ∧
      (|θ - midAngle w₁ w₂| ≤ w → straightY w₁ w₂ i w k θ = crossY w₁ w₂ i k θ) := by
  obtain ⟨-, -, h3, -⟩ := window_subset hw
  rw [straightY, extend_eq _ _ _ _ ⟨h3.trans hθ.1, by simpa using hθ'⟩, straightFun]
  refine ⟨?_, fun h => by rw [plateau_eq_one h]; ring⟩
  have hW : wordY (switchWord w₁ w₂ i true) k θ ∈ Icc (levelY n i.val) (levelY n (i.val + 1)) := by
    have e : wordY (switchWord w₁ w₂ i true) k θ =
        levelY n (halfTurn (i, true) (strandPerm w₁ k)
          (θ / letterAngle w₁ w₂ - w₁.length)).re := by
      rw [wordY, strandPos_switchWord_letter w₁ w₂ i true k hθ, levelY]
      simp [pagePos]
    rw [e]
    rcases hk with hk | hk
    · exact ⟨(levelY_strictMono n).monotone (halfTurn_left_re (i, true) hk _).1,
        (levelY_strictMono n).monotone (halfTurn_left_re (i, true) hk _).2⟩
    · exact ⟨(levelY_strictMono n).monotone (halfTurn_right_re (i, true) hk _).1,
        (levelY_strictMono n).monotone (halfTurn_right_re (i, true) hk _).2⟩
  rcases le_or_gt (3 / 2 * w) |θ - midAngle w₁ w₂| with h | h
  · rw [plateau_eq_zero hw.1 h, zero_mul, add_zero]
    exact hW
  have hL : crossY w₁ w₂ i k θ ∈ Icc (levelY n i.val) (levelY n (i.val + 1)) := by
    rw [abs_lt] at h
    rcases hk with hk | hk
    · rw [crossY, if_pos hk]
      constructor <;> linarith [hw.2.2.1, hw.2.2.2, hw.1]
    · rw [crossY, if_neg (by omega), if_pos hk]
      constructor <;> linarith [hw.2.2.1, hw.2.2.2, hw.1]
  obtain ⟨p0, p1⟩ := plateau_mem w (θ - midAngle w₁ w₂)
  exact (convex_Icc _ _).add_smul_sub_mem hW hL ⟨p0, p1⟩

/-- During the letter the strands keep the order of their slots, the two of the letter until
their crossing, after which they have the opposite order. -/
theorem straightY_lt {k l : Fin n} (hkl : strandPerm w₁ k < strandPerm w₁ l) {θ : ℝ}
    (hθ : θ ∈ Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1)))
    (hw : IsStraightWidth w₁ w₂ i w) (hθ' : θ < 2 * Real.pi) :
    (((strandPerm w₁ k).val = i.val ∧ (strandPerm w₁ l).val = i.val + 1) →
      midAngle w₁ w₂ < θ → straightY w₁ w₂ i w l θ < straightY w₁ w₂ i w k θ) ∧
    ((¬((strandPerm w₁ k).val = i.val ∧ (strandPerm w₁ l).val = i.val + 1) ∨
      θ < midAngle w₁ w₂) → straightY w₁ w₂ i w k θ < straightY w₁ w₂ i w l θ) := by
  obtain ⟨-, -, h3, -⟩ := window_subset hw
  have hδ := letterAngle_pos w₁ w₂
  have hpair : ((strandPerm w₁ k).val = i.val ∧ (strandPerm w₁ l).val = i.val + 1) →
      (midAngle w₁ w₂ < θ → straightY w₁ w₂ i w l θ < straightY w₁ w₂ i w k θ) ∧
        (θ < midAngle w₁ w₂ → straightY w₁ w₂ i w k θ < straightY w₁ w₂ i w l θ) := by
    rintro ⟨hk, hl⟩
    obtain ⟨p0, p1⟩ := plateau_mem w (θ - midAngle w₁ w₂)
    simp only [straightY, extend_eq _ _ _ _ (show θ ∈ Ico 0 (0 + 2 * Real.pi) from
      ⟨h3.trans hθ.1, by simpa using hθ'⟩), straightFun, crossY, if_pos hk,
      if_neg (show (strandPerm w₁ l).val ≠ i.val by omega), if_pos hl, wordY,
      strandPos_switchWord_letter w₁ w₂ i true _ hθ, pagePos]
    constructor <;> intro hm
    · have hs : 1 / 2 < Real.smoothTransition (θ / letterAngle w₁ w₂ - w₁.length) := by
        refine Real.half_lt_smoothTransition ?_
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hδ]
        linarith [show midAngle w₁ w₂ = letterAngle w₁ w₂ * (w₁.length + 1 / 2) from rfl]
      have h := halfTurn_re_lt_of_lt_smoothTransition (i, true) hk hl hs
      have h' := Real.arctan_strictMono (show
        -((n : ℝ) - (halfTurn (i, true) (strandPerm w₁ l) (θ / letterAngle w₁ w₂ - w₁.length)).re) <
        -((n : ℝ) - (halfTurn (i, true) (strandPerm w₁ k) (θ / letterAngle w₁ w₂ - w₁.length)).re)
        by linarith)
      rcases p1.eq_or_lt with e | e
      · rw [e]; linarith
      · nlinarith
    · have hs : Real.smoothTransition (θ / letterAngle w₁ w₂ - w₁.length) < 1 / 2 := by
        refine Real.smoothTransition_lt_half ?_
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ]
        linarith [show midAngle w₁ w₂ = letterAngle w₁ w₂ * (w₁.length + 1 / 2) from rfl]
      have h := halfTurn_re_lt_of_smoothTransition_lt (i, true) hk hl hs
      have h' := Real.arctan_strictMono (show
        -((n : ℝ) - (halfTurn (i, true) (strandPerm w₁ k) (θ / letterAngle w₁ w₂ - w₁.length)).re) <
        -((n : ℝ) - (halfTurn (i, true) (strandPerm w₁ l) (θ / letterAngle w₁ w₂ - w₁.length)).re)
        by linarith)
      rcases p1.eq_or_lt with e | e
      · rw [e]; linarith
      · nlinarith
  refine ⟨fun hp => (hpair hp).1, fun h => ?_⟩
  by_cases hp : (strandPerm w₁ k).val = i.val ∧ (strandPerm w₁ l).val = i.val + 1
  · exact (hpair hp).2 (h.resolve_left (not_not.2 hp))
  have hlt : (strandPerm w₁ k).val < (strandPerm w₁ l).val := hkl
  by_cases hk : (strandPerm w₁ k).val = i.val ∨ (strandPerm w₁ k).val = i.val + 1
  · by_cases hl : (strandPerm w₁ l).val = i.val ∨ (strandPerm w₁ l).val = i.val + 1
    · omega
    rw [straightY_other l (by omega) (by omega) hθ hw hθ']
    refine (straightY_pair k hk hθ hw hθ').1.2.trans_lt (levelY_strictMono n ?_)
    have : (i.val : ℝ) + 2 ≤ (strandPerm w₁ l).val := by
      exact_mod_cast (show i.val + 2 ≤ (strandPerm w₁ l).val by omega)
    linarith
  rw [straightY_other k (by omega) (by omega) hθ hw hθ']
  by_cases hl : (strandPerm w₁ l).val = i.val ∨ (strandPerm w₁ l).val = i.val + 1
  · refine (levelY_strictMono n ?_).trans_le (straightY_pair l hl hθ hw hθ').1.1
    exact_mod_cast (show (strandPerm w₁ k).val < i.val by omega)
  · rw [straightY_other l (by omega) (by omega) hθ hw hθ']
    exact levelY_strictMono n (by exact_mod_cast hlt)

/-- During the letter a strand of another slot is at the height zero and its two strands are at
opposite heights, which are not zero inside. -/
theorem wordH_letter (b : Bool) (k : Fin n) {θ : ℝ}
    (hθ : θ ∈ Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1))) :
    ((strandPerm w₁ k).val ≠ i.val → (strandPerm w₁ k).val ≠ i.val + 1 →
      wordH (switchWord w₁ w₂ i b) k θ = 0) ∧
    ((strandPerm w₁ k).val = i.val → wordH (switchWord w₁ w₂ i b) k θ =
      (bif b then -(1 / 2) else 1 / 2) * crossBump (θ / letterAngle w₁ w₂ - w₁.length)) ∧
    ((strandPerm w₁ k).val = i.val + 1 → wordH (switchWord w₁ w₂ i b) k θ =
      (bif b then 1 / 2 else -(1 / 2)) * crossBump (θ / letterAngle w₁ w₂ - w₁.length)) := by
  rw [wordH, strandPos_switchWord_letter w₁ w₂ i b k hθ]
  refine ⟨fun h h' => ?_, fun h => ?_, fun h => ?_⟩
  · simp [pagePos, halfTurn_other (i, b) h h']
  · simp only [pagePos, halfTurn_left_im (i, b) h]
    cases b <;> simp <;> ring
  · simp only [pagePos, halfTurn_right_im (i, b) h]
    cases b <;> simp <;> ring

/-- Straightening does not change the loop of either sign, up to homotopy. -/
theorem homotopic_straightY (b : Bool) (hw : IsStraightWidth w₁ w₂ i w)
    (H : IsLoop (strandPerm (switchWord w₁ w₂ i true)) (wordY (switchWord w₁ w₂ i true))
      (wordH (switchWord w₁ w₂ i b))) :
    Homotopic (strandPerm (switchWord w₁ w₂ i true)) (wordY (switchWord w₁ w₂ i true))
      (wordH (switchWord w₁ w₂ i b)) (straightY w₁ w₂ i w) (wordH (switchWord w₁ w₂ i b)) := by
  obtain ⟨h1, h2, h3, h4⟩ := window_subset hw
  refine Homotopic.of_pattern_Ico H 0 (contDiff_straightY hw) H.contDiff_h
    (fun a θ => by rw [straightY_add_two_pi, wordY_add_two_pi]) H.shift_h
    fun θ hθ k l hkl => ?_
  rw [zero_add] at hθ
  by_cases hh : wordH (switchWord w₁ w₂ i b) k θ = wordH (switchWord w₁ w₂ i b) l θ
  swap
  · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 hh))
  right
  have hsame : ∀ c, c = k ∨ c = l →
      straightY w₁ w₂ i w c θ = wordY (switchWord w₁ w₂ i true) c θ := by
    intro c hc
    rcases le_or_gt (3 / 2 * w) |θ - midAngle w₁ w₂| with h | h
    · exact straightY_of_far hw c hθ h
    rw [abs_lt] at h
    have hI : θ ∈ Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1)) :=
      ⟨by linarith, by linarith⟩
    by_cases hp : (strandPerm w₁ c).val ≠ i.val ∧ (strandPerm w₁ c).val ≠ i.val + 1
    · rw [straightY_other c hp.1 hp.2 hI hw hθ.2, wordY,
        strandPos_switchWord_letter w₁ w₂ i true c hI, halfTurn_other _ hp.1 hp.2, levelY]
      simp [pagePos]
    exfalso
    have hs : 0 < crossBump (θ / letterAngle w₁ w₂ - w₁.length) := by
      have hδ := letterAngle_pos w₁ w₂
      refine crossBump_pos ?_ ?_
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hδ]; linarith [hw.1]
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ]; linarith [hw.1]
    have hne : (strandPerm w₁ k).val ≠ (strandPerm w₁ l).val := fun e =>
      hkl ((strandPerm w₁).injective (Fin.ext e))
    obtain ⟨k0, kl, kr⟩ := wordH_letter (w₁ := w₁) (w₂ := w₂) (i := i) b k hI
    obtain ⟨l0, ll, lr⟩ := wordH_letter (w₁ := w₁) (w₂ := w₂) (i := i) b l hI
    have hcase : ∀ k : Fin n, (strandPerm w₁ k).val = i.val ∨
        (strandPerm w₁ k).val = i.val + 1 ∨
        ((strandPerm w₁ k).val ≠ i.val ∧ (strandPerm w₁ k).val ≠ i.val + 1) := fun k => by omega
    rcases hcase k with a | a | a <;> rcases hcase l with a' | a' | a'
    all_goals first
      | omega
      | (rcases hc with rfl | rfl <;> omega)
      | skip
    all_goals
      first
        | rw [kl a] at hh
        | rw [kr a] at hh
        | rw [k0 a.1 a.2] at hh
      first
        | rw [ll a'] at hh
        | rw [lr a'] at hh
        | rw [l0 a'.1 a'.2] at hh
      cases b <;> simp only [cond_true, cond_false] at hh <;> nlinarith
  rw [hsame k (Or.inl rfl), hsame l (Or.inr rfl)]
  exact sameGap_self fun e => hkl (H.inj θ k l
    (by rwa [Circle.exp_sub, div_eq_one] at e) hh)

end Homfly.TorusLoop
