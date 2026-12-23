/-
Loops that show a crossing or its smoothing in a window of angles.
-/
import Canon.Lemmas.Homfly.Annulus.Closure
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Braid.StrandLayer

/-!
# Loops with a window

To exhibit the crossing relation between closures of braids, two neighbouring slots `i` and
`i + 1` are given prescribed paths in a window of angles around `π / 2`, and the strands follow a
given word over the second half turn.  A path in the window is described by a coordinate `w` across
the two slots, carried to the radii between them by `Homfly.AnnulusLoop.winRadius`, and a height.
The coordinate along the window is `Homfly.AnnulusLoop.winTime`.

## Main definitions

* `Homfly.AnnulusLoop.IsWindow P Q b`: the paths `P`, `Q` of the two slots; they exchange the
  slots if `b` is true.
* `Homfly.AnnulusLoop.winR`, `Homfly.AnnulusLoop.winZ`: the loop of a window followed by a word.
* `Homfly.AnnulusLoop.crossP`, `Homfly.AnnulusLoop.crossQ`, `Homfly.AnnulusLoop.smoothP`,
  `Homfly.AnnulusLoop.smoothQ`: the windows of a crossing and of the smoothing.

## Main results

* `Homfly.AnnulusLoop.isConfLoop_win`.
* `Homfly.AnnulusLoop.loopClass_cross`, `Homfly.AnnulusLoop.loopClass_smooth`: the classes of the
  loops are those of the closed braids `σᵢ^(±1) β` and `β`.
-/

noncomputable section

namespace Homfly

namespace AnnulusLoop

open Set Braid Braid.ClosedBraid Skein
open scoped ContDiff

variable {n : ℕ}

/-! ### The radii between two slots -/

/-- The radius over the coordinate `w`: it increases from the radius `n - i - 1` of the slot
`i + 1` at `w = -10` to the radius `n - i` of the slot `i` at `w = 10`, and is positive for
every `w`. -/
def winRadius (i : Fin (n - 1)) (w : ℝ) : ℝ :=
  Real.exp ((Real.log ((n : ℝ) - i) + Real.log ((n : ℝ) - i - 1)) / 2 +
    w / 20 * (Real.log ((n : ℝ) - i) - Real.log ((n : ℝ) - i - 1)))

/-- The inner one of two neighbouring slots has radius at least `1`. -/
theorem one_le_inner (i : Fin (n - 1)) : (1 : ℝ) ≤ (n : ℝ) - i - 1 := by
  have h : (i : ℕ) + 2 ≤ n := by omega
  have : ((i : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast h
  linarith

/-- The radius is positive. -/
theorem winRadius_pos (i : Fin (n - 1)) (w : ℝ) : 0 < winRadius i w :=
  Real.exp_pos _

/-- The radius depends smoothly on the coordinate. -/
theorem contDiff_winRadius (i : Fin (n - 1)) : ContDiff ℝ ∞ (winRadius i) := by
  unfold winRadius
  fun_prop

/-- The logarithm of the outer radius exceeds that of the inner one. -/
theorem log_inner_lt (i : Fin (n - 1)) :
    Real.log ((n : ℝ) - i - 1) < Real.log ((n : ℝ) - i) :=
  Real.log_lt_log (by linarith [one_le_inner i]) (by linarith)

/-- The radius increases with the coordinate. -/
theorem winRadius_strictMono (i : Fin (n - 1)) : StrictMono (winRadius i) := fun v w h => by
  have := log_inner_lt i
  refine Real.exp_lt_exp.2 ?_
  nlinarith

/-- At `w = 10` the radius is that of the slot `i`. -/
theorem winRadius_ten (i : Fin (n - 1)) : winRadius i 10 = (n : ℝ) - i := by
  unfold winRadius
  rw [show (Real.log ((n : ℝ) - i) + Real.log ((n : ℝ) - i - 1)) / 2 +
    10 / 20 * (Real.log ((n : ℝ) - i) - Real.log ((n : ℝ) - i - 1)) = Real.log ((n : ℝ) - i) by
      ring, Real.exp_log (by linarith [one_le_inner i])]

/-- At `w = -10` the radius is that of the slot `i + 1`. -/
theorem winRadius_neg_ten (i : Fin (n - 1)) : winRadius i (-10) = (n : ℝ) - i - 1 := by
  unfold winRadius
  rw [show (Real.log ((n : ℝ) - i) + Real.log ((n : ℝ) - i - 1)) / 2 +
    -10 / 20 * (Real.log ((n : ℝ) - i) - Real.log ((n : ℝ) - i - 1)) =
      Real.log ((n : ℝ) - i - 1) by ring, Real.exp_log (by linarith [one_le_inner i])]

/-- For `|w| ≤ 10` the radius lies between those of the two slots. -/
theorem winRadius_mem (i : Fin (n - 1)) {w : ℝ} (hw : |w| ≤ 10) :
    (n : ℝ) - i - 1 ≤ winRadius i w ∧ winRadius i w ≤ (n : ℝ) - i := by
  rw [← winRadius_neg_ten i, ← winRadius_ten i]
  exact ⟨(winRadius_strictMono i).monotone (abs_le.1 hw).1,
    (winRadius_strictMono i).monotone (abs_le.1 hw).2⟩

/-! ### Windows -/

/-- The coordinate along the window at the angle `θ`: it grows from `-20` to `20` over the first
half turn. -/
def winTime (θ : ℝ) : ℝ := (θ - Real.pi / 2) * (40 / Real.pi)

/-- The angle of the coordinate `u` along the window. -/
def winAngle (u : ℝ) : ℝ := Real.pi / 2 + Real.pi / 40 * u

/-- `Homfly.AnnulusLoop.winAngle` inverts `Homfly.AnnulusLoop.winTime`. -/
theorem winTime_winAngle (u : ℝ) : winTime (winAngle u) = u := by
  unfold winTime winAngle
  field_simp
  ring

/-- `Homfly.AnnulusLoop.winTime` inverts `Homfly.AnnulusLoop.winAngle`. -/
theorem winAngle_winTime (θ : ℝ) : winAngle (winTime θ) = θ := by
  unfold winTime winAngle
  field_simp
  ring

/-- The coordinate grows with the angle. -/
theorem winTime_le_winTime {θ θ' : ℝ} (h : θ ≤ θ') : winTime θ ≤ winTime θ' :=
  mul_le_mul_of_nonneg_right (sub_le_sub_right h _) (by positivity)

/-- The angle grows with the coordinate. -/
theorem winAngle_le_winAngle {u u' : ℝ} (h : u ≤ u') : winAngle u ≤ winAngle u' := by
  have := Real.pi_pos
  unfold winAngle
  nlinarith

/-- The first half turn starts at the coordinate `-20`. -/
theorem winAngle_neg_twenty : winAngle (-20) = 0 := by
  unfold winAngle
  ring

/-- The first half turn ends at the coordinate `20`. -/
theorem winAngle_twenty : winAngle 20 = Real.pi := by
  unfold winAngle
  ring

/-- The paths `P` and `Q` of the coordinates and heights of the slots `i` and `i + 1` in the
window: they are smooth, never meet, start in the two slots and end in them, exchanged if `b` is
true. -/
structure IsWindow (P Q : ℝ → ℝ × ℝ) (b : Bool) : Prop where
  /-- The path of the slot `i` is smooth. -/
  smooth_left : ContDiff ℝ ∞ P
  /-- The path of the slot `i + 1` is smooth. -/
  smooth_right : ContDiff ℝ ∞ Q
  /-- The path of the slot `i` stays between the slots. -/
  abs_left : ∀ u, |(P u).1| ≤ 10
  /-- The path of the slot `i + 1` stays between the slots. -/
  abs_right : ∀ u, |(Q u).1| ≤ 10
  /-- The two paths never meet. -/
  ne : ∀ u, P u ≠ Q u
  /-- Before the coordinate `-10` the paths rest in their slots. -/
  start : ∀ u ≤ (-10 : ℝ), P u = (10, 0) ∧ Q u = (-10, 0)
  /-- From the coordinate `10` on they rest in the slots they end in. -/
  stop : ∀ u, (10 : ℝ) ≤ u → P u = (cond b (-10) 10, 0) ∧ Q u = (cond b 10 (-10), 0)

/-- The permutation of the slots made in a window. -/
def endPerm (i : Fin (n - 1)) (b : Bool) : Equiv.Perm (Fin n) :=
  cond b (BraidGroup.adjSwap n i) 1

/-- The radius and the height of the slot `a` at the coordinate `u` along the window. -/
def slotPos (i : Fin (n - 1)) (P Q : ℝ → ℝ × ℝ) (a : Fin n) (u : ℝ) : ℝ × ℝ :=
  if (a : ℕ) = i then (winRadius i (P u).1, (P u).2)
  else if (a : ℕ) = i + 1 then (winRadius i (Q u).1, (Q u).2)
  else ((n : ℝ) - a, 0)

/-- The place of the slot `i` in the window. -/
theorem slotPos_left (i : Fin (n - 1)) (P Q : ℝ → ℝ × ℝ) {a : Fin n} (ha : (a : ℕ) = i) (u : ℝ) :
    slotPos i P Q a u = (winRadius i (P u).1, (P u).2) :=
  if_pos ha

/-- The place of the slot `i + 1` in the window. -/
theorem slotPos_right (i : Fin (n - 1)) (P Q : ℝ → ℝ × ℝ) {a : Fin n} (ha : (a : ℕ) = i + 1)
    (u : ℝ) : slotPos i P Q a u = (winRadius i (Q u).1, (Q u).2) := by
  rw [slotPos, if_neg (by omega), if_pos ha]

/-- The other slots rest. -/
theorem slotPos_other (i : Fin (n - 1)) (P Q : ℝ → ℝ × ℝ) {a : Fin n} (h₀ : (a : ℕ) ≠ i)
    (h₁ : (a : ℕ) ≠ i + 1) (u : ℝ) : slotPos i P Q a u = ((n : ℝ) - a, 0) := by
  rw [slotPos, if_neg h₀, if_neg h₁]

/-- The strands in the window as paths of the picture plane, followed by the word `v` over the
second half turn. -/
def winPath (i : Fin (n - 1)) (v : List (Fin (n - 1) × Bool)) (P Q : ℝ → ℝ × ℝ) (b : Bool)
    (a : Fin n) (θ : ℝ) : ℂ :=
  (⟨(n : ℝ) - (slotPos i P Q a (winTime θ)).1, -(slotPos i P Q a (winTime θ)).2⟩ : ℂ) +
    (strand v (endPerm i b a) ((θ - Real.pi) / (Real.pi / (v.length + 1))) -
      ((endPerm i b a : ℕ) : ℂ))

variable {i : Fin (n - 1)} {v : List (Fin (n - 1) × Bool)} {P Q : ℝ → ℝ × ℝ} {b : Bool}

/-- The radii in the window are positive. -/
theorem slotPos_pos (a : Fin n) (u : ℝ) : 0 < (slotPos i P Q a u).1 := by
  by_cases h₀ : (a : ℕ) = i
  · rw [slotPos_left i P Q h₀]
    exact winRadius_pos _ _
  by_cases h₁ : (a : ℕ) = i + 1
  · rw [slotPos_right i P Q h₁]
    exact winRadius_pos _ _
  rw [slotPos_other i P Q h₀ h₁]
  simp

/-- The slots other than `i` and `i + 1` lie outside the radii of the window. -/
theorem other_radius (a : Fin n) (h₀ : (a : ℕ) ≠ i) (h₁ : (a : ℕ) ≠ i + 1) :
    (n : ℝ) - i < (n : ℝ) - a ∨ (n : ℝ) - a < (n : ℝ) - i - 1 := by
  rcases lt_or_gt_of_ne h₀ with h | h
  · left
    have : ((a : ℕ) : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · right
    have h' : (i : ℕ) + 2 ≤ (a : ℕ) := by omega
    have : ((i : ℕ) : ℝ) + 2 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast h'
    linarith

/-- Distinct slots are never at one place in the window. -/
theorem slotPos_injective (h : IsWindow P Q b) (u : ℝ) :
    Function.Injective fun a => slotPos i P Q a u := by
  intro a a' he
  simp only at he
  have hP := winRadius_mem i (h.abs_left u)
  have hQ := winRadius_mem i (h.abs_right u)
  have hinj := (winRadius_strictMono i).injective
  have key : ∀ c c' : Fin n, slotPos i P Q c u = slotPos i P Q c' u → (c : ℕ) = i →
      c = c' := fun c c' he h₀ => by
    rw [slotPos_left i P Q h₀] at he
    by_cases h₀' : (c' : ℕ) = i
    · exact Fin.ext (h₀.trans h₀'.symm)
    by_cases h₁' : (c' : ℕ) = i + 1
    · rw [slotPos_right i P Q h₁', Prod.mk.injEq] at he
      exact absurd (Prod.ext (hinj he.1) he.2) (h.ne u)
    rw [slotPos_other i P Q h₀' h₁', Prod.mk.injEq] at he
    rcases other_radius (i := i) c' h₀' h₁' with ho | ho <;> linarith [he.1]
  by_cases h₀ : (a : ℕ) = i
  · exact key a a' he h₀
  by_cases h₀' : (a' : ℕ) = i
  · exact (key a' a he.symm h₀').symm
  by_cases h₁ : (a : ℕ) = i + 1
  · by_cases h₁' : (a' : ℕ) = i + 1
    · exact Fin.ext (h₁.trans h₁'.symm)
    rw [slotPos_right i P Q h₁, slotPos_other i P Q h₀' h₁', Prod.mk.injEq] at he
    rcases other_radius (i := i) a' h₀' h₁' with ho | ho <;> linarith [he.1]
  by_cases h₁' : (a' : ℕ) = i + 1
  · rw [slotPos_right i P Q h₁', slotPos_other i P Q h₀ h₁, Prod.mk.injEq] at he
    rcases other_radius (i := i) a h₀ h₁ with ho | ho <;> linarith [he.1]
  rw [slotPos_other i P Q h₀ h₁, slotPos_other i P Q h₀' h₁', Prod.mk.injEq] at he
  exact Fin.ext (by exact_mod_cast sub_right_inj.1 he.1)

/-- The radii in the window depend smoothly on the coordinate. -/
theorem contDiff_slotPos (h : IsWindow P Q b) (a : Fin n) :
    ContDiff ℝ ∞ (slotPos i P Q a) := by
  by_cases h₀ : (a : ℕ) = i
  · rw [funext (slotPos_left i P Q h₀)]
    exact ((contDiff_winRadius i).comp h.smooth_left.fst).prodMk h.smooth_left.snd
  by_cases h₁ : (a : ℕ) = i + 1
  · rw [funext (slotPos_right i P Q h₁)]
    exact ((contDiff_winRadius i).comp h.smooth_right.fst).prodMk h.smooth_right.snd
  rw [funext (slotPos_other i P Q h₀ h₁)]
  exact contDiff_const

/-- At the start of the window the strands are in their slots. -/
theorem slotPos_start (h : IsWindow P Q b) (a : Fin n) {u : ℝ} (hu : u ≤ -10) :
    slotPos i P Q a u = ((n : ℝ) - a, 0) := by
  by_cases h₀ : (a : ℕ) = i
  · rw [slotPos_left i P Q h₀, (h.start u hu).1, winRadius_ten, h₀]
  by_cases h₁ : (a : ℕ) = i + 1
  · rw [slotPos_right i P Q h₁, (h.start u hu).2, winRadius_neg_ten, h₁]
    push_cast
    ring_nf
  exact slotPos_other i P Q h₀ h₁ u

/-- At the end of the window the strands are in the permuted slots. -/
theorem slotPos_stop (h : IsWindow P Q b) (a : Fin n) {u : ℝ} (hu : 10 ≤ u) :
    slotPos i P Q a u = ((n : ℝ) - (endPerm i b a : ℕ), 0) := by
  by_cases h₀ : (a : ℕ) = i
  · rw [slotPos_left i P Q h₀, (h.stop u hu).1]
    cases b
    · simp [endPerm, winRadius_ten, h₀]
    · simp [endPerm, winRadius_neg_ten, adjSwap_val_left i h₀]
      ring
  by_cases h₁ : (a : ℕ) = i + 1
  · rw [slotPos_right i P Q h₁, (h.stop u hu).2]
    cases b
    · simp [endPerm, winRadius_neg_ten, h₁]
      ring
    · simp [endPerm, winRadius_ten, adjSwap_val_right i h₁]
  rw [slotPos_other i P Q h₀ h₁]
  cases b
  · simp [endPerm]
  · simp [endPerm, adjSwap_val_other i h₀ h₁]

/-- Over the first half turn the path is given by the window. -/
theorem winPath_of_le (a : Fin n) {θ : ℝ} (hθ : θ ≤ Real.pi) :
    winPath i v P Q b a θ =
      ⟨(n : ℝ) - (slotPos i P Q a (winTime θ)).1, -(slotPos i P Q a (winTime θ)).2⟩ := by
  rw [winPath, strand_of_nonpos v _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity)), sub_self, add_zero]

/-- From the end of the window on, the path follows the word. -/
theorem winPath_of_ge (h : IsWindow P Q b) (a : Fin n) {θ : ℝ} (hθ : Real.pi ≤ θ) :
    winPath i v P Q b a θ =
      strand v (endPerm i b a) ((θ - Real.pi) / (Real.pi / (v.length + 1))) := by
  have h20 : winTime Real.pi = 20 := by rw [← winAngle_twenty, winTime_winAngle]
  rw [winPath, slotPos_stop h a (by linarith [winTime_le_winTime hθ])]
  have hc : (⟨(n : ℝ) - ((n : ℝ) - (endPerm i b a : ℕ)), -0⟩ : ℂ) = ((endPerm i b a : ℕ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hc]
  ring

/-- The strands of a window followed by a word are paths of one turn. -/
theorem isBraidPath_win (h : IsWindow P Q b) :
    IsBraidPath (strandPerm v * endPerm i b) (winPath i v P Q b) (2 * Real.pi) where
  nonneg := by positivity
  contDiff a := by
    have hw : ContDiff ℝ ∞ winTime := by unfold winTime; fun_prop
    have h1 : ContDiff ℝ ∞ fun θ => (⟨(n : ℝ) - (slotPos i P Q a (winTime θ)).1,
        -(slotPos i P Q a (winTime θ)).2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.contDiff.comp
        ((contDiff_const.sub ((contDiff_slotPos h a).comp hw).fst).prodMk
          ((contDiff_slotPos h a).comp hw).snd.neg)
    exact h1.add (((contDiff_strand v _).comp
      ((contDiff_id.sub contDiff_const).div_const _)).sub contDiff_const)
  of_nonpos a θ hθ := by
    have h20 : winTime 0 = -20 := by rw [← winAngle_neg_twenty, winTime_winAngle]
    rw [winPath_of_le a (hθ.trans Real.pi_pos.le),
      slotPos_start h a (by linarith [winTime_le_winTime hθ])]
    apply Complex.ext <;> simp
  of_le a θ hθ := by
    rw [winPath_of_ge h a (by linarith [Real.pi_pos]), strand_of_length_le]
    · rfl
    · have hl : (0 : ℝ) < (v.length : ℝ) + 1 := by positivity
      rw [le_div_iff₀ (div_pos Real.pi_pos hl)]
      have : (v.length : ℝ) * (Real.pi / (v.length + 1)) ≤ Real.pi := by
        rw [mul_div_assoc', div_le_iff₀ hl]
        nlinarith [Real.pi_pos]
      linarith
  re_lt a θ := by
    rcases le_total θ Real.pi with hθ | hθ
    · rw [winPath_of_le a hθ]
      have := slotPos_pos (i := i) (P := P) (Q := Q) a (winTime θ)
      show (n : ℝ) - _ < n
      linarith
    · rw [winPath_of_ge h a hθ]
      linarith [(strand_re_mem v (endPerm i b a)
        ((θ - Real.pi) / (Real.pi / (v.length + 1)))).2]

/-- The radii of the loop of a window followed by a word. -/
def winR (i : Fin (n - 1)) (v : List (Fin (n - 1) × Bool)) (P Q : ℝ → ℝ × ℝ) (b : Bool) :
    Fin n → ℝ → ℝ :=
  pathLoopR (strandPerm v * endPerm i b) (winPath i v P Q b) (2 * Real.pi)

/-- The heights of the loop of a window followed by a word. -/
def winZ (i : Fin (n - 1)) (v : List (Fin (n - 1) × Bool)) (P Q : ℝ → ℝ × ℝ) (b : Bool) :
    Fin n → ℝ → ℝ :=
  pathLoopZ (strandPerm v * endPerm i b) (winPath i v P Q b) (2 * Real.pi)

/-- A window followed by a word gives a loop of configurations. -/
theorem isConfLoop_win (h : IsWindow P Q b) :
    IsConfLoop (strandPerm v * endPerm i b) (winR i v P Q b) (winZ i v P Q b) := by
  refine isConfLoop_pathLoop (isBraidPath_win h) fun θ a a' he => ?_
  simp only at he
  rcases le_total θ Real.pi with hθ | hθ
  · rw [winPath_of_le a hθ, winPath_of_le a' hθ, Complex.ext_iff] at he
    exact slotPos_injective h _ (Prod.ext (by simpa using he.1) (by simpa using he.2))
  · rw [winPath_of_ge h a hθ, winPath_of_ge h a' hθ] at he
    exact (endPerm i b).injective (strand_injective v _ he)

/-- The loop over the first half turn. -/
theorem win_of_mem_Icc (h : IsWindow P Q b) (a : Fin n) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    winR i v P Q b a θ = (slotPos i P Q a (winTime θ)).1 ∧
      winZ i v P Q b a θ = (slotPos i P Q a (winTime θ)).2 := by
  have hπ := Real.pi_pos
  have h2 : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
  have hθ' : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
  rw [winR, winZ, pathLoopR_of_mem_Icc (isBraidPath_win h) a h2,
    pathLoopZ_of_mem_Icc (isBraidPath_win h) a h2, hθ', winPath_of_le a hθ.2]
  simp

/-- The loop over the second half turn. -/
theorem win_of_mem_Icc' (h : IsWindow P Q b) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Icc Real.pi (2 * Real.pi)) :
    winR i v P Q b a θ = (n : ℝ) -
        (strand v (endPerm i b a) ((θ - Real.pi) / (Real.pi / (v.length + 1)))).re ∧
      winZ i v P Q b a θ =
        -(strand v (endPerm i b a) ((θ - Real.pi) / (Real.pi / (v.length + 1)))).im := by
  have hπ := Real.pi_pos
  have h2 : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hθ.1], hθ.2⟩
  have hθ' : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
  rw [winR, winZ, pathLoopR_of_mem_Icc (isBraidPath_win h) a h2,
    pathLoopZ_of_mem_Icc (isBraidPath_win h) a h2, hθ', winPath_of_ge h a hθ.1]
  simp

/-- Over the second half turn the loop reads the word. -/
theorem readsOn_win (h : IsWindow P Q b) :
    ReadsOn (winR i v P Q b) (winZ i v P Q b) v (endPerm i b) Real.pi (2 * Real.pi) := by
  have hl : (0 : ℝ) < (v.length : ℝ) + 1 := by positivity
  refine readsOn_of_strand (n : ℝ) (div_pos Real.pi_pos hl) v _ (by linarith [Real.pi_pos]) ?_
    (fun θ hθ a => (win_of_mem_Icc' h a hθ).1) (fun θ hθ a => (win_of_mem_Icc' h a hθ).2)
  have : Real.pi / (v.length + 1) * v.length ≤ Real.pi := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  linarith

/-! ### The windows of a crossing and of the smoothing -/

/-- The identity for `|u| ≤ 7`, bent to the constants `±10` from `±10` on. -/
def hold (u : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((u - 7) / 3)) * (1 - Real.smoothTransition ((-u - 7) / 3)) * u +
    10 * Real.smoothTransition ((u - 7) / 3) - 10 * Real.smoothTransition ((-u - 7) / 3)

/-- The bent identity is smooth. -/
theorem contDiff_hold : ContDiff ℝ ∞ hold := by
  have h1 : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition ((u - 7) / 3) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition ((-u - 7) / 3) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((((contDiff_const.sub h1).mul (contDiff_const.sub h2)).mul contDiff_id).add
    (contDiff_const.mul h1)).sub (contDiff_const.mul h2)

/-- The bent identity is odd. -/
theorem hold_neg (u : ℝ) : hold (-u) = -hold u := by
  unfold hold
  rw [neg_neg]
  ring

/-- Near `0` it is the identity. -/
theorem hold_of_abs_le {u : ℝ} (h : |u| ≤ 7) : hold u = u := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [hold, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From `10` on it is `10`. -/
theorem hold_of_le {u : ℝ} (h : 10 ≤ u) : hold u = 10 := by
  rw [hold, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := (-u - 7) / 3) (by linarith)]
  ring

/-- It is positive at positive arguments and at most `10`. -/
theorem hold_mem_of_pos {u : ℝ} (h : 0 < u) : 0 < hold u ∧ hold u ≤ 10 := by
  rcases le_total u 10 with hu | hu
  · rw [hold, Real.smoothTransition.zero_of_nonpos (x := (-u - 7) / 3) (by linarith)]
    have h0 := Real.smoothTransition.nonneg ((u - 7) / 3)
    have h1 := Real.smoothTransition.le_one ((u - 7) / 3)
    constructor <;> nlinarith
  · rw [hold_of_le hu]
    norm_num

/-- It is bounded by `10`. -/
theorem abs_hold_le (u : ℝ) : |hold u| ≤ 10 := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have := hold_mem_of_pos (neg_pos.2 h)
    rw [hold_neg] at this
    rw [abs_le]
    constructor <;> linarith
  · rw [hold_of_abs_le (by simp), abs_zero]
    norm_num
  · have := hold_mem_of_pos h
    rw [abs_le]
    constructor <;> linarith

/-- The sign of a crossing. -/
def crossSign (b : Bool) : ℝ := cond b 1 (-1)

/-- The path of the slot `i` through a crossing, below the other one for `b = true`. -/
def crossP (b : Bool) (u : ℝ) : ℝ × ℝ := (-hold u, -(crossSign b * hill u))

/-- The path of the slot `i + 1` through a crossing, above the other one for `b = true`. -/
def crossQ (b : Bool) (u : ℝ) : ℝ × ℝ := (hold u, crossSign b * hill u)

/-- The path of the slot `i` through a smoothed crossing. -/
def smoothP (u : ℝ) : ℝ × ℝ := (hold (smoothAbs u), 0)

/-- The path of the slot `i + 1` through a smoothed crossing. -/
def smoothQ (u : ℝ) : ℝ × ℝ := (-hold (smoothAbs u), 0)

/-- The two paths of a crossing form a window that exchanges the slots. -/
theorem isWindow_cross (b : Bool) : IsWindow (crossP b) (crossQ b) true where
  smooth_left := contDiff_hold.neg.prodMk (contDiff_const.mul contDiff_hill).neg
  smooth_right := contDiff_hold.prodMk (contDiff_const.mul contDiff_hill)
  abs_left u := by simpa [crossP] using abs_hold_le u
  abs_right u := by simpa [crossQ] using abs_hold_le u
  ne u he := by
    simp only [crossP, crossQ, Prod.mk.injEq] at he
    have h0 : hold u = 0 := by linarith [he.1]
    rcases lt_trichotomy u 0 with h | rfl | h
    · have := (hold_mem_of_pos (neg_pos.2 h)).1
      rw [hold_neg] at this
      linarith
    · rw [hill_zero] at he
      cases b <;> simp [crossSign] at he <;> linarith [he.2]
    · linarith [(hold_mem_of_pos h).1]
  start u hu := by
    have h1 := hold_of_le (show (10 : ℝ) ≤ -u by linarith)
    rw [hold_neg] at h1
    have h2 : hill u = 0 := hill_of_one_le (by rw [abs_of_neg] <;> linarith)
    simp [crossP, crossQ, h2, show hold u = -10 by linarith]
  stop u hu := by
    have h2 : hill u = 0 := hill_of_one_le (by rw [abs_of_pos] <;> linarith)
    simp [crossP, crossQ, h2, hold_of_le hu]

/-- The two paths of a smoothing form a window that keeps the slots. -/
theorem isWindow_smooth : IsWindow smoothP smoothQ false where
  smooth_left := (contDiff_hold.comp contDiff_smoothAbs).prodMk contDiff_const
  smooth_right := (contDiff_hold.comp contDiff_smoothAbs).neg.prodMk contDiff_const
  abs_left u := abs_hold_le _
  abs_right u := by simpa [smoothQ] using abs_hold_le (smoothAbs u)
  ne u he := by
    simp only [smoothP, smoothQ, Prod.mk.injEq, and_true] at he
    linarith [(hold_mem_of_pos (smoothAbs_pos u)).1]
  start u hu := by
    rw [smoothP, smoothQ, smoothAbs_eq_abs (by nlinarith),
      hold_of_le (by rw [abs_of_neg] <;> linarith)]
    exact ⟨rfl, rfl⟩
  stop u hu := by
    rw [smoothP, smoothQ, smoothAbs_eq_abs (by nlinarith),
      hold_of_le (by rw [abs_of_pos] <;> linarith)]
    exact ⟨rfl, rfl⟩

/-- In the window the radii are ordered as long as the paths of the two slots are. -/
theorem radius_lt (h : IsWindow P Q b) {a a' : Fin n} (hlt : a < a') {u : ℝ}
    (hPQ : (a : ℕ) = i → (a' : ℕ) = i + 1 → (Q u).1 < (P u).1) :
    (slotPos i P Q a' u).1 < (slotPos i P Q a u).1 := by
  have hP := winRadius_mem i (h.abs_left u)
  have hQ := winRadius_mem i (h.abs_right u)
  have hv : (a : ℕ) < (a' : ℕ) := hlt
  have hvR : ((a : ℕ) : ℝ) + 1 ≤ ((a' : ℕ) : ℝ) := by exact_mod_cast hv
  by_cases h₀ : (a : ℕ) = i
  · rw [slotPos_left i P Q h₀]
    by_cases h₁' : (a' : ℕ) = i + 1
    · rw [slotPos_right i P Q h₁']
      exact winRadius_strictMono i (hPQ h₀ h₁')
    · rw [slotPos_other i P Q (by omega) h₁']
      rcases other_radius (i := i) a' (by omega) h₁' with ho | ho
      · rw [h₀] at hvR
        linarith
      · exact ho.trans_le hP.1
  by_cases h₁ : (a : ℕ) = i + 1
  · rw [slotPos_right i P Q h₁, slotPos_other i P Q (by omega) (by omega)]
    rcases other_radius (i := i) a' (by omega) (by omega) with ho | ho
    · rw [h₁, Nat.cast_add, Nat.cast_one] at hvR
      linarith
    · exact ho.trans_le hQ.1
  rw [slotPos_other i P Q h₀ h₁]
  rcases other_radius (i := i) a h₀ h₁ with ho | ho
  · by_cases h₀' : (a' : ℕ) = i
    · rw [slotPos_left i P Q h₀']
      exact hP.2.trans_lt ho
    by_cases h₁' : (a' : ℕ) = i + 1
    · rw [slotPos_right i P Q h₁']
      exact hQ.2.trans_lt ho
    rw [slotPos_other i P Q h₀' h₁']
    dsimp only
    linarith
  · have hi : ((i : ℕ) : ℝ) + 1 < ((a : ℕ) : ℝ) := by linarith
    have hi' : (i : ℕ) + 1 < (a : ℕ) := by exact_mod_cast hi
    rw [slotPos_other i P Q (by omega) (by omega)]
    dsimp only
    linarith

variable {F : Set ℂ} (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)

/-- The loop of a smoothed crossing followed by a word is the closure of the word. -/
theorem loopClass_smooth :
    loopClass hF (isConfLoop_win (v := v) (i := i) isWindow_smooth) =
      braidClass hF (BraidGroup.mk n (FreeGroup.mk v)) := by
  rw [braidClass_mk]
  refine loopClass_eq_of_readsOn hF _ (ConfHomotopic.refl (isConfLoop_win isWindow_smooth))
    (ι := Equiv.refl (Fin n)) (ReadsOn.extend_left Real.pi_pos.le ?_
      (readsOn_win (v := v) (i := i) isWindow_smooth))
  intro θ hθ a a' hlt
  rw [(win_of_mem_Icc isWindow_smooth a hθ).1, (win_of_mem_Icc isWindow_smooth a' hθ).1]
  exact radius_lt isWindow_smooth hlt fun _ _ => by
    have := (hold_mem_of_pos (smoothAbs_pos (winTime θ))).1
    simp only [smoothP, smoothQ]
    linarith

/-- The loop of a crossing followed by a word is the closure of the generator times the word. -/
theorem loopClass_cross (b : Bool) :
    loopClass hF (isConfLoop_win (v := v) (i := i) (isWindow_cross b)) =
      braidClass hF (BraidGroup.mk n (FreeGroup.mk ((i, b) :: v))) := by
  rw [braidClass_mk]
  have hπ := Real.pi_pos
  have h0 := winAngle_neg_twenty
  have hT := winAngle_twenty
  have hl : winAngle (-(1 / 2)) < winAngle (1 / 2) := by unfold winAngle; linarith
  have hl0 : (0 : ℝ) < winAngle (-(1 / 2)) := by unfold winAngle; linarith
  have hl1 : winAngle (1 / 2) < Real.pi := by unfold winAngle; linarith
  have hr : ∀ a : Fin n, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      winR i v (crossP b) (crossQ b) true a θ =
        (slotPos i (crossP b) (crossQ b) a (winTime θ)).1 := fun a θ hθ =>
    (win_of_mem_Icc (isWindow_cross b) a hθ).1
  refine loopClass_eq_of_readsOn hF _ (ConfHomotopic.refl (isConfLoop_win (isWindow_cross b)))
    (ι := Equiv.refl (Fin n)) ⟨winAngle (-(1 / 2)), winAngle (1 / 2), hl0, hl, by linarith,
      ?_, ?_, ReadsOn.extend_left hl1.le ?_ (readsOn_win (isWindow_cross b))⟩
  · intro θ hθ a a' hlt
    rw [hr a θ ⟨hθ.1, by linarith [hθ.2]⟩, hr a' θ ⟨hθ.1, by linarith [hθ.2]⟩]
    refine radius_lt (isWindow_cross b) hlt fun _ _ => ?_
    have hu := winTime_le_winTime hθ.2
    rw [winTime_winAngle] at hu
    have := (hold_mem_of_pos (show (0 : ℝ) < -winTime θ by linarith)).1
    rw [hold_neg] at this
    simp only [crossP, crossQ]
    linarith
  · intro θ hθ
    have hθ' : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine ⟨fun a a' hlt hn => ?_, fun a a' ha ha' => ?_⟩
    · rw [hr a θ hθ', hr a' θ hθ']
      exact radius_lt (isWindow_cross b) hlt fun e e' => absurd ⟨e, e'⟩ hn
    · rw [(win_of_mem_Icc (isWindow_cross b) a hθ').2, (win_of_mem_Icc (isWindow_cross b) a' hθ').2,
        slotPos_left i _ _ (show (a : ℕ) = i from ha),
        slotPos_right i _ _ (show (a' : ℕ) = i + 1 from ha')]
      have hu := winTime_le_winTime hθ.1
      have hu' := winTime_le_winTime hθ.2
      rw [winTime_winAngle] at hu hu'
      have hpos : 0 < hill (winTime θ) :=
        Real.smoothTransition.pos_of_pos (by nlinarith)
      cases b <;> simp [crossP, crossQ, crossSign] <;> linarith
  · intro θ hθ a a' hlt
    have hθ' : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hθ.1], hθ.2⟩
    rw [hr a θ hθ', hr a' θ hθ']
    have hu := winTime_le_winTime hθ.1
    rw [winTime_winAngle] at hu
    have hpos := (hold_mem_of_pos (show (0 : ℝ) < winTime θ by linarith)).1
    have hlt' : BraidGroup.adjSwap n i a < BraidGroup.adjSwap n i a' := hlt
    by_cases hflip : (a : ℕ) = i + 1 ∧ (a' : ℕ) = i
    · rw [slotPos_right i _ _ hflip.1, slotPos_left i _ _ hflip.2]
      refine winRadius_strictMono i ?_
      simp only [crossP, crossQ]
      linarith
    · have hord : a < a' := by
        rw [Fin.lt_def] at hlt' ⊢
        rw [adjSwap_val i a, adjSwap_val i a'] at hlt'
        split_ifs at hlt' <;> omega
      refine radius_lt (isWindow_cross b) hord fun e e' => ?_
      exact absurd hlt' (by
        rw [Fin.lt_def, adjSwap_val_left i e, adjSwap_val_right i e']
        omega)

end AnnulusLoop

end Homfly
