/-
The profiles of the steps between the twisted curves with fewer and with more left turns.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProfiles

/-!
# The profiles of the steps

The step `p` of the twisted curve without left turns has the same strands outside the descent,
moved down by `p ξ`; the plateau of the strand `j` in the middle is that of the slot `j - p`,
moved by `p e (j - p)`; and left of the descent the strand `j` may have a wiggle of height
`p κ j`.  The step `0` is the twisted curve itself.  Two choices are used.

* On the seam `e` is `-ζ` at one residue and `ζ` at the others and there is no wiggle: consecutive
  steps meet only at that residue, at the two ends of the plateau.
* In a bridge `e` is `ζ` everywhere and one residue has a wiggle higher than `ξ`: consecutive
  steps meet only on the two sides of the wiggle.

In both cases the step `a q` forms a pair of the same kind with a translate of the twisted curve
with `a` left turns.

## Main definitions

* `KnotFloer.SurgeryFormula.stepLevel`: the levels of a step.
* `KnotFloer.SurgeryFormula.residueShift`: the two values on one residue and on the others.
* `KnotFloer.SurgeryFormula.IsStepPair`: two families of strands that meet twice in the band.

## Main results

* `KnotFloer.SurgeryFormula.stepLevel_zero`: the step `0`.
* `KnotFloer.SurgeryFormula.isBandStrands_stepLevel`: the strands.
* `KnotFloer.SurgeryFormula.deriv_stepLevel_neg`: steep descents.
* `KnotFloer.SurgeryFormula.isStepPair_seam`, `isStepPair_seam_last`,
  `isStepPair_bridge`, `isStepPair_bridge_last`: the four kinds of pairs.
-/

open Set Real
open scoped Real ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

/-- A value on the residue `r` and another on the others. -/
def residueShift (q : ℕ) (r : ℤ) (x y : ℝ) (i : ℤ) : ℝ :=
  if (q : ℤ) ∣ i - r then x else y

/-- The wiggle left of the descent, of height one at `-5 / 8`. -/
def stepBump (θ : ℝ) : ℝ :=
  smoothStep (-(11 / 16)) (-(5 / 8)) θ * (1 - smoothStep (-(5 / 8)) (-(9 / 16)) θ)

/-- The plateau of the strand `j` at the step `p`, above the base. -/
def stepPlateau (q : ℕ) (ε : ℝ) (e : ℤ → ℝ) (p : ℕ) (j : ℤ) : ℝ :=
  slotLevel q ε (j - p) - π + p * e (j - p)

/-- The level of the strand `j` of the step `p`: the twisted curve of base `b - p ξ` with the
plateau moved to `stepPlateau` and the wiggle `p κ j`. -/
def stepLevel (q : ℕ) (n : ℤ) (m : ℕ) (ε b ξ : ℝ) (e κ : ℤ → ℝ) (p : ℕ) (j : ℤ) (θ : ℝ) : ℝ :=
  b - p * ξ + turnLevel q n ε j θ + p * κ j * stepBump θ -
    (slotLevel q ε j - stepPlateau q ε e p j) * smoothStep (-(1 / 2)) (-(1 / 4)) θ -
    (stepPlateau q ε e p j - slotLevel q ε j + m * (2 * π)) * smoothStep (1 / 4) (1 / 2) θ

/-- *A step pair*: the strands `j` of `L'` and `i` of `L` meet only if `j = i + d` and `i` has the
residue `r`, and then once between `l₁` and `h₁` and once between `l₂` and `h₂`, transversally;
at `h₁` their order is not that at `l₁`. -/
structure IsStepPair (q : ℕ) (d r : ℤ) (L' L : ℤ → ℝ → ℝ) (l₁ h₁ l₂ h₂ : ℝ) : Prop where
  /-- The crossings. -/
  meet : ∀ i j θ, L' j θ = L i θ →
    j = i + d ∧ (q : ℤ) ∣ i - r ∧ θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂
  /-- One in the first interval. -/
  existsUnique_first : ∀ i, (q : ℤ) ∣ i - r → ∃! θ, θ ∈ Ioo l₁ h₁ ∧ L' (i + d) θ = L i θ
  /-- One in the second. -/
  existsUnique_second : ∀ i, (q : ℤ) ∣ i - r → ∃! θ, θ ∈ Ioo l₂ h₂ ∧ L' (i + d) θ = L i θ
  /-- They are transverse. -/
  deriv_ne : ∀ i j θ, L' j θ = L i θ → deriv (L' j) θ ≠ deriv (L i) θ
  /-- The order changes over the first interval. -/
  order : ∀ i, (q : ℤ) ∣ i - r →
    (L' (i + d) l₁ - L i l₁) * (L' (i + d) h₁ - L i h₁) < 0

variable {q : ℕ} {n : ℤ} {m : ℕ} {ε b ξ ζ K : ℝ} {e κ : ℤ → ℝ} {p : ℕ} {i j r : ℤ} {θ : ℝ}

/-- The shift only depends on the residue. -/
theorem residueShift_add_mul (x y : ℝ) (i k : ℤ) :
    residueShift q r x y (i + k * q) = residueShift q r x y i := by
  unfold residueShift
  rw [show i + k * q - r = i - r + k * q by ring]
  simp only [Int.dvd_add_mul_self]

/-- The shift between two bounds. -/
theorem residueShift_mem {x y lo hi : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (i : ℤ) :
    residueShift q r x y i ∈ Icc lo hi := by
  unfold residueShift
  split_ifs
  exacts [hx, hy]

/-- The wiggle is smooth. -/
theorem contDiff_stepBump : ContDiff ℝ ∞ stepBump :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

/-- The wiggle is between zero and one. -/
theorem stepBump_mem (θ : ℝ) : stepBump θ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.2 (smoothTransition.le_one _)),
    mul_le_one₀ (smoothTransition.le_one _) (sub_nonneg.2 (smoothTransition.le_one _))
      (sub_le_self _ (smoothTransition.nonneg _))⟩

/-- The wiggle begins at `-11 / 16`. -/
theorem stepBump_of_le (h : θ ≤ -(11 / 16)) : stepBump θ = 0 := by
  rw [stepBump, smoothStep_of_le (by norm_num) h, zero_mul]

/-- It ends at `-9 / 16`. -/
theorem stepBump_of_ge (h : -(9 / 16) ≤ θ) : stepBump θ = 0 := by
  rw [stepBump, smoothStep_of_ge (show (-(5 / 8) : ℝ) < -(9 / 16) by norm_num) h, sub_self,
    mul_zero]

/-- The levels of a step are smooth. -/
theorem contDiff_stepLevel : ContDiff ℝ ∞ (stepLevel q n m ε b ξ e κ p j) :=
  (((contDiff_const.add contDiff_turnLevel).add (contDiff_const.mul contDiff_stepBump)).sub
    (contDiff_const.mul (contDiff_smoothStep _ _))).sub
      (contDiff_const.mul (contDiff_smoothStep _ _))

/-- Left of the descent a strand is in its slot, up to its wiggle. -/
theorem stepLevel_of_le (h : θ ≤ -(1 / 2)) :
    stepLevel q n m ε b ξ e κ p j θ = b - p * ξ + slotLevel q ε j + p * κ j * stepBump θ := by
  rw [stepLevel, turnLevel_of_le (by linarith), smoothStep_of_le (by norm_num) h,
    smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- Up to the middle it goes from its slot to its plateau. -/
theorem stepLevel_of_le_middle (h₀ : -(9 / 16) ≤ θ) (h : θ ≤ 1 / 4) :
    stepLevel q n m ε b ξ e κ p j θ = b - p * ξ +
      ((1 - smoothStep (-(1 / 2)) (-(1 / 4)) θ) * slotLevel q ε j +
        smoothStep (-(1 / 2)) (-(1 / 4)) θ * stepPlateau q ε e p j) := by
  rw [stepLevel, turnLevel_of_le (by linarith), smoothStep_of_le (by norm_num) h,
    stepBump_of_ge h₀]
  ring

/-- From the middle it goes from its plateau to the slot `m` turns lower. -/
theorem stepLevel_of_ge_middle (hq : 0 < q) (h : -(1 / 4) ≤ θ) (h' : θ ≤ 5 / 8) :
    stepLevel q n m ε b ξ e κ p j θ = b - p * ξ +
      ((1 - smoothStep (1 / 4) (1 / 2) θ) * stepPlateau q ε e p j +
        smoothStep (1 / 4) (1 / 2) θ * slotLevel q ε (j - m * q)) := by
  rw [stepLevel, turnLevel_of_le h', smoothStep_of_ge (by norm_num) h,
    stepBump_of_ge (le_trans (by norm_num) h),
    show j - (m : ℤ) * q = j + (-(m : ℤ)) * q by ring, slotLevel_add_mul hq]
  push_cast
  ring

/-- Right of the descent it is the turning strand `m` turns lower. -/
theorem stepLevel_of_ge (hq : 0 < q) (h : 1 / 2 ≤ θ) :
    stepLevel q n m ε b ξ e κ p j θ = b - p * ξ + turnLevel q n ε (j - m * q) θ := by
  rw [stepLevel, smoothStep_of_ge (by norm_num) (by linarith : -(1 / 4) ≤ θ),
    stepBump_of_ge (by linarith),
    smoothStep_of_ge (by norm_num) h, show j - (m : ℤ) * q = j + (-(m : ℤ)) * q by ring,
    turnLevel_add_mul hq]
  push_cast
  ring

/-- In the middle it is on its plateau. -/
theorem stepLevel_middle (h : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    stepLevel q n m ε b ξ e κ p j θ = b - p * ξ + stepPlateau q ε e p j := by
  rw [stepLevel_of_le_middle (le_trans (by norm_num) h.1) h.2,
    smoothStep_of_ge (by norm_num) h.1]
  ring

/-- **The step `0` is the twisted curve without left turns.** -/
theorem stepLevel_zero (j : ℤ) :
    stepLevel q n m ε b ξ e κ 0 j = twistLevel q n m 0 ε b j := funext fun θ => by
  simp only [stepLevel, stepPlateau, twistLevel, twistDescent, Nat.cast_zero, zero_mul,
    sub_zero, mul_zero, add_zero, zero_add]
  ring

/-- A convex combination of two positive numbers is positive. -/
private theorem pos_of_convex {u x y : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - u) * x + u * y := by
  rcases h0.eq_or_lt with rfl | hu
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) hx.le) (mul_pos hu hy)

/-- Two steps whose gaps have one sign at the slots, on the wiggle and at the plateaus do not
meet, except perhaps on a part of the wiggle where that is not asked. -/
private theorem stepLevel_lt (hq : 0 < q) {p' : ℕ}
    (hslot : ∀ θ', b - p * ξ + turnLevel q n ε i θ' < b - p' * ξ + turnLevel q n ε j θ')
    (hwig : θ < -(9 / 16) → b - p * ξ + slotLevel q ε i + p * κ i * stepBump θ <
      b - p' * ξ + slotLevel q ε j + p' * κ j * stepBump θ)
    (hplat : b - p * ξ + stepPlateau q ε e p i < b - p' * ξ + stepPlateau q ε e p' j) :
    stepLevel q n m ε b ξ e κ p i θ < stepLevel q n m ε b ξ e κ p' j θ := by
  have hl := hslot (0 : ℝ)
  rw [turnLevel_of_le (by norm_num), turnLevel_of_le (by norm_num)] at hl
  rcases lt_or_ge θ (-(9 / 16)) with h₀ | h₀
  · rw [stepLevel_of_le (by linarith), stepLevel_of_le (by linarith)]
    exact hwig h₀
  rcases le_or_gt θ (1 / 4) with h | h
  · have := pos_of_convex (smoothTransition.nonneg _) (smoothTransition.le_one _)
      (sub_pos.2 hl) (sub_pos.2 hplat) (u := smoothStep (-(1 / 2)) (-(1 / 4)) θ)
    rw [stepLevel_of_le_middle h₀ h, stepLevel_of_le_middle h₀ h]
    linarith
  rcases le_or_gt θ (1 / 2) with h' | h'
  · have hr : b - p * ξ + slotLevel q ε (i - m * q) < b - p' * ξ + slotLevel q ε (j - m * q) := by
      rw [show i - (m : ℤ) * q = i + (-(m : ℤ)) * q by ring,
        show j - (m : ℤ) * q = j + (-(m : ℤ)) * q by ring, slotLevel_add_mul hq,
        slotLevel_add_mul hq]
      linarith
    have := pos_of_convex (smoothTransition.nonneg _) (smoothTransition.le_one _)
      (sub_pos.2 hplat) (sub_pos.2 hr) (u := smoothStep (1 / 4) (1 / 2) θ)
    rw [stepLevel_of_ge_middle hq (by linarith) (by linarith),
      stepLevel_of_ge_middle hq (by linarith) (by linarith)]
    linarith
  · have hr := hslot θ
    rw [stepLevel_of_ge hq h'.le, stepLevel_of_ge hq h'.le,
      show i - (m : ℤ) * q = i + (-(m : ℤ)) * q by ring,
      show j - (m : ℤ) * q = j + (-(m : ℤ)) * q by ring, turnLevel_add_mul hq,
      turnLevel_add_mul hq]
    linarith

section Strands

variable (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (he : ∀ i, |e i| ≤ ζ)
  (hκ : ∀ i, κ i ∈ Icc 0 K) (hζp : 2 * p * ζ < ε) (hKp : p * K < ε)

include hq hε hεq he hζp in
/-- The plateaus are in the order of the strands. -/
theorem stepPlateau_lt (hij : i < j) : stepPlateau q ε e p i < stepPlateau q ε e p j := by
  have h := slotLevel_add_le hq hε hεq (sub_lt_sub_right hij (p : ℤ))
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hi := mul_le_mul_of_nonneg_left (abs_le.1 (he (i - p))).2 hp0
  have hj := mul_le_mul_of_nonneg_left (abs_le.1 (he (j - p))).1 hp0
  simp only [stepPlateau]
  linarith

include hq hε hεq he hκ hζp hKp in
/-- **The strands of a step**, of slope `(n + q m) / q`. -/
theorem isBandStrands_stepLevel (hn : IsCoprime (q : ℤ) n)
    (heper : ∀ i k : ℤ, e (i + k * q) = e i) (hκper : ∀ i k : ℤ, κ (i + k * q) = κ i) :
    IsBandStrands q (n + q * m) ε (b - p * ξ) (stepLevel q n m ε b ξ e κ p) where
  pos := hq
  coprime := hn.add_mul_left_right m
  contDiff _ := contDiff_stepLevel
  add_q j θ := by
    have e1 := turnLevel_add_mul (n := n) (ε := ε) (θ := θ) hq j 1
    have e2 : stepPlateau q ε e p (j + q) = stepPlateau q ε e p j + 2 * π := by
      rw [stepPlateau, stepPlateau, show j + (q : ℤ) - p = j - p + 1 * q by ring,
        slotLevel_add_mul hq, heper]
      push_cast
      ring
    have e3 := slotLevel_add_mul hq ε j 1
    have e4 := hκper j 1
    simp only [one_mul, Int.cast_one] at e1 e3 e4
    simp only [stepLevel, e1, e2, e3, e4]
    ring
  strictMono θ i j hij := stepLevel_lt hq
    (fun θ' => by linarith [turnLevel_add_le (n := n) (θ := θ') hq hε hεq hij])
    (fun _ => by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have := slotLevel_add_le hq hε hεq hij
      have := mul_le_mul (mul_le_mul_of_nonneg_left (hκ i).2 hp0) (stepBump_mem θ).2
        (stepBump_mem θ).1 (mul_nonneg hp0 ((hκ i).1.trans (hκ i).2))
      have := mul_nonneg (mul_nonneg hp0 (hκ j).1) (stepBump_mem θ).1
      linarith)
    (by linarith [stepPlateau_lt hq hε hεq he hζp hij])
  left j θ h := by
    rw [stepLevel_of_le (h.trans (by norm_num)), stepBump_of_le (h.trans (by norm_num))]
    ring
  right j θ h := by
    rw [stepLevel_of_ge hq ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans h), turnLevel_of_ge h,
      show j - (m : ℤ) * q - n = j - (n + q * m) by ring]

include hq hε hεq he in
/-- The left descent falls. -/
theorem stepPlateau_lt_slotLevel (hπ : p * ζ < π) (j : ℤ) :
    stepPlateau q ε e p j < slotLevel q ε j := by
  have h := (strictMono_slotLevel hq hε hεq).monotone (show j - p ≤ j by omega)
  have ho := mul_le_mul_of_nonneg_left (abs_le.1 (he (j - p))).2 (Nat.cast_nonneg (α := ℝ) p)
  simp only [stepPlateau]
  linarith

include hq hε hεq he in
/-- The right one does. -/
theorem slotLevel_lt_stepPlateau (hπ : p * ζ < π) (hpm : p + q ≤ q * m) (j : ℤ) :
    slotLevel q ε (j - m * q) < stepPlateau q ε e p j := by
  have h := (strictMono_slotLevel hq hε hεq).monotone
    (show j + (1 - (m : ℤ)) * q ≤ j - p by
      have : (p : ℤ) + q ≤ q * m := by exact_mod_cast hpm
      linarith)
  rw [slotLevel_add_mul hq] at h
  have ho := mul_le_mul_of_nonneg_left (abs_le.1 (he (j - p))).1 (Nat.cast_nonneg (α := ℝ) p)
  rw [show j - (m : ℤ) * q = j + (-(m : ℤ)) * q by ring, slotLevel_add_mul hq]
  push_cast at h ⊢
  simp only [stepPlateau]
  linarith

include hq hε hεq he in
/-- **Both halves of the descent are steep.** -/
theorem deriv_stepLevel_neg (hπ : p * ζ < π) (hpm : p + q ≤ q * m)
    (hθ : θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2)) :
    deriv (stepLevel q n m ε b ξ e κ p j) θ < 0 := by
  have h58 : θ < 5 / 8 := by rcases hθ with h | h <;> linarith [h.1, h.2]
  have h916 : -(9 / 16) < θ := by rcases hθ with h | h <;> linarith [h.1, h.2]
  have hev : stepLevel q n m ε b ξ e κ p j =ᶠ[nhds θ] fun u => b - p * ξ + slotLevel q ε j -
      (slotLevel q ε j - stepPlateau q ε e p j) * smoothStep (-(1 / 2)) (-(1 / 4)) u -
      (stepPlateau q ε e p j - slotLevel q ε j + m * (2 * π)) *
        smoothStep (1 / 4) (1 / 2) u := by
    filter_upwards [Ioo_mem_nhds h916 h58] with u hu
    rw [stepLevel, turnLevel_of_le hu.2.le, stepBump_of_ge hu.1.le]
    ring
  have hd : ∀ lo hi : ℝ, HasDerivAt (smoothStep lo hi) (deriv (smoothStep lo hi) θ) θ :=
    fun lo hi => ((contDiff_smoothStep lo hi).differentiable (by simp) θ).hasDerivAt
  have e' : HasDerivAt (fun u => b - p * ξ + slotLevel q ε j -
      (slotLevel q ε j - stepPlateau q ε e p j) * smoothStep (-(1 / 2)) (-(1 / 4)) u -
      (stepPlateau q ε e p j - slotLevel q ε j + m * (2 * π)) * smoothStep (1 / 4) (1 / 2) u)
      (0 - (slotLevel q ε j - stepPlateau q ε e p j) *
          deriv (smoothStep (-(1 / 2)) (-(1 / 4))) θ -
        (stepPlateau q ε e p j - slotLevel q ε j + m * (2 * π)) *
          deriv (smoothStep (1 / 4) (1 / 2)) θ) θ :=
    ((hasDerivAt_const θ _).sub ((hd _ _).const_mul _)).sub ((hd _ _).const_mul _)
  rw [hev.deriv_eq, e'.deriv]
  have hl := stepPlateau_lt_slotLevel hq hε hεq he hπ j
  have hr := slotLevel_lt_stepPlateau hq hε hεq he hπ hpm j
  rw [show j - (m : ℤ) * q = j + (-(m : ℤ)) * q by ring, slotLevel_add_mul hq] at hr
  push_cast at hr
  rcases hθ with h | h
  · have := mul_pos (sub_pos.2 hl) (deriv_smoothStep_pos h.1 h.2)
    have := mul_nonneg (show 0 ≤ stepPlateau q ε e p j - slotLevel q ε j + m * (2 * π) by linarith)
      ((monotone_smoothStep (show (1 / 4 : ℝ) < 1 / 2 by norm_num)).deriv_nonneg (x := θ))
    linarith
  · have := mul_nonneg (sub_pos.2 hl).le
      ((monotone_smoothStep (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num)).deriv_nonneg (x := θ))
    have := mul_pos (show 0 < stepPlateau q ε e p j - slotLevel q ε j + m * (2 * π) by linarith)
      (deriv_smoothStep_pos h.1 h.2)
    linarith

include hq hε hεq he hκ in
/-- A strand below its predecessor or further above it than its successor does not meet it at the
next step. -/
theorem stepLevel_succ_ne (hξ : 0 ≤ ξ) (hζ' : (2 * p + 1) * ζ + ξ < ε)
    (hK : (p + 1) * K + ξ < ε) (hij : j < i ∨ i + 1 < j) :
    stepLevel q n m ε b ξ e κ (p + 1) j θ ≠ stepLevel q n m ε b ξ e κ p i θ := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp1 : (0 : ℝ) ≤ p + 1 := by linarith
  have hz : 0 ≤ (p : ℝ) * ζ := mul_nonneg hp0 ((abs_nonneg _).trans (he 0))
  have hB := stepBump_mem θ
  have hwi := mul_le_mul (mul_le_mul_of_nonneg_left (hκ i).2 hp0) hB.2 hB.1
    (mul_nonneg hp0 ((hκ i).1.trans (hκ i).2))
  have hwj := mul_le_mul (mul_le_mul_of_nonneg_left (hκ j).2 hp1) hB.2 hB.1
    (mul_nonneg hp1 ((hκ j).1.trans (hκ j).2))
  have hwi0 := mul_nonneg (mul_nonneg hp0 (hκ i).1) hB.1
  have hwj0 := mul_nonneg (mul_nonneg hp1 (hκ j).1) hB.1
  have hK0 := (hκ i).1.trans (hκ i).2
  have hi := mul_le_mul_of_nonneg_left (abs_le.1 (he (i - p))).2 hp0
  have hi' := mul_le_mul_of_nonneg_left (abs_le.1 (he (i - p))).1 hp0
  have hj := mul_le_mul_of_nonneg_left (abs_le.1 (he (j - (p + 1 : ℕ)))).2 hp1
  have hj' := mul_le_mul_of_nonneg_left (abs_le.1 (he (j - (p + 1 : ℕ)))).1 hp1
  push_cast at hj hj'
  rcases hij with h | h
  · refine ne_of_lt (stepLevel_lt hq (fun θ' => ?_) (fun _ => ?_) ?_)
    · have := turnLevel_add_le (n := n) (θ := θ') hq hε hεq h
      push_cast
      linarith
    · have := slotLevel_add_le hq hε hεq h
      push_cast
      linarith
    · have := slotLevel_add_le hq hε hεq
        (show j - ((p + 1 : ℕ) : ℤ) < i - p by push_cast; omega)
      simp only [stepPlateau]
      push_cast at this ⊢
      linarith
  · refine ne_of_gt (stepLevel_lt hq (fun θ' => ?_) (fun _ => ?_) ?_)
    · have := turnLevel_add_le (n := n) (θ := θ') hq hε hεq (show i < j by omega)
      push_cast
      linarith
    · have := slotLevel_add_le hq hε hεq (show i < j by omega)
      push_cast
      linarith
    · have := slotLevel_add_le hq hε hεq
        (show i - p < j - ((p + 1 : ℕ) : ℤ) by push_cast; omega)
      simp only [stepPlateau]
      push_cast at this ⊢
      linarith

end Strands

/-- One value of a smooth step for each value inside. -/
private theorem existsUnique_smoothStep {lo hi v : ℝ} (hlt : lo < hi) (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃! θ, θ ∈ Ioo lo hi ∧ smoothStep lo hi θ = v := by
  have hI := intermediate_value_Ioo hlt.le (contDiff_smoothStep lo hi).continuous.continuousOn
  rw [smoothStep_of_le hlt le_rfl, smoothStep_of_ge hlt le_rfl] at hI
  obtain ⟨θ, hθ, he⟩ := hI hv
  have hs : StrictMonoOn (smoothStep lo hi) (Icc lo hi) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_smoothStep _ _).continuous.continuousOn
      fun w hw => by
        rw [interior_Icc] at hw
        exact deriv_smoothStep_pos hw.1 hw.2
  exact ⟨θ, ⟨hθ, he⟩, fun u hu => hs.injOn (Ioo_subset_Icc_self hu.1) (Ioo_subset_Icc_self hθ)
    (hu.2.trans he.symm)⟩

/-- **A pair from an affine difference**: two families that meet only on a pair of strands, where
their difference is affine in one step on each of two intervals and changes sign, form a step
pair. -/
theorem isStepPair_of_affine {d : ℤ} {L' L : ℤ → ℝ → ℝ} {l₁ h₁ l₂ h₂ : ℝ} (h₁lt : l₁ < h₁)
    (h₂lt : l₂ < h₂) (hL' : ∀ j, Differentiable ℝ (L' j)) (hL : ∀ i, Differentiable ℝ (L i))
    (hmeet : ∀ i j θ, L' j θ = L i θ →
      j = i + d ∧ (q : ℤ) ∣ i - r ∧ θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂)
    (hform : ∀ i, (q : ℤ) ∣ i - r → ∃ A B : ℝ, A * B < 0 ∧
      (∀ θ ∈ Icc l₁ h₁, L' (i + d) θ - L i θ =
        (1 - smoothStep l₁ h₁ θ) * A + smoothStep l₁ h₁ θ * B) ∧
      ∀ θ ∈ Icc l₂ h₂, L' (i + d) θ - L i θ =
        (1 - smoothStep l₂ h₂ θ) * B + smoothStep l₂ h₂ θ * A) :
    IsStepPair q d r L' L l₁ h₁ l₂ h₂ := by
  have hval : ∀ {A B : ℝ}, A * B < 0 → A - B ≠ 0 ∧ A / (A - B) ∈ Ioo (0 : ℝ) 1 := by
    intro A B h
    rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by linarith, div_pos ha (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · exact ⟨by linarith, div_pos_of_neg_of_neg ha (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  have huniq : ∀ {lo hi : ℝ}, lo < hi → ∀ {i : ℤ} {A B : ℝ}, A * B < 0 →
      (∀ θ ∈ Icc lo hi, L' (i + d) θ - L i θ =
        (1 - smoothStep lo hi θ) * A + smoothStep lo hi θ * B) →
      ∃! θ, θ ∈ Ioo lo hi ∧ L' (i + d) θ = L i θ := by
    intro lo hi hlt i A B hAB hf
    obtain ⟨hne, hv⟩ := hval hAB
    obtain ⟨θ, ⟨hθ, hs⟩, hu⟩ := existsUnique_smoothStep hlt hv
    refine ⟨θ, ⟨hθ, sub_eq_zero.1 ?_⟩, fun u ⟨hu1, hu2⟩ => hu u ⟨hu1, ?_⟩⟩
    · rw [hf θ (Ioo_subset_Icc_self hθ), hs]
      field_simp
      ring
    · have h0 := hf u (Ioo_subset_Icc_self hu1)
      rw [hu2, sub_self] at h0
      rw [eq_div_iff hne]
      linarith
  refine ⟨hmeet, fun i hi => ?_, fun i hi => ?_, fun i j θ h => ?_, fun i hi => ?_⟩
  · obtain ⟨A, B, hAB, hf, -⟩ := hform i hi
    exact huniq h₁lt hAB hf
  · obtain ⟨A, B, hAB, -, hf⟩ := hform i hi
    exact huniq h₂lt (mul_comm A B ▸ hAB) hf
  · obtain ⟨rfl, hi, hθ⟩ := hmeet i j θ h
    obtain ⟨A, B, hAB, hf₁, hf₂⟩ := hform i hi
    intro hd
    have key : ∀ {lo hi : ℝ} {A B : ℝ}, A * B < 0 → θ ∈ Ioo lo hi →
        (∀ u ∈ Icc lo hi, L' (i + d) u - L i u =
          (1 - smoothStep lo hi u) * A + smoothStep lo hi u * B) → False := by
      intro lo hi A B hAB hm hf
      have hev : (fun u => L' (i + d) u - L i u) =ᶠ[nhds θ]
          fun u => A + smoothStep lo hi u * (B - A) := by
        filter_upwards [Ioo_mem_nhds hm.1 hm.2] with u hu
        rw [hf u (Ioo_subset_Icc_self hu)]
        ring
      have h1 : HasDerivAt (fun u => A + smoothStep lo hi u * (B - A))
          (deriv (smoothStep lo hi) θ * (B - A)) θ :=
        ((((contDiff_smoothStep lo hi).differentiable (by simp) θ).hasDerivAt).mul_const
          _).const_add A
      have h2 : HasDerivAt (fun u => L' (i + d) u - L i u)
          (deriv (L' (i + d)) θ - deriv (L i) θ) θ :=
        ((hL' _) θ).hasDerivAt.sub ((hL _) θ).hasDerivAt
      have := (h1.congr_of_eventuallyEq hev).unique h2
      rw [hd, sub_self, mul_eq_zero] at this
      exact (hval hAB).1 (by linarith [this.resolve_left (deriv_smoothStep_pos hm.1 hm.2).ne'])
    rcases hθ with hm | hm
    exacts [key hAB hm hf₁, key (mul_comm A B ▸ hAB) hm hf₂]
  · obtain ⟨A, B, hAB, hf, -⟩ := hform i hi
    rw [hf l₁ ⟨le_rfl, h₁lt.le⟩, hf h₁ ⟨h₁lt.le, le_rfl⟩, smoothStep_of_le h₁lt le_rfl,
      smoothStep_of_ge h₁lt le_rfl]
    simpa using hAB

section Seam

variable (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hξ : 0 < ξ) (hξζ : ξ < ζ)

include hq hε hεq hξ hξζ

/-- **Consecutive steps on the seam** meet at the ends of the plateau of the residue `r`. -/
theorem isStepPair_seam (hp : (2 * p + 1) * ζ + ξ < ε) :
    IsStepPair q 1 (r + p)
      (stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) (p + 1))
      (stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) p)
      (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) := by
  have hp0 : (0 : ℝ) ≤ p * ζ := mul_nonneg (Nat.cast_nonneg p) (by linarith)
  have he : ∀ i, |(residueShift q r (-ζ) ζ) i| ≤ ζ := fun i =>
    abs_le.2 (residueShift_mem ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ i)
  have hidx : ∀ i : ℤ, i + 1 - ((p + 1 : ℕ) : ℤ) = i - p := fun i => by push_cast; ring
  have hslot : ∀ (i : ℤ) (θ : ℝ), b - p * ξ + turnLevel q n ε i θ <
      b - (p + 1 : ℕ) * ξ + turnLevel q n ε (i + 1) θ := fun i θ => by
    have := turnLevel_add_le (n := n) (θ := θ) hq hε hεq (lt_add_one i)
    push_cast
    linarith
  refine isStepPair_of_affine (by norm_num) (by norm_num)
    (fun _ => contDiff_stepLevel.differentiable (by simp))
    (fun _ => contDiff_stepLevel.differentiable (by simp)) (fun i j θ h => ?_) fun i hi => ?_
  · have hcase : j = i ∨ j = i + 1 := by
      by_contra! hc
      exact stepLevel_succ_ne hq hε hεq he (K := 0) (fun _ => ⟨le_rfl, le_rfl⟩) hξ.le hp
        (by linarith) (by omega) h
    rcases hcase with rfl | rfl
    · refine absurd h (ne_of_lt (stepLevel_lt hq (fun θ' => ?_) (fun _ => ?_) ?_))
      · push_cast
        linarith
      · push_cast
        linarith
      · have hs := slotLevel_add_le hq hε hεq
          (show j - ((p + 1 : ℕ) : ℤ) < j - p by push_cast; omega)
        have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (he (j - (p + 1 : ℕ)))).2
          (show (0 : ℝ) ≤ p + 1 by linarith [Nat.cast_nonneg (α := ℝ) p])
        have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (he (j - p))).1 (Nat.cast_nonneg (α := ℝ) p)
        simp only [stepPlateau]
        push_cast at hs h1 ⊢
        linarith
    · have hσ : (q : ℤ) ∣ i - p - r := by
        by_contra hσ
        refine absurd h (ne_of_gt (stepLevel_lt hq (hslot i) (fun _ => ?_) ?_))
        · have := hslot i 0
          rw [turnLevel_of_le (by norm_num), turnLevel_of_le (by norm_num)] at this
          simpa using this
        · rw [stepPlateau, stepPlateau, hidx, residueShift, if_neg hσ]
          push_cast
          linarith
      refine ⟨rfl, by rwa [sub_sub, add_comm] at hσ, ?_⟩
      have hplat : b - (p + 1 : ℕ) * ξ +
          stepPlateau q ε (residueShift q r (-ζ) ζ) (p + 1) (i + 1) <
          b - p * ξ + stepPlateau q ε (residueShift q r (-ζ) ζ) p i := by
        rw [stepPlateau, stepPlateau, hidx, residueShift, if_pos hσ]
        push_cast
        linarith
      have hl := hslot i 0
      rw [turnLevel_of_le (by norm_num), turnLevel_of_le (by norm_num)] at hl
      by_contra hθ
      simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hθ
      rcases le_or_gt θ (-(1 / 2)) with h1 | h1
      · rw [stepLevel_of_le h1, stepLevel_of_le h1] at h
        linarith
      rcases lt_or_ge θ (1 / 2) with h2 | h2
      · have hm : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4) :=
          ⟨hθ.1 h1, not_lt.1 fun h' => (hθ.2 h').not_gt h2⟩
        rw [stepLevel_middle hm, stepLevel_middle hm] at h
        linarith
      · rw [stepLevel_of_ge hq h2, stepLevel_of_ge hq h2,
          show i + 1 - (m : ℤ) * q = i + 1 + (-(m : ℤ)) * q by ring,
          show i - (m : ℤ) * q = i + (-(m : ℤ)) * q by ring, turnLevel_add_mul hq,
          turnLevel_add_mul hq] at h
        linarith [hslot i θ]
  · refine ⟨slotLevel q ε (i + 1) - slotLevel q ε i - ξ,
      stepPlateau q ε (residueShift q r (-ζ) ζ) (p + 1) (i + 1) -
        stepPlateau q ε (residueShift q r (-ζ) ζ) p i - ξ, mul_neg_of_pos_of_neg
        (by linarith [slotLevel_add_le hq hε hεq (lt_add_one i)]) ?_, fun θ hθ => ?_,
        fun θ hθ => ?_⟩
    · rw [stepPlateau, stepPlateau, hidx, residueShift, if_pos (by rwa [sub_sub, add_comm])]
      push_cast
      linarith
    · rw [stepLevel_of_le_middle (by linarith [hθ.1]) (by linarith [hθ.2]),
        stepLevel_of_le_middle (by linarith [hθ.1]) (by linarith [hθ.2])]
      push_cast
      ring
    · rw [stepLevel_of_ge_middle hq (by linarith [hθ.1]) (by linarith [hθ.2]),
        stepLevel_of_ge_middle hq (by linarith [hθ.1]) (by linarith [hθ.2]),
        show i + 1 - (m : ℤ) * q = i + 1 + (-(m : ℤ)) * q by ring,
        show i - (m : ℤ) * q = i + (-(m : ℤ)) * q by ring, slotLevel_add_mul hq,
        slotLevel_add_mul hq]
      push_cast
      ring

/-- **The last step on the seam** and a lowered twisted curve with `a` left turns. -/
theorem isStepPair_seam_last {a : ℕ} (hp : p = a * q) {τ : ℝ} (hτ : 0 < τ)
    (hτp : τ < p * ζ) (hpε : 2 * p * ζ < ε) :
    IsStepPair q 0 (r + p) (twistLevel q n m a ε (b - p * ξ - τ))
      (stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) p)
      (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have he : ∀ i, |(residueShift q r (-ζ) ζ) i| ≤ ζ := fun i =>
    abs_le.2 (residueShift_mem ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ i)
  have hslot : ∀ i : ℤ, slotLevel q ε (i - p) = slotLevel q ε i - a * (2 * π) := fun i => by
    rw [show ((p : ℕ) : ℤ) = (a : ℤ) * q by rw [hp]; push_cast; ring,
      show i - (a : ℤ) * q = i + (-(a : ℤ)) * q by ring, slotLevel_add_mul hq]
    push_cast
    ring
  have hdiff : ∀ (i j : ℤ) (θ : ℝ),
      twistLevel q n m a ε (b - p * ξ - τ) j θ -
          stepLevel q n m ε b ξ (residueShift q r (-ζ) ζ) (fun _ : ℤ => (0 : ℝ)) p i θ =
        turnLevel q n ε j θ - turnLevel q n ε i θ - τ -
          p * (residueShift q r (-ζ) ζ) (i - p) *
            (smoothStep (-(1 / 2)) (-(1 / 4)) θ - smoothStep (1 / 4) (1 / 2) θ) := fun i j θ => by
    rw [twistLevel, twistDescent, stepLevel, stepPlateau, hslot]
    ring
  refine isStepPair_of_affine (by norm_num) (by norm_num)
    (fun _ => contDiff_twistLevel.differentiable (by simp))
    (fun _ => contDiff_stepLevel.differentiable (by simp)) (fun i j θ h => ?_) fun i hi => ?_
  · have e' := hdiff i j θ
    rw [h, sub_self] at e'
    set U := smoothStep (-(1 / 2)) (-(1 / 4)) θ - smoothStep (1 / 4) (1 / 2) θ with hUdef
    have hU : U ∈ Icc (0 : ℝ) 1 := by
      rcases le_or_gt θ (1 / 4) with h' | h'
      · rw [hUdef, smoothStep_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num) h', sub_zero]
        exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      · rw [hUdef, smoothStep_of_ge (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num) (by linarith)]
        exact ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩
    have hb : |(p : ℝ) * (residueShift q r (-ζ) ζ) (i - p) * U| ≤ p * ζ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hU.1]
      exact (mul_le_of_le_one_right (mul_nonneg hp0 (abs_nonneg _)) hU.2).trans
        (mul_le_mul_of_nonneg_left (he _) hp0)
    obtain rfl : j = i := by
      rcases lt_trichotomy j i with hji | hji | hji
      · linarith [turnLevel_add_le (n := n) (θ := θ) hq hε hεq hji, (abs_le.1 hb).1]
      · exact hji
      · linarith [turnLevel_add_le (n := n) (θ := θ) hq hε hεq hji, (abs_le.1 hb).2]
    by_cases hσ : (q : ℤ) ∣ j - p - r
    · refine ⟨by ring, by rwa [sub_sub, add_comm] at hσ, ?_⟩
      rw [residueShift, if_pos hσ] at e'
      by_contra hθ
      simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hθ
      rcases le_or_gt θ (-(1 / 2)) with h1 | h1
      · rw [hUdef, smoothStep_of_le (by norm_num) h1,
          smoothStep_of_le (by norm_num) (by linarith)] at e'
        linarith
      rcases lt_or_ge θ (1 / 2) with h2 | h2
      · rw [hUdef, smoothStep_of_ge (by norm_num) (hθ.1 h1),
          smoothStep_of_le (by norm_num) (not_lt.1 fun h' => (hθ.2 h').not_gt h2)] at e'
        linarith
      · rw [hUdef, smoothStep_of_ge (by norm_num) (by linarith : -(1 / 4) ≤ θ),
          smoothStep_of_ge (by norm_num) h2] at e'
        linarith
    · rw [residueShift, if_neg hσ] at e'
      nlinarith [mul_nonneg (mul_nonneg hp0 (show (0 : ℝ) ≤ ζ by linarith)) hU.1]
  · refine ⟨-τ, p * ζ - τ, mul_neg_of_neg_of_pos (by linarith) (by linarith), fun θ hθ => ?_,
      fun θ hθ => ?_⟩
    · rw [add_zero, hdiff, residueShift, if_pos (by rwa [sub_sub, add_comm]),
        smoothStep_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (by linarith [hθ.2])]
      ring
    · rw [add_zero, hdiff, residueShift, if_pos (by rwa [sub_sub, add_comm]),
        smoothStep_of_ge (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num) (by linarith [hθ.1])]
      ring

end Seam

section Bridge

variable (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hξ : 0 < ξ) (hξζ : ξ < ζ)
  (hζK : ζ < K)

include hq hε hεq hξ hξζ hζK

/-- **Consecutive steps of a bridge** meet on the two sides of the wiggle of the residue `r`. -/
theorem isStepPair_bridge (hp : (2 * p + 1) * ζ + ξ < ε) (hpK : (p + 1) * K + ξ < ε) :
    IsStepPair q 0 r (stepLevel q n m ε b ξ (fun _ : ℤ => ζ) (residueShift q r K 0) (p + 1))
      (stepLevel q n m ε b ξ (fun _ : ℤ => ζ) (residueShift q r K 0) p)
      (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16)) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpK0 : (0 : ℝ) ≤ p * K := mul_nonneg hp0 (by linarith)
  have hpζ0 : (0 : ℝ) ≤ p * ζ := mul_nonneg hp0 (by linarith)
  refine isStepPair_of_affine (by norm_num) (by norm_num)
    (fun _ => contDiff_stepLevel.differentiable (by simp))
    (fun _ => contDiff_stepLevel.differentiable (by simp)) (fun i j θ h => ?_) fun i hi => ?_
  · have hcase : j = i ∨ j = i + 1 := by
      by_contra! hc
      exact stepLevel_succ_ne hq hε hεq (e := fun _ : ℤ => ζ) (ζ := ζ)
        (fun _ => (abs_of_pos (by linarith : (0 : ℝ) < ζ)).le)
        (fun k => residueShift_mem ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ k)
        hξ.le hp hpK (by omega) h
    rcases hcase with rfl | rfl
    · have hσ : (q : ℤ) ∣ j - r ∧ θ < -(9 / 16) := by
        by_contra hc
        refine absurd h (ne_of_lt (stepLevel_lt hq (fun θ' => ?_) (fun hθ => ?_) ?_))
        · push_cast
          linarith
        · rw [residueShift, if_neg (fun hσ => hc ⟨hσ, hθ⟩)]
          push_cast
          linarith
        · have hs := slotLevel_add_le hq hε hεq
            (show j - ((p + 1 : ℕ) : ℤ) < j - p by push_cast; omega)
          simp only [stepPlateau]
          push_cast at hs ⊢
          linarith
      refine ⟨by ring, hσ.1, ?_⟩
      rw [stepLevel_of_le (by linarith [hσ.2]), stepLevel_of_le (by linarith [hσ.2]), residueShift,
        if_pos hσ.1] at h
      push_cast at h
      rcases le_or_gt θ (-(11 / 16)) with h1 | h1
      · rw [stepBump_of_le h1] at h
        linarith
      rcases lt_trichotomy θ (-(5 / 8)) with h2 | h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · rw [stepBump, smoothStep_of_ge (by norm_num) h2.ge, smoothStep_of_le (by norm_num) h2.le]
          at h
        linarith
      · exact Or.inr ⟨h2, hσ.2⟩
    · refine absurd h (ne_of_gt (stepLevel_lt hq (fun θ' => ?_) (fun _ => ?_) ?_))
      · have := turnLevel_add_le (n := n) (θ := θ') hq hε hεq (lt_add_one i)
        push_cast
        linarith
      · have := slotLevel_add_le hq hε hεq (lt_add_one i)
        have hB := stepBump_mem θ
        have hb := residueShift_mem (q := q) (r := r) (lo := 0) (hi := K) ⟨by linarith, le_rfl⟩
          ⟨le_rfl, by linarith⟩
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hb i).2 hp0) hB.2 hB.1 hpK0
        have h2 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ p + 1 by linarith) (hb (i + 1)).1) hB.1
        push_cast
        linarith
      · simp only [stepPlateau, show i + 1 - ((p + 1 : ℕ) : ℤ) = i - p by push_cast; ring]
        push_cast
        linarith
  · refine ⟨-ξ, K - ξ, mul_neg_of_neg_of_pos (by linarith) (by linarith), fun θ hθ => ?_,
      fun θ hθ => ?_⟩
    · rw [add_zero, stepLevel_of_le (by linarith [hθ.2]), stepLevel_of_le (by linarith [hθ.2]),
        residueShift, if_pos hi, stepBump,
        smoothStep_of_le (show (-(5 / 8) : ℝ) < -(9 / 16) by norm_num) hθ.2]
      push_cast
      ring
    · rw [add_zero, stepLevel_of_le (by linarith [hθ.2]), stepLevel_of_le (by linarith [hθ.2]),
        residueShift, if_pos hi, stepBump,
        smoothStep_of_ge (show (-(11 / 16) : ℝ) < -(5 / 8) by norm_num) hθ.1]
      push_cast
      ring

/-- **The last step of a bridge** and a raised twisted curve with `a` left turns. -/
theorem isStepPair_bridge_last {a : ℕ} (hp : p = a * q) {τ : ℝ} (hτ : p * ζ < τ)
    (hτp : τ < p * K) (hpε : p * K + p * ζ < ε) :
    IsStepPair q 0 r (twistLevel q n m a ε (b - p * ξ + τ))
      (stepLevel q n m ε b ξ (fun _ : ℤ => ζ) (residueShift q r K 0) p)
      (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16)) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpζ0 : (0 : ℝ) ≤ p * ζ := mul_nonneg hp0 (by linarith)
  have hslot : ∀ i : ℤ, slotLevel q ε (i - p) = slotLevel q ε i - a * (2 * π) := fun i => by
    rw [show ((p : ℕ) : ℤ) = (a : ℤ) * q by rw [hp]; push_cast; ring,
      show i - (a : ℤ) * q = i + (-(a : ℤ)) * q by ring, slotLevel_add_mul hq]
    push_cast
    ring
  have hdiff : ∀ (i j : ℤ) (θ : ℝ),
      twistLevel q n m a ε (b - p * ξ + τ) j θ -
          stepLevel q n m ε b ξ (fun _ : ℤ => ζ) (residueShift q r K 0) p i θ =
        turnLevel q n ε j θ - turnLevel q n ε i θ + τ -
          p * (residueShift q r K 0) i * stepBump θ - p * ζ *
          (smoothStep (-(1 / 2)) (-(1 / 4)) θ - smoothStep (1 / 4) (1 / 2) θ) := fun i j θ => by
    rw [twistLevel, twistDescent, stepLevel, stepPlateau, hslot]
    ring
  refine isStepPair_of_affine (by norm_num) (by norm_num)
    (fun _ => contDiff_twistLevel.differentiable (by simp))
    (fun _ => contDiff_stepLevel.differentiable (by simp)) (fun i j θ h => ?_) fun i hi => ?_
  · have e' := hdiff i j θ
    rw [h, sub_self] at e'
    set U := smoothStep (-(1 / 2)) (-(1 / 4)) θ - smoothStep (1 / 4) (1 / 2) θ with hUdef
    have hU : U ∈ Icc (0 : ℝ) 1 := by
      rcases le_or_gt θ (1 / 4) with h' | h'
      · rw [hUdef, smoothStep_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num) h', sub_zero]
        exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      · rw [hUdef, smoothStep_of_ge (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num) (by linarith)]
        exact ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩
    have hB := stepBump_mem θ
    have hb := residueShift_mem (q := q) (r := r) (lo := 0) (hi := K) ⟨by linarith, le_rfl⟩
      ⟨le_rfl, by linarith⟩ i
    have hw := mul_nonneg (mul_nonneg hp0 hb.1) hB.1
    have hw' := mul_le_mul (mul_le_mul_of_nonneg_left hb.2 hp0) hB.2 hB.1
      (mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ K))
    have hu := mul_le_of_le_one_right hpζ0 hU.2
    have hu' := mul_nonneg hpζ0 hU.1
    obtain rfl : j = i := by
      rcases lt_trichotomy j i with hji | hji | hji
      · linarith [turnLevel_add_le (n := n) (θ := θ) hq hε hεq hji]
      · exact hji
      · linarith [turnLevel_add_le (n := n) (θ := θ) hq hε hεq hji]
    have hθ : θ < -(9 / 16) := by
      by_contra hc
      rw [stepBump_of_ge (not_lt.1 hc)] at e'
      linarith
    rw [hUdef, smoothStep_of_le (by norm_num) (by linarith : θ ≤ -(1 / 2)),
      smoothStep_of_le (by norm_num) (by linarith : θ ≤ 1 / 4)] at e'
    by_cases hσ : (q : ℤ) ∣ j - r
    · refine ⟨by ring, hσ, ?_⟩
      rw [residueShift, if_pos hσ] at e'
      rcases le_or_gt θ (-(11 / 16)) with h1 | h1
      · rw [stepBump_of_le h1] at e'
        linarith
      rcases lt_trichotomy θ (-(5 / 8)) with h2 | h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · rw [stepBump, smoothStep_of_ge (by norm_num) h2.ge, smoothStep_of_le (by norm_num) h2.le]
          at e'
        linarith
      · exact Or.inr ⟨h2, hθ⟩
    · rw [residueShift, if_neg hσ] at e'
      linarith
  · refine ⟨τ, τ - p * K, mul_neg_of_pos_of_neg (by linarith) (by linarith), fun θ hθ => ?_,
      fun θ hθ => ?_⟩
    · rw [add_zero, hdiff, residueShift, if_pos hi, stepBump,
        smoothStep_of_le (show (-(5 / 8) : ℝ) < -(9 / 16) by norm_num) hθ.2,
        smoothStep_of_le (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num) (by linarith [hθ.2]),
        smoothStep_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (by linarith [hθ.2])]
      ring
    · rw [add_zero, hdiff, residueShift, if_pos hi, stepBump,
        smoothStep_of_ge (show (-(11 / 16) : ℝ) < -(5 / 8) by norm_num) hθ.1,
        smoothStep_of_le (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num) (by linarith [hθ.2]),
        smoothStep_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (by linarith [hθ.2])]
      ring

end Bridge

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
