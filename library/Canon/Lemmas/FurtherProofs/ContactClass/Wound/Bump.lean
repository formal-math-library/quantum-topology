/-
Lemmas only: a longitude that winds along the meridian and back.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Triple

/-!
# Winding forth and back

The shift of the band of the meridian that is studied here makes `n` turns above the core, for
heights between `0` and `1 / 2`, and takes them back between `1 / 2` and `7 / 8`.  So the shifted
longitude falls on the first interval and returns on the second one, and takes every angle between
`s₀ - 2 π n` and `s₀` once on either.

## Main definitions

* `FloerAnalysis.Surgery.bumpTurns`, `bumpShift`: the turns and the shift.
* `FloerAnalysis.Surgery.fallHeight`, `returnHeight`: the two heights with given turns.
* `FloerAnalysis.Surgery.WindingFrame.bumpPoint`: points between the turns of the returning
  longitude.
* `FloerAnalysis.Surgery.WindingFrame.bumpTriple`: the triple of the three families.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isWoundProfile_bumpShift`: it is a profile of every frame.
* `FloerAnalysis.Surgery.bumpTurns_eq_iff`: the heights with given turns.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Real Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- The turns made up to the height `t`: `n` of them at the height `1 / 2`, none left at `7 / 8`. -/
def bumpTurns (n : ℕ) (t : ℝ) : ℝ :=
  n * (smoothStep 0 (1 / 2) t - smoothStep (1 / 2) (7 / 8) t)

/-- The shift with these turns. -/
def bumpShift (n : ℕ) (t : ℝ) : ℝ :=
  -(2 * π * bumpTurns n t)

/-- The turns are smooth. -/
theorem contDiff_bumpTurns (n : ℕ) : ContDiff ℝ ∞ (bumpTurns n) :=
  contDiff_const.mul ((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _))

/-- Up to the height `1 / 2` the turns increase. -/
theorem bumpTurns_of_le (n : ℕ) {t : ℝ} (ht : t ≤ 1 / 2) :
    bumpTurns n t = n * smoothStep 0 (1 / 2) t := by
  rw [bumpTurns, smoothStep_of_le (by norm_num) ht, sub_zero]

/-- From there on they decrease. -/
theorem bumpTurns_of_ge (n : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    bumpTurns n t = n * (1 - smoothStep (1 / 2) (7 / 8) t) := by
  rw [bumpTurns, smoothStep_of_ge (by norm_num) ht]

/-- Below the core there are no turns. -/
theorem bumpTurns_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : bumpTurns n t = 0 := by
  rw [bumpTurns_of_le n (by linarith), smoothStep_of_le (by norm_num) ht, mul_zero]

/-- At the height `7 / 8` they are taken back. -/
theorem bumpTurns_of_seven_eighths_le (n : ℕ) {t : ℝ} (ht : 7 / 8 ≤ t) : bumpTurns n t = 0 := by
  rw [bumpTurns_of_ge n (by linarith), smoothStep_of_ge (by norm_num) ht, sub_self, mul_zero]

/-- At the height `1 / 2` there are `n` turns. -/
theorem bumpTurns_half (n : ℕ) : bumpTurns n (1 / 2) = n := by
  rw [bumpTurns_of_le n le_rfl, smoothStep_of_ge (by norm_num) le_rfl, mul_one]

/-- There are at most `n` turns. -/
theorem bumpTurns_mem (n : ℕ) (t : ℝ) : bumpTurns n t ∈ Icc (0 : ℝ) n := by
  have h0 : ∀ a b, 0 ≤ smoothStep a b t := fun a b => smoothTransition.nonneg _
  have h1 : ∀ a b, smoothStep a b t ≤ 1 := fun a b => smoothTransition.le_one _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total t (1 / 2) with ht | ht
  · rw [bumpTurns_of_le n ht]
    exact ⟨mul_nonneg hn (h0 _ _), mul_le_of_le_one_right hn (h1 _ _)⟩
  · rw [bumpTurns_of_ge n ht]
    exact ⟨mul_nonneg hn (sub_nonneg.2 (h1 _ _)),
      mul_le_of_le_one_right hn (sub_le_self _ (h0 _ _))⟩

/-- The turns are made between the core and the height `1 / 2`. -/
theorem deriv_bumpTurns_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Ioo 0 (1 / 2)) :
    0 < deriv (bumpTurns n) t := by
  have e : bumpTurns n =ᶠ[𝓝 t] fun t => n * smoothStep 0 (1 / 2) t := by
    filter_upwards [Iio_mem_nhds ht.2] with r hr
    exact bumpTurns_of_le n (le_of_lt hr)
  rw [e.deriv_eq, deriv_const_mul _ (((contDiff_smoothStep _ _).differentiable (by simp)) t)]
  exact mul_pos (by exact_mod_cast hn) (deriv_smoothStep_pos ht.1 ht.2)

/-- They are taken back above it. -/
theorem deriv_bumpTurns_neg {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Ioo (1 / 2) (7 / 8)) :
    deriv (bumpTurns n) t < 0 := by
  have e : bumpTurns n =ᶠ[𝓝 t] fun t => n * (1 - smoothStep (1 / 2) (7 / 8) t) := by
    filter_upwards [Ioi_mem_nhds ht.1] with r hr
    exact bumpTurns_of_ge n (le_of_lt hr)
  have hd := ((contDiff_smoothStep (1 / 2) (7 / 8)).differentiable (by simp)) t
  rw [e.deriv_eq, deriv_const_mul _ (hd.const_sub 1), deriv_const_sub]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hn)
    (neg_neg_of_pos (deriv_smoothStep_pos ht.1 ht.2))

/-- The shift is a whole number of periods outside the band of height `7 / 8`. -/
theorem isShift_bumpShift (n : ℕ) : IsShift (7 / 8) (bumpShift n) := by
  refine ⟨by norm_num, (contDiff_const.mul (contDiff_bumpTurns n)).neg, fun t ht => ⟨0, ?_⟩⟩
  have h : bumpTurns n t = 0 := (le_abs'.1 ht).elim
    (fun h => bumpTurns_of_nonpos n (by linarith)) fun h => bumpTurns_of_seven_eighths_le n h
  rw [bumpShift, h]
  simp

/-- The derivative of the shift. -/
theorem deriv_bumpShift (n : ℕ) (t : ℝ) :
    deriv (bumpShift n) t = -(2 * π * deriv (bumpTurns n) t) :=
  (((((contDiff_bumpTurns n).differentiable (by simp)) t).hasDerivAt.const_mul (2 * π)).neg).deriv

/-- The turns increase strictly between the core and the height `1 / 2`. -/
theorem strictMonoOn_bumpTurns {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (bumpTurns n) (Icc 0 (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_bumpTurns n).continuous.continuousOn
    fun t ht => deriv_bumpTurns_pos hn (by rwa [interior_Icc] at ht)

/-- They decrease strictly between the heights `1 / 2` and `7 / 8`. -/
theorem strictAntiOn_bumpTurns {n : ℕ} (hn : 0 < n) :
    StrictAntiOn (bumpTurns n) (Icc (1 / 2) (7 / 8)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (contDiff_bumpTurns n).continuous.continuousOn
    fun t ht => deriv_bumpTurns_neg hn (by rwa [interior_Icc] at ht)

/-- The height at most `1 / 2` at which there are `v` turns. -/
def fallHeight (n : ℕ) : ℝ → ℝ :=
  invFunOn (bumpTurns n) (Icc 0 (1 / 2))

/-- The height at least `1 / 2` at which there are `v` turns. -/
def returnHeight (n : ℕ) : ℝ → ℝ :=
  invFunOn (bumpTurns n) (Icc (1 / 2) (7 / 8))

section Heights

variable {n : ℕ} {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) n)
include hv

/-- The first height with given turns. -/
theorem fallHeight_spec : fallHeight n v ∈ Ioo 0 (1 / 2) ∧ bumpTurns n (fallHeight n v) = v := by
  have h : ∃ t ∈ Icc (0 : ℝ) (1 / 2), bumpTurns n t = v :=
    intermediate_value_Icc (by norm_num) (contDiff_bumpTurns n).continuous.continuousOn
      (by rw [bumpTurns_of_nonpos n le_rfl, bumpTurns_half]; exact Ioo_subset_Icc_self hv)
  obtain ⟨h1, h2⟩ := invFunOn_mem h, invFunOn_eq h
  refine ⟨⟨h1.1.lt_of_ne fun h0 => hv.1.ne ?_, h1.2.lt_of_ne fun h0 => hv.2.ne' ?_⟩, h2⟩
  · rw [← h2, ← h0, bumpTurns_of_nonpos n le_rfl]
  · rw [← h2, h0, bumpTurns_half]

/-- The second height with given turns. -/
theorem returnHeight_spec :
    returnHeight n v ∈ Ioo (1 / 2) (7 / 8) ∧ bumpTurns n (returnHeight n v) = v := by
  have h : ∃ t ∈ Icc (1 / 2 : ℝ) (7 / 8), bumpTurns n t = v :=
    intermediate_value_Icc' (by norm_num) (contDiff_bumpTurns n).continuous.continuousOn
      (by rw [bumpTurns_of_seven_eighths_le n le_rfl, bumpTurns_half]
          exact Ioo_subset_Icc_self hv)
  obtain ⟨h1, h2⟩ := invFunOn_mem h, invFunOn_eq h
  refine ⟨⟨h1.1.lt_of_ne fun h0 => hv.2.ne' ?_, h1.2.lt_of_ne fun h0 => hv.1.ne ?_⟩, h2⟩
  · rw [← h2, ← h0, bumpTurns_half]
  · rw [← h2, h0, bumpTurns_of_seven_eighths_le n le_rfl]

/-- **The two heights with given turns.** -/
theorem bumpTurns_eq_iff {t : ℝ} :
    bumpTurns n t = v ↔ t = fallHeight n v ∨ t = returnHeight n v := by
  obtain ⟨h1, h2⟩ := fallHeight_spec hv
  obtain ⟨h3, h4⟩ := returnHeight_spec hv
  have hn : 0 < n := by exact_mod_cast hv.1.trans hv.2
  constructor
  · intro h
    rcases le_total t (1 / 2) with ht | ht
    · have h0 : 0 < t := by
        by_contra hle
        rw [bumpTurns_of_nonpos n (not_lt.1 hle)] at h
        exact hv.1.ne h
      exact Or.inl ((strictMonoOn_bumpTurns hn).injOn ⟨h0.le, ht⟩ (Ioo_subset_Icc_self h1)
        (h.trans h2.symm))
    · have h0 : t < 7 / 8 := by
        by_contra hle
        rw [bumpTurns_of_seven_eighths_le n (not_lt.1 hle)] at h
        exact hv.1.ne h
      exact Or.inr ((strictAntiOn_bumpTurns hn).injOn ⟨ht, h0.le⟩ (Ioo_subset_Icc_self h3)
        (h.trans h4.symm))
  · rintro (rfl | rfl)
    exacts [h2, h4]

end Heights

/-- Where the turns are not whole the shift is steep. -/
theorem deriv_bumpShift_ne_zero {n : ℕ} {t : ℝ} (h : ∀ k : ℕ, bumpTurns n t ≠ k) :
    deriv (bumpShift n) t ≠ 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => h 0 (by simp [bumpTurns, h0])
  have h0 : 0 < t := by
    by_contra hle
    exact h 0 (by rw [bumpTurns_of_nonpos n (not_lt.1 hle), Nat.cast_zero])
  have h1 : t < 7 / 8 := by
    by_contra hle
    exact h 0 (by rw [bumpTurns_of_seven_eighths_le n (not_lt.1 hle), Nat.cast_zero])
  rw [deriv_bumpShift]
  refine neg_ne_zero.2 (mul_ne_zero Real.two_pi_pos.ne' ?_)
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · exact (deriv_bumpTurns_pos hn ⟨h0, ht⟩).ne'
  · exact absurd (bumpTurns_half n) (h n)
  · exact (deriv_bumpTurns_neg hn ⟨ht, h1⟩).ne

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- **The bump is a profile of every frame.** -/
theorem isWoundProfile_bumpShift (n : ℕ) : F.IsWoundProfile (7 / 8) (bumpShift n) := by
  refine ⟨isShift_bumpShift n, fun i t _ h => deriv_bumpShift_ne_zero fun k hk => ?_, fun i h => ?_⟩
  · refine F.level_ne i h (-(2 * k)) ?_
    rw [bumpShift, hk]
    push_cast
    ring
  · refine F.level_ne i h 0 ?_
    rw [bumpShift, bumpTurns_of_nonpos n le_rfl]
    simp

/-- The point on the radius `s₀` at the height at which the returning longitude has `j` turns and a
half left. -/
def bumpPoint (n j : ℕ) : S :=
  F.band F.μ (F.s₀, returnHeight n (j + 1 / 2))

/-- Its height is between `1 / 2` and `7 / 8`. -/
theorem bumpPoint_height {n j : ℕ} (hj : j < n) :
    returnHeight n (j + 1 / 2) ∈ Ioo (1 / 2) (7 / 8) ∧
      bumpTurns n (returnHeight n (j + 1 / 2)) = j + 1 / 2 :=
  returnHeight_spec ⟨by positivity, by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith⟩

/-- These points are off the three families. -/
theorem bumpPoint_notMem {n j : ℕ} (hj : j < n) :
    F.bumpPoint n j ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core := by
  obtain ⟨ht, hv⟩ := bumpPoint_height hj
  have ht1 : |returnHeight n (j + 1 / 2)| < 1 := by
    rw [abs_of_pos (by linarith [ht.1])]
    linarith [ht.2]
  rintro ((h | h) | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact F.level_ne i (((F.isRadial F.μ).mem_iff i _ ht1).1 hi) 0 (by simp)
  · obtain ⟨k, hk⟩ := (F.band_mem_wound_iff (isShift_bumpShift n) ht1).1 h
    simp only [bumpShift, hv] at hk
    have e : (1 : ℝ) = ((2 * (k - j) : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have e' : (1 : ℤ) = 2 * (k - j) := by exact_mod_cast e
    omega
  · exact F.band_notMem_core ht1
      (by simpa using (by linarith [ht.1] : returnHeight n (j + 1 / 2) ≠ 0)) h

end WindingFrame

/-- The triple of the lower circles, the longitude wound `n` times forth and back, and the cores. -/
abbrev WindingFrame.bumpTriple {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (F : WindingFrame S d) (n : ℕ) {w : S}
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core) :
    MultiDiagram 3 :=
  (F.isWoundProfile_bumpShift n).triple hw

end FloerAnalysis.Surgery

end
