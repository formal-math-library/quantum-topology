import Canon.Bordism.Higher.IntSimplex

/-!
# Intervals for the product with an interval
-/

open HigherBord

noncomputable section

namespace FurtherNotions

/-- The segment from `0` to `1` cut into `k + 1` equal parts. -/
def unitSteps (k : ℕ) : IntSimplex k 0 where
  a t _ := t / (k + 1)
  b t _ := (t + 1) / (k + 1)
  smooth_a _ := ⟨fun _ => _, contDiff_const, fun _ => rfl⟩
  smooth_b _ := ⟨fun _ => _, contDiff_const, fun _ => rfl⟩
  lt t _ := by gcongr; exact lt_add_one _
  a_mono s t h _ := by gcongr; exact_mod_cast h
  b_mono s t h _ := by gcongr; exact_mod_cast h

/-- Intervals on both sides of `0`. -/
def aroundZeroSteps (k : ℕ) : IntSimplex k 0 where
  a t _ := if t = 0 then -2 else 1
  b t _ := if t = 0 then -1 else 2
  smooth_a _ := ⟨fun _ => _, contDiff_const, fun _ => rfl⟩
  smooth_b _ := ⟨fun _ => _, contDiff_const, fun _ => rfl⟩
  lt t _ := by split_ifs <;> norm_num
  a_mono s t h _ := by
    by_cases ht : t = 0
    · subst ht
      rw [Fin.le_zero_iff.1 h]
    · rw [if_neg ht]
      split_ifs <;> norm_num
  b_mono s t h _ := by
    by_cases ht : t = 0
    · subst ht
      rw [Fin.le_zero_iff.1 h]
    · rw [if_neg ht]
      split_ifs <;> norm_num

variable {n : ℕ} {k : Fin (n + 1) → ℕ}

/-- Intervals on both sides of `0` in the first directions and a subdivision of the segment from
`0` to `1` in the last one. -/
def slabIntervals (k : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : IntSimplex (k i) 0 :=
  if i = Fin.last n then unitSteps (k i) else aroundZeroSteps (k i)

theorem slabIntervals_last : slabIntervals k (Fin.last n) = unitSteps (k (Fin.last n)) :=
  if_pos rfl

theorem slabIntervals_castSucc (i : Fin n) :
    slabIntervals k i.castSucc = aroundZeroSteps (k i.castSucc) :=
  if_neg (Fin.castSucc_lt_last i).ne

/-- In the first directions `0` lies between the outer ends. -/
theorem slabIntervals_lt_zero (i : Fin n) (hk : k i.castSucc ≠ 0) (s : ExtSimplex 0) :
    (slabIntervals k i.castSucc).a 0 s < 0 ∧
      0 < (slabIntervals k i.castSucc).b (Fin.last _) s := by
  rw [slabIntervals_castSucc]
  refine ⟨?_, ?_⟩
  · simp [aroundZeroSteps]
  · have h : Fin.last (k i.castSucc) ≠ 0 := fun h => hk (congrArg Fin.val h)
    simp [aroundZeroSteps, h]

/-- In the first directions `0` lies in none of the intervals. -/
theorem slabIntervals_not_le (i : Fin n) (t : Fin (k i.castSucc + 1)) (s : ExtSimplex 0)
    (h : (slabIntervals k i.castSucc).a t s ≤ 0) :
    ¬0 ≤ (slabIntervals k i.castSucc).b t s := by
  rw [slabIntervals_castSucc] at h ⊢
  have ht : t = 0 := by
    by_contra ht
    simp only [aroundZeroSteps, if_neg ht] at h
    linarith
  simp [aroundZeroSteps, ht]

/-- In the last direction the intervals reach from `0` to `1`. -/
theorem slabIntervals_last_ends (s : ExtSimplex 0) :
    (slabIntervals k (Fin.last n)).a 0 s = 0 ∧
      (slabIntervals k (Fin.last n)).b (Fin.last _) s = 1 := by
  rw [slabIntervals_last]
  refine ⟨by simp [unitSteps], ?_⟩
  have h : ((k (Fin.last n) : ℝ) + 1) ≠ 0 := by positivity
  simp [unitSteps, h]

end FurtherNotions
