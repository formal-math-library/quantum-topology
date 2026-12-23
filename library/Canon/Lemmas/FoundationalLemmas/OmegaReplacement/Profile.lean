import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# The climb of a loop to a height

A loop of the telescope that must pass at height `L` first climbs to `L`, then runs, then
descends.  `climb L t` is its height at the time `t`, and `runTime L t` is the time of the run.
At height `0` there is no climb and the run takes all the time.

## Main statements

* `climb_le`, `climb_half`: the climb is bounded by `L` and reaches it.
* `runTime_of_climb_lt`: below the top the run is at one of its ends.
-/

open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.OmegaReplacement

/-- The share `min L 1 / 3` of the time spent on the climb to the height `L`. -/
def climbShare (L : ℝ) : ℝ := min L 1 / 3

/-- The height at the time `t` of a climb to the height `L` and back. -/
def climb (L : ℝ) (t : I) : ℝ :=
  min L (min (3 * max L 1 * t) (3 * max L 1 * (1 - t)))

/-- The time of the run, between the climb to the height `L` and the descent. -/
def runTime (L : ℝ) (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (((t : ℝ) - climbShare L) / (1 - 2 * climbShare L))

/-- The climb takes at most a third of the time. -/
theorem climbShare_le (L : ℝ) : climbShare L ≤ 1 / 3 := by
  have := min_le_right L 1
  unfold climbShare
  linarith

/-- The run takes a positive share of the time. -/
theorem one_sub_climbShare_pos (L : ℝ) : 0 < 1 - 2 * climbShare L := by
  linarith [climbShare_le L]

/-- The climb is bounded by its top. -/
theorem climb_le (L : ℝ) (t : I) : climb L t ≤ L := min_le_left _ _

/-- The climb is not negative. -/
theorem climb_nonneg {L : ℝ} (hL : 0 ≤ L) (t : I) : 0 ≤ climb L t :=
  le_min hL (le_min (mul_nonneg (by positivity) t.2.1)
    (mul_nonneg (by positivity) (sub_nonneg.2 t.2.2)))

/-- The climb starts at height `0`. -/
theorem climb_zero {L : ℝ} (hL : 0 ≤ L) : climb L 0 = 0 := by
  have : 0 ≤ 3 * max L 1 := by positivity
  simp [climb, hL, this]

/-- The climb ends at height `0`. -/
theorem climb_one {L : ℝ} (hL : 0 ≤ L) : climb L 1 = 0 := by
  have : 0 ≤ 3 * max L 1 := by positivity
  simp [climb, hL, this]

/-- There is no climb to height `0`. -/
theorem climb_zero_left (t : I) : climb 0 t = 0 :=
  le_antisymm (climb_le 0 t) (climb_nonneg le_rfl t)

/-- The time in the middle of the interval. -/
def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The climb is at its top in the middle. -/
theorem climb_half {L : ℝ} (hL : 0 ≤ L) : climb L half = L := by
  refine le_antisymm (climb_le L _) (le_min le_rfl ?_)
  have h : L ≤ 3 * max L 1 * (1 / 2) := by linarith [le_max_left L 1, hL]
  refine le_min h ?_
  show L ≤ 3 * max L 1 * (1 - 1 / 2)
  linarith

/-- The run starts at time `0`. -/
theorem runTime_zero {L : ℝ} (hL : 0 ≤ L) : runTime L 0 = 0 := by
  refine Set.projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg ?_
    (one_sub_climbShare_pos L).le)
  have := le_min hL zero_le_one
  show (0 : ℝ) - climbShare L ≤ 0
  unfold climbShare
  linarith

/-- The run ends at time `1`. -/
theorem runTime_one {L : ℝ} (hL : 0 ≤ L) : runTime L 1 = 1 := by
  refine Set.projIcc_of_right_le zero_le_one ((one_le_div (one_sub_climbShare_pos L)).2 ?_)
  have := le_min hL zero_le_one
  show 1 - 2 * climbShare L ≤ (1 : ℝ) - climbShare L
  unfold climbShare
  linarith

/-- Without a climb the run takes all the time. -/
@[simp]
theorem runTime_zero_left (t : I) : runTime 0 t = t := by
  have h : climbShare 0 = 0 := by simp [climbShare]
  unfold runTime
  rw [h, sub_zero, mul_zero, sub_zero, div_one]
  exact Set.projIcc_of_mem zero_le_one t.2

/-- Below the top the run is at one of its ends. -/
theorem runTime_of_climb_lt {L : ℝ} {t : I} (h : climb L t < L) :
    runTime L t = 0 ∨ runTime L t = 1 := by
  have hpos : 0 < 3 * max L 1 := by positivity
  have hL : 3 * max L 1 * climbShare L = L := by
    unfold climbShare
    rcases le_total L 1 with h1 | h1
    · rw [max_eq_right h1, min_eq_left h1]; ring
    · rw [max_eq_left h1, min_eq_right h1]; ring
  simp only [climb, min_lt_iff, lt_self_iff_false, false_or] at h
  rcases h with h | h
  · refine Or.inl (Set.projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg ?_ (one_sub_climbShare_pos L).le))
    have h' : 3 * max L 1 * (t : ℝ) < 3 * max L 1 * climbShare L := by rwa [hL]
    linarith [(mul_lt_mul_iff_right₀ hpos).1 h']
  · refine Or.inr (Set.projIcc_of_right_le zero_le_one
      ((one_le_div (one_sub_climbShare_pos L)).2 ?_))
    have h' : 3 * max L 1 * (1 - (t : ℝ)) < 3 * max L 1 * climbShare L := by rwa [hL]
    linarith [(mul_lt_mul_iff_right₀ hpos).1 h']

/-- The climb is continuous in the top and the time. -/
theorem continuous_climb : Continuous fun p : ℝ × I => climb p.1 p.2 := by
  unfold climb
  fun_prop

/-- The time of the run is continuous in the top and the time. -/
theorem continuous_runTime : Continuous fun p : ℝ × I => runTime p.1 p.2 := by
  have h : Continuous fun p : ℝ × I => climbShare p.1 := by unfold climbShare; fun_prop
  exact continuous_projIcc.comp (((continuous_subtype_val.comp continuous_snd).sub h).div₀
    (continuous_const.sub (continuous_const.mul h)) fun p => (one_sub_climbShare_pos p.1).ne')

end FoundationalLemmas.OmegaReplacement

end
