/-
The readings of the loop along the braid of a sporadic model on the two sides of the splitting.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Models
import Canon.Lemmas.FloerLinks.Greene.Sporadic.SideOne
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Words

/-!
# The loop along the braid

In the chart the braid is the path `T ↦ (braidAngle T, T)`, `0 ≤ T ≤ turns`; its two ends are the
two passes of the tunnel over one point of the surface.  On the second side it reads the passes of
its crossings; on the first side the jump between the passes reads a power of `y` times `x⁻¹ y`.

## Main results

* `FloerLinks.Greene.Sporadic.Model.braidTrack`: the braid in the chart.
* `Model.chartReading_braidTrack`: its word on the second side.
* `Model.angleWord_braidTrack_zero`, `Model.angleWord_braidTrack_last`: the words of its two ends
  on the first side.
* `chartReading_braidLoop_modelIX`, `chartReading_braidLoop_modelX`: the words on the second side
  from the crossing after two turns.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

namespace Model

variable (M : Model)

/-- The meridian angle at the start of the braid. -/
theorem braidAngle_start : braidAngle M.turns M.lift M.period 0 = -seamAngle := by
  simpa [crossingAngle_zero] using
    braidAngle_intCast (w := M.turns) (a := M.lift) (n := M.period) 0

/-- The meridian angle at the end of the braid. -/
theorem braidAngle_finish : braidAngle M.turns M.lift M.period M.turns =
    seamAngle + 2 * Real.pi * longitudeTurns M.turns M.lift M.period := by
  simpa [crossingAngle_last M.turns_pos M.period_pos] using
    braidAngle_intCast (w := M.turns) (a := M.lift) (n := M.period) M.turns

/-- The braid runs through points of the chart. -/
theorem isChartPoint_braid {T : ℝ} (h : T ∈ Icc (0 : ℝ) M.turns) :
    IsChartPoint (braidAngle M.turns M.lift M.period T, T) := by
  have hend : ∀ (i : ℕ), Real.cos (braidAngle M.turns M.lift M.period i) = seamCos →
      IsChartPoint (braidAngle M.turns M.lift M.period i, (i : ℝ)) := fun i hc =>
    have hr := (meridRadius_eq_lowEnd_iff _).2 hc
    Or.inr ⟨by rw [holeFn_seam hr, mul_comm Real.pi, Real.sin_nat_mul_pi]; ring, Or.inl hr⟩
  rcases h.1.eq_or_lt with rfl | h0
  · simpa using hend 0 (by rw [Nat.cast_zero, M.braidAngle_start, Real.cos_neg, cos_seamAngle])
  rcases h.2.eq_or_lt with rfl | h1
  · exact hend M.turns (by rw [M.braidAngle_finish, mul_comm (2 * Real.pi),
      Real.cos_add_int_mul_two_pi, cos_seamAngle])
  · exact Or.inl (holeFn_braidAngle_pos M.turns_pos M.period_pos h0 h1)

/-- The braid in the chart, constant before it and after it. -/
def braidTrack : C(ℝ, ↥chartDomain) :=
  ⟨fun T =>
    let S := projIcc (0 : ℝ) M.turns (Nat.cast_nonneg _) T
    ⟨(braidAngle M.turns M.lift M.period S, S), M.isChartPoint_braid S.2⟩,
    ((contDiff_braidAngle.continuous.prodMk continuous_id).comp
      (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _⟩

/-- Over its turns the track has the angle of the braid. -/
theorem braidTrack_val {T : ℝ} (h : T ∈ Icc (0 : ℝ) M.turns) :
    (M.braidTrack T : ℝ × ℝ) = (braidAngle M.turns M.lift M.period T, T) := by
  simp [braidTrack, projIcc_of_mem _ h]

/-- The track follows the braid. -/
theorem chartMap_braidTrack {T : ℝ} (h : T ∈ Icc (0 : ℝ) M.turns) :
    chartMap (M.braidTrack T).1 = M.braid 0 (2 * Real.pi * T / M.turns) := by
  rw [M.braidTrack_val h, braid, braidKnot_eq M.turns_pos M.period_pos h.1 h.2]
  rfl

/-! ### The second side -/

/-- The pass of a crossing of the braid is its letter. -/
theorem passWord_braidAngle {k : ℕ} (h0 : 0 < k) (hk : k ≤ M.turns) :
    passWord (outerRadius (braidAngle M.turns M.lift M.period k) k) =
      letter M.turns M.lift M.period k := by
  rcases hk.lt_or_eq with hk | rfl
  · obtain ⟨h1, h2⟩ := crossingAngle_spec (a := M.lift) M.period_pos h0 hk
    rw [show ((k : ℕ) : ℝ) = ((k : ℤ) : ℝ) from (Int.cast_natCast k).symm, braidAngle_intCast,
      letter]
    split_ifs with h
    · exact (passWord_outerRadius_rim (Or.inl (h1 h)) _).1
    · exact (passWord_outerRadius_centre (Or.inl (h2 h)) _).1
  · rw [letter, if_neg (lt_irrefl _)]
    refine (passWord_outerRadius_centre (Or.inr ((meridRadius_eq_lowEnd_iff _).2 ?_).le) _).1
    rw [M.braidAngle_finish, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi, cos_seamAngle]

/-- **On the second side** the braid reads its letters. -/
theorem chartReading_braidTrack {m : ℕ} (hm : m ≤ M.turns) :
    chartReading (pathOn M.braidTrack 0 m) = letters M.turns M.lift M.period m := by
  have hm' : (m : ℝ) ≤ M.turns := by exact_mod_cast hm
  rw [chartReading, map_pathOn,
    reading_turns ((outerMap.comp chartTwo).comp M.braidTrack)
      (fun T => outerRadius (braidAngle M.turns M.lift M.period T) T) m fun T hT => ?_, letters]
  · refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
    exact M.passWord_braidAngle k.succ_pos (lt_of_lt_of_le (List.mem_range.1 hk) hm)
  · refine ⟨outerRadius_pos _ _, ?_⟩
    show outerValue (chartMap (M.braidTrack T).1) = _
    rw [M.braidTrack_val ⟨hT.1, hT.2.trans hm'⟩]
    exact outerValue_surfacePoint _ _

/-- From the crossing after `m` turns on, the braid reads the remaining letters. -/
theorem chartReading_braidTrack_from {m : ℕ} (hm : m ≤ M.turns) :
    chartReading (pathOn M.braidTrack m M.turns) = (letters M.turns M.lift M.period m)⁻¹ *
      letters M.turns M.lift M.period M.turns := by
  rw [eq_inv_mul_iff_mul_eq, ← M.chartReading_braidTrack hm, ← M.chartReading_braidTrack le_rfl,
    ← chartReading_trans, chartReading_congr (pathOn_trans _ _ _ _)]

/-! ### The first side -/

/-- The word of the start of the braid. -/
theorem angleWord_braidTrack_zero :
    angleWord (M.braidTrack 0) = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 := by
  have hw : (0 : ℝ) ≤ M.turns := Nat.cast_nonneg _
  have e : (M.braidTrack 0 : ℝ × ℝ) = (-seamAngle, 0) := by
    rw [M.braidTrack_val ⟨le_rfl, hw⟩, M.braidAngle_start]
  obtain ⟨s0, s1⟩ := seamAngle_bounds
  have hr : meridRadius (-seamAngle) = lowEnd := by
    rw [meridRadius_eq_lowEnd_iff, Real.cos_neg, cos_seamAngle]
  refine angleWord_lower ?_ ?_ (Or.inl ?_) <;> simp only [e]
  · constructor <;> linarith
  · rw [holeFn_seam hr]; simp
  · exact hr

/-- The word of the end of the braid. -/
theorem angleWord_braidTrack_last :
    angleWord (M.braidTrack M.turns) =
      FreeGroup.of 1 ^ longitudeTurns M.turns M.lift M.period := by
  obtain ⟨s0, s1⟩ := seamAngle_bounds
  have hr : meridRadius seamAngle = lowEnd := by rw [meridRadius_eq_lowEnd_iff, cos_seamAngle]
  let p : ↥chartDomain := ⟨(seamAngle, (M.turns : ℝ)), Or.inr
    ⟨by rw [holeFn_seam hr, mul_comm Real.pi, Real.sin_nat_mul_pi]; ring, Or.inl hr⟩⟩
  rw [angleWord_add_turn p _ (longitudeTurns M.turns M.lift M.period) 0
      (by rw [M.braidTrack_val ⟨Nat.cast_nonneg _, le_rfl⟩, M.braidAngle_finish]; simp [p]),
    angleWord_upper (p := p) (⟨by simp [p]; linarith, by simp [p]; linarith⟩), mul_one]

end Model

/-! ### The two models -/

/-- The braid of type IX turns five times about the meridian. -/
theorem longitudeTurns_modelIX :
    longitudeTurns modelIX.turns modelIX.lift modelIX.period = 5 := by
  decide

/-- The braid of type X turns three times about the meridian. -/
theorem longitudeTurns_modelX :
    longitudeTurns modelX.turns modelX.lift modelX.period = 3 := by
  decide

/-- **Type IX:** the loop on the second side from the crossing after two turns. -/
theorem chartReading_braidLoop_modelIX :
    chartReading (pathOn modelIX.braidTrack (2 : ℕ) modelIX.turns) *
        chartReading (pathOn modelIX.braidTrack 0 (2 : ℕ)) =
      (FreeGroup.of 1 * FreeGroup.of 0) ^ 2 := by
  rw [modelIX.chartReading_braidTrack_from (by decide), modelIX.chartReading_braidTrack (by decide)]
  decide

/-- **Type X:** the loop on the second side from the crossing after two turns. -/
theorem chartReading_braidLoop_modelX :
    chartReading (pathOn modelX.braidTrack (2 : ℕ) modelX.turns) *
        chartReading (pathOn modelX.braidTrack 0 (2 : ℕ)) =
      (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1) ^ 2 := by
  rw [modelX.chartReading_braidTrack_from (by decide), modelX.chartReading_braidTrack (by decide)]
  decide

end FloerLinks.Greene.Sporadic

end
