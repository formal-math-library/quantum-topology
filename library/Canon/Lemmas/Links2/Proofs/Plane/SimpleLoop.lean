/-
Closed curves without double points: the notion of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Topology.BandWinding
import Canon.Published2.ClosedCurve.Simple

/-!
# Simple closed curves

`Canon.IsSimpleLoop` is a closed curve of period one without double points, and the official
`Published2.ClosedCurve.IsSimple` one of any period.  They agree for period one, and a curve of
another period becomes one of period one by a change of the unit of time.

## Main results

* `Published2.Links.Plane.isSimpleLoop_iff`: the two notions agree for period one.
* `Published2.Links.Plane.isSimple_iff`: the official notion for any period in terms of the other.
-/

namespace Published2.Links.Plane

variable {X : Type*} [TopologicalSpace X] {γ : ℝ → X}

/-- A map of the line is a simple loop in the sense of the proofs if and only if it is a simple
closed curve of period one in the official sense, in every space. -/
theorem isSimpleLoop_iff : Canon.IsSimpleLoop γ ↔ ClosedCurve.IsSimple γ 1 where
  mp h :=
    { period_pos := one_pos
      continuous := h.continuous
      eq_iff := fun s t => by
        refine ⟨fun e => ?_, ?_⟩
        · obtain ⟨k, rfl⟩ := h.eq_imp s t e
          exact ⟨-k, by push_cast; ring⟩
        · rintro ⟨n, rfl⟩
          simpa using h.periodic.int_mul n t }
  mpr h :=
    { continuous := h.continuous
      periodic := fun t => (h.eq_iff _ _).2 ⟨1, by simp⟩
      eq_imp := fun s t e => by
        obtain ⟨n, rfl⟩ := (h.eq_iff s t).1 e
        exact ⟨-n, by push_cast; ring⟩ }

/-- A map of the line is a simple closed curve of period `T` in the official sense if and only if
`T` is positive and the map becomes a simple loop in the sense of the proofs when time is measured
in units of `T`. -/
theorem isSimple_iff {T : ℝ} :
    ClosedCurve.IsSimple γ T ↔ 0 < T ∧ Canon.IsSimpleLoop fun t => γ (T * t) := by
  rw [isSimpleLoop_iff]
  refine ⟨fun h => ⟨h.period_pos, one_pos, h.continuous.comp (continuous_const_mul T), ?_⟩,
    fun ⟨hT, h⟩ => ⟨hT, ?_, ?_⟩⟩
  · intro s t
    rw [h.eq_iff]
    refine exists_congr fun n => ?_
    rw [show T * t + n * T = T * (t + n * 1) by ring, mul_right_inj' h.period_pos.ne']
  · have h1 := h.continuous.comp (continuous_const_mul T⁻¹)
    rwa [show (fun t => γ (T * t)) ∘ (fun t => T⁻¹ * t) = γ from
      funext fun t => congrArg γ (mul_inv_cancel_left₀ hT.ne' t)] at h1
  · intro s t
    have := h.eq_iff (T⁻¹ * s) (T⁻¹ * t)
    rw [mul_inv_cancel_left₀ hT.ne', mul_inv_cancel_left₀ hT.ne'] at this
    rw [this]
    refine exists_congr fun n => ?_
    rw [show T⁻¹ * t + n * 1 = T⁻¹ * (t + n * T) by field_simp,
      mul_right_inj' (inv_ne_zero hT.ne')]

end Published2.Links.Plane
