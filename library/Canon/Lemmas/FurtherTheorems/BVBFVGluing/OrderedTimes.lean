/-
The volume of the increasing sequences of times in an interval.
-/
import Canon.Lemmas.Kontsevich.LevelSimplex
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Increasing sequences of times

The increasing sequences of `k` times between `t₁` and `t₂` have the volume `(t₂ - t₁) ^ k / k!`.
A time `t₂` between `t₁` and `t₃` cuts such a sequence into two.

## Main results

* `FurtherTheorems.BVBFVGluing.volume_orderedTimes`
* `FurtherTheorems.BVBFVGluing.sum_volume_orderedTimes`
-/

open MeasureTheory

namespace FurtherTheorems.BVBFVGluing

/-- **The volume of the increasing sequences of times.** -/
theorem volume_orderedTimes (k : ℕ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    volume.real {s : Fin k → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₂} =
      (t₂ - t₁) ^ k / k.factorial := by
  have hset : {s : Fin k → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₂} =
      (fun s => (fun _ => t₂) - s) ⁻¹' Kontsevich.levelSimplex k (t₂ - t₁) := by
    ext s
    exact and_congr ⟨fun hs i j hij => sub_lt_sub_left (hs hij) t₂,
      fun hs i j hij => (sub_lt_sub_iff_left t₂).1 (hs hij)⟩ (forall_congr' fun j =>
        ⟨fun h => ⟨sub_pos.2 h.2, sub_lt_sub_left h.1 t₂⟩,
          fun h => ⟨(sub_lt_sub_iff_left t₂).1 h.2, sub_pos.1 h.1⟩⟩)
  have hneg := (volume : Measure (Fin k → ℝ)).measurePreserving_sub_left fun _ => t₂
  rw [Measure.real, hset, hneg.measure_preimage
    (Kontsevich.measurableSet_levelSimplex k _).nullMeasurableSet,
    Kontsevich.volume_levelSimplex k (sub_nonneg.2 h), ENNReal.toReal_ofReal]
  exact div_nonneg (pow_nonneg (sub_nonneg.2 h) k) (Nat.cast_nonneg _)

/-- The volumes of the increasing sequences of times on two adjacent intervals add up to the volume
on their union. -/
theorem sum_volume_orderedTimes (k : ℕ) {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₃) :
    ∑ m ∈ Finset.antidiagonal k,
      volume.real {s : Fin m.1 → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₂} *
        volume.real {s : Fin m.2 → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₂ t₃} =
      volume.real {s : Fin k → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₃} := by
  rw [volume_orderedTimes k (h₁.trans h₂), ← sub_add_sub_cancel' t₂ t₁ t₃,
    (Commute.all _ _).add_pow', Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [volume_orderedTimes _ h₁, volume_orderedTimes _ h₂, nsmul_eq_mul,
    ← Finset.mem_antidiagonal.1 hm, Nat.cast_add_choose]
  have := Nat.factorial_ne_zero (m.1 + m.2)
  field_simp

end FurtherTheorems.BVBFVGluing
