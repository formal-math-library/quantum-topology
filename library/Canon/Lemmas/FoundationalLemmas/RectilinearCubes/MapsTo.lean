import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Affine maps of the interval `(-1, 1)` into itself
-/

namespace FoundationalLemmas.RectilinearCubes

/-- An increasing affine map `t ↦ a t + b` sends `(-1, 1)` into itself exactly when it sends both
end points into the closed interval. -/
theorem mapsTo_Ioo_iff {a b : ℝ} (ha : 0 < a) :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, a * t + b ∈ Set.Ioo (-1 : ℝ) 1) ↔
      -1 ≤ b - a ∧ b + a ≤ 1 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h t ht => ⟨by nlinarith [ht.1, h.1], by nlinarith [ht.2, h.2]⟩⟩
  · by_contra hlt
    push Not at hlt
    -- a point close to `-1` is sent below `-1`
    obtain ⟨t, ht1, ht2⟩ : ∃ t, -1 < t ∧ t < min (-1 + (-1 - (b - a)) / a) 1 :=
      exists_between (lt_min (by have := div_pos (sub_pos.2 hlt) ha; linarith) (by norm_num))
    have h1 := (h t ⟨ht1, ht2.trans_le (min_le_right _ _)⟩).1
    have h2 : (t + 1) * a < -1 - (b - a) :=
      (lt_div_iff₀ ha).1 (by linarith [ht2.trans_le (min_le_left _ _)])
    nlinarith
  · by_contra hlt
    push Not at hlt
    -- a point close to `1` is sent above `1`
    obtain ⟨t, ht1, ht2⟩ : ∃ t, max (1 - (b + a - 1) / a) (-1) < t ∧ t < 1 :=
      exists_between (max_lt (by have := div_pos (sub_pos.2 hlt) ha; linarith) (by norm_num))
    have h1 := (h t ⟨(le_max_right _ _).trans_lt ht1, ht2⟩).2
    have h2 : (1 - t) * a < b + a - 1 :=
      (lt_div_iff₀ ha).1 (by linarith [(le_max_left (1 - (b + a - 1) / a) (-1)).trans_lt ht1])
    nlinarith

end FoundationalLemmas.RectilinearCubes
