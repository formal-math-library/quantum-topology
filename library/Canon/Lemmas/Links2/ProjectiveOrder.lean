/-
The cyclic order of three points of the real projective line through determinants.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.CircleOrder

/-!
# The cyclic order of three points of the projective line

## Main result

* `Published2.isInPositiveOrder_mk_iff`: three lines are in positive order exactly when the product
  of the determinants of representatives is positive.
-/

open scoped LinearAlgebra.Projectivization
open Projectivization FockGoncharov GarsideBaxter.Anosov

namespace Published2

/-- Three lines of the plane are in positive order exactly when the product of the determinants of
representatives, taken cyclically, is positive. -/
theorem isInPositiveOrder_mk_iff {u v w : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    IsInPositiveOrder ![mk ℝ u hu, mk ℝ v hv, mk ℝ w hw] ↔
      0 < crossValue u v * crossValue v w * crossValue w u := by
  rw [isInPositiveOrder_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨h0, e0⟩ := hr 0
    obtain ⟨h1, e1⟩ := hr 1
    obtain ⟨h2, e2⟩ := hr 2
    obtain ⟨a, rfl⟩ := (mk_eq_mk_iff' ℝ _ _ hu h0).1 e0
    obtain ⟨b, rfl⟩ := (mk_eq_mk_iff' ℝ _ _ hv h1).1 e1
    obtain ⟨c, rfl⟩ := (mk_eq_mk_iff' ℝ _ _ hw h2).1 e2
    have ha : 0 < a ^ 2 := by
      have : a ≠ 0 := fun h => hu (by simp [h])
      positivity
    have hb : 0 < b ^ 2 := by
      have : b ≠ 0 := fun h => hv (by simp [h])
      positivity
    have hc : 0 < c ^ 2 := by
      have : c ≠ 0 := fun h => hw (by simp [h])
      positivity
    have h01 := h 0 1 (by decide)
    have h12 := h 1 2 (by decide)
    have h02 := h 0 2 (by decide)
    have : 0 < a ^ 2 * b ^ 2 * c ^ 2 * (crossValue (r 0) (r 1) * crossValue (r 1) (r 2) *
        -crossValue (r 0) (r 2)) :=
      mul_pos (by positivity) (mul_pos (mul_pos_of_neg_of_neg h01 h12) (neg_pos.2 h02))
    convert this using 1
    simp only [crossValue, Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    have h1 : crossValue u v ≠ 0 := fun h' => by simp [h'] at h
    have h2 : crossValue w u ≠ 0 := fun h' => by simp [h'] at h
    refine ⟨![u, -crossValue u v • v, crossValue w u • w], fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact ⟨hu, rfl⟩
      · exact ⟨smul_ne_zero (neg_ne_zero.2 h1) hv, (mk_eq_mk_iff' ℝ _ _ hv _).2
          ⟨_, inv_smul_smul₀ (neg_ne_zero.2 h1) v⟩⟩
      · exact ⟨smul_ne_zero h2 hw, (mk_eq_mk_iff' ℝ _ _ hw _).2 ⟨_, inv_smul_smul₀ h2 w⟩⟩
    · have h3 := sq_pos_of_ne_zero h1
      have h4 := sq_pos_of_ne_zero h2
      fin_cases i <;> fin_cases j <;> simp [crossValue] at hij h h3 h4 ⊢ <;> nlinarith

end Published2
