/-
Escape arcs exist.
-/
import Canon.Knot.DiscStringLink.Insertion
import Canon.Lemmas.LinkHomotopy.Monotone

/-!
# Existence of escape arcs

A straight segment from one of finitely many points of the open disc to the circle, in a direction
that misses the other points, is an escape arc.

## Main result

* `LinkHomotopy.exists_isEscapeArc`: every point has an escape arc.
-/

open Set
open scoped unitInterval
open DiscStringLink (openDisc IsEscapeArc)

noncomputable section

namespace LinkHomotopy

/-- Every point has an escape arc. -/
theorem exists_isEscapeArc {n : ℕ} (p : Fin n ↪ openDisc) (i : Fin n) :
    ∃ α : C(I, ℂ), IsEscapeArc p i α := by
  obtain ⟨v, hv, hline⟩ := Config.exists_direction (p i : ℂ) fun j => (p j : ℂ)
  have hp : ‖(p i : ℂ)‖ < 1 := mem_ball_zero_iff.1 (p i).2
  obtain ⟨s, hs, hnorm⟩ : ∃ s ∈ Icc (0 : ℝ) (2 / ‖v‖), ‖(p i : ℂ) + s • v‖ = 1 := by
    refine intermediate_value_Icc (by positivity) (by fun_prop) ⟨by simpa using hp.le, ?_⟩
    have h2 : ‖(2 / ‖v‖) • v‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp
    have := norm_sub_le ((p i : ℂ) + (2 / ‖v‖) • v) (p i)
    rw [add_sub_cancel_left, h2] at this
    linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at hnorm
    exact hp.ne hnorm
  refine ⟨⟨fun t => (p i : ℂ) + ((t : ℝ) * s) • v, by fun_prop⟩, by simp, by simpa using hnorm,
    fun t ht => ?_, fun t t' e => ?_, fun j hj t e => ?_⟩
  · have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht (Subtype.ext e)
    show ‖(p i : ℂ) + ((t : ℝ) * s) • v‖ < 1
    have e : (p i : ℂ) + ((t : ℝ) * s) • v =
        (1 - (t : ℝ)) • (p i : ℂ) + (t : ℝ) • ((p i : ℂ) + s • v) := by
      rw [sub_smul, one_smul, smul_add, smul_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, hnorm, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg t.2.1]
    nlinarith [norm_nonneg (p i : ℂ)]
  · exact Subtype.ext (mul_right_cancel₀ hs0 (smul_left_injective ℝ hv (add_left_cancel e)))
  · exact hline j (fun e' => hj (p.injective (Subtype.ext e'))) _ e

end LinkHomotopy

end
