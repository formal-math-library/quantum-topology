/-
The turns of the boundaries of the discs over a diameter of the round circle.
-/
import Canon.Lemmas.KnotContact.DiscWeight.UnknotCrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Turns of the boundaries of discs over a diameter

The boundary of the disc for the signs `δ` and `σ` goes through half a turn along the circle and
half a turn about it, in the senses given by the signs, in all coordinates of the lift.

## Main statement

* `KnotContact.top_sub_bot_eq`: the differences of the limits of the coordinates.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace KnotContact

/-- The coordinates of the boundary of the disc for the signs `δ` and `σ` change by `-δ π` and
`-σ π`. -/
theorem top_sub_bot_eq {δ σ : ℝ} (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) {lift : ℝ → Fin 2 → ℝ}
    (hc : Continuous lift) (h : ∀ x : ℝ, (Knot.unknot 0 (lift x 0),
      (!₂[Real.sin (lift x 1) * Real.cos (lift x 0), Real.sin (lift x 1) * Real.sin (lift x 0),
        Real.cos (lift x 1)] : Space)) = ((discMap δ σ x).1, direction (discMap δ σ x)))
    {top bot : Fin 2 → ℝ} (ht : Tendsto lift atTop (𝓝 top)) (hb : Tendsto lift atBot (𝓝 bot)) :
    top - bot = ![-(δ * Real.pi), -(σ * Real.pi)] := by
  have hper (x : ℝ) (l : Fin 2) :
      ∃ k : ℤ, lift x l - discLift δ σ x l = 2 * Real.pi * k := by
    have e := (h x).trans (discMap_ofReal hδ hσ x)
    have e1 := congrArg Prod.fst e
    have c0 : Real.cos (lift x 0) = Real.cos (discParameter δ x) := congrArg (· 0) e1
    have s0 : Real.sin (lift x 0) = Real.sin (discParameter δ x) := congrArg (· 1) e1
    have c1 : Real.cos (lift x 1) = Real.cos (discTurn σ x) := congrArg (fun p => p.2 2) e
    have a1 : Real.sin (lift x 1) * Real.cos (lift x 0) =
        Real.sin (discTurn σ x) * Real.cos (discParameter δ x) := congrArg (fun p => p.2 0) e
    have b1 : Real.sin (lift x 1) * Real.sin (lift x 0) =
        Real.sin (discTurn σ x) * Real.sin (discParameter δ x) := congrArg (fun p => p.2 1) e
    have s1 : Real.sin (lift x 1) = Real.sin (discTurn σ x) := by
      rw [c0] at a1
      rw [s0] at b1
      linear_combination Real.cos (discParameter δ x) * a1 + Real.sin (discParameter δ x) * b1 -
        (Real.sin (lift x 1) - Real.sin (discTurn σ x)) *
          Real.sin_sq_add_cos_sq (discParameter δ x)
    fin_cases l
    · exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj c0 s0)
    · exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj c1 s1)
  obtain ⟨ht', hb'⟩ := tendsto_discLift δ σ
  funext l
  have hconst (x : ℝ) : lift x l - discLift δ σ x l = lift 0 l - discLift δ σ 0 l := by
    set g : ℝ → ℝ := fun x => lift x l - discLift δ σ x l
    have hg : Continuous g := ((continuous_apply l).comp hc).sub
      ((continuous_apply l).comp (continuous_discLift δ σ))
    have hr : (range g).Countable := (countable_range fun k : ℤ => 2 * Real.pi * k).mono (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := hper x l
      exact ⟨k, hk.symm⟩)
    exact hr.isTotallyDisconnected _ subset_rfl (isPreconnected_range hg) ⟨x, rfl⟩ ⟨0, rfl⟩
  have h1 := tendsto_nhds_unique ((tendsto_pi_nhds.1 ht l).sub (tendsto_pi_nhds.1 ht' l))
    (tendsto_const_nhds.congr fun x => (hconst x).symm)
  have h2 := tendsto_nhds_unique ((tendsto_pi_nhds.1 hb l).sub (tendsto_pi_nhds.1 hb' l))
    (tendsto_const_nhds.congr fun x => (hconst x).symm)
  fin_cases l <;> simp at h1 h2 ⊢ <;> linarith

end KnotContact
