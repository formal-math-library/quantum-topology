/-
Turns are changes of the logarithm.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Turn
import Canon.Lemmas.Links2.Winding.Basic

/-!
# Turns are changes of the logarithm

`LowDimensionalTopology.Tower.turn` takes functions on the real line and sees their values on the unit
interval.  For a function that is continuous and without zeros there it is the official change of
the logarithm `Published2.Winding.logChange`, and for every other function it is `0`.
-/

open LowDimensionalTopology.Tower Set unitInterval

namespace Published3.Links

/-- The turn of a function that follows a path without zeros on the unit interval is the change of
the logarithm along the path. -/
theorem turn_eq_logChange (γ : C(I, {z : ℂ // z ≠ 0})) {g : ℝ → ℂ} (h : ∀ t : I, g t = γ t) :
    turn g = Published2.Winding.logChange γ := by
  obtain ⟨l, hl⟩ := Published2.Winding.exists_log γ
  rw [Published2.Winding.logChange_eq_sub l.continuous hl,
    turn_eq (φ := IccExtend zero_le_one l) l.continuous.Icc_extend'.continuousOn fun s hs => ?_]
  · simp
  · rw [IccExtend_of_mem _ _ hs, hl, ← h]

/-- Every other function has turn `0`. -/
theorem turn_eq_zero {g : ℝ → ℂ}
    (h : ¬∃ γ : C(I, {z : ℂ // z ≠ 0}), ∀ t : I, g t = γ t) : turn g = 0 :=
  dif_neg fun ⟨φ, hφ, he⟩ => h ⟨⟨fun t => ⟨Complex.exp (φ t), Complex.exp_ne_zero _⟩,
    (hφ.domRestrict.cexp).subtype_mk _⟩, fun t => he t t.2⟩

end Published3.Links
