/-
A family of representations and an action near a cone point that jump at the unit circle.
-/
import Canon.Lemmas.Goldman.Representation.ConePoint

/-!
# Jumps at the unit circle

The family of representations at a cone point, conjugated by a translation from the unit circle on,
keeps its classes and its velocities at the apex but is not continuous.  The turns inside the unit
circle with the inverse turns outside form an action with the orbits of the turns, which is not
continuous either.

## Main results

* `Goldman.ConePoint.mk_jump`, `Goldman.ConePoint.jump_eventually`: the classes and the family near
  the apex.
* `Goldman.ConePoint.mixed_mul`, `Goldman.ConePoint.exists_mixed`: an action with the same orbits.
-/

open CharacterVariety (HomConj)
open Goldman.FlipGroup (E₀)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.ConePoint

theorem ball_mem_nhds : {q : Space | ‖q‖ < 1} ∈ 𝓝 (0 : Space) :=
  (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖(0 : Space)‖ < 1 by simp)

/-- The family conjugated by the translation by one from the unit circle on. -/
def jump (q : Space) : FreeTwo →* Motion :=
  if ‖q‖ < 1 then rep q else (MulAut.conj (mk 1 1)).toMonoidHom.comp (rep q)

theorem mk_jump (q : Space) : HomConj.mk (jump q) = HomConj.mk (rep q) := by
  rw [jump]
  split
  · rfl
  · have h : HomConj.mk (rep q) = HomConj.mk ((MulAut.conj (mk 1 1)).toMonoidHom.comp (rep q)) :=
      Quotient.sound ⟨mk 1 1, rfl⟩
    exact h.symm

theorem jump_eventually : jump =ᶠ[𝓝 0] rep := by
  filter_upwards [ball_mem_nhds] with q hq using if_pos hq

theorem velocity_jump (v : Space) (γ : FreeTwo) :
    velocity model (fun t : ℝ => jump (t • v)) γ = velocity model (fun t : ℝ => rep (t • v)) γ := by
  have ht : Filter.Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ v)
  have h : (fun t : ℝ => jump (t • v) γ * (jump ((0 : ℝ) • v) γ)⁻¹) =ᶠ[𝓝 0]
      fun t : ℝ => rep (t • v) γ * (rep ((0 : ℝ) • v) γ)⁻¹ := by
    filter_upwards [ht.eventually jump_eventually] with t h
    rw [h, (ht.eventually jump_eventually).self_of_nhds]
  have e := h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := model)
  exact congrArg (fun L : ℝ →L[ℝ] ℂ × E₀ => L 1) e

/-- The turns inside the unit circle and the inverse turns outside. -/
def mixed (h : Motion) (q : Space) : Space := if ‖q‖ < 1 then act h q else twist h q

theorem mixed_mul (h k : Motion) (q : Space) : mixed (h * k) q = mixed h (mixed k q) := by
  by_cases hq : ‖q‖ < 1
  · have e : mixed k q = act k q := if_pos hq
    rw [e, mixed, mixed, if_pos hq, if_pos (by rw [act, norm_rotate]; exact hq)]
    exact rotate_mul h.2 k.2 q
  · have e : mixed k q = twist k q := if_neg hq
    rw [e, mixed, mixed, if_neg hq, if_neg (by rw [twist, norm_rotate]; exact hq)]
    exact twist_mul h k q

theorem mixed_one (q : Space) : mixed 1 q = q := by
  rw [mixed]
  split
  · exact rotate_one q
  · rw [twist, show ((1 : Motion).2)⁻¹ = 1 from inv_one]
    exact rotate_one q

theorem mixed_eventually (h : Motion) : mixed h =ᶠ[𝓝 0] rotate h.2 := by
  filter_upwards [ball_mem_nhds] with q hq using if_pos hq

theorem exists_mixed (q : Space) (r : Rot) : ∃ h : Motion, h.1 = 0 ∧ mixed h q = rotate r q := by
  by_cases hq : ‖q‖ < 1
  · exact ⟨mk 0 r, rfl, if_pos hq⟩
  · refine ⟨mk 0 r⁻¹, rfl, (if_neg hq).trans ?_⟩
    rw [twist, mk_snd, inv_inv]

theorem exists_rotate_eq_mixed (h : Motion) (q : Space) : ∃ r, rotate r q = mixed h q := by
  rw [mixed]
  split <;> exact ⟨_, rfl⟩

end Goldman.ConePoint

end
