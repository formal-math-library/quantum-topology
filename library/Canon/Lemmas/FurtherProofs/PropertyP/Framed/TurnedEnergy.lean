/-
The energy and the charge in a turned frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation

/-!
# Energy and charge in a turned frame

The densities of the energy and of the charge of a connection on a framed four-manifold do not
change when the frame is turned.

## Main results

* `FurtherProofs.PropertyP.energyDensity_formIn`: the energy.
* `FurtherProofs.PropertyP.chargeDensity_formIn`: the charge.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {A : Fin 4 → M → ℍ[ℝ]} {x : M}

/-- The curvature is antisymmetric. -/
theorem curvature_swap (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (i j : Fin 4)
    (x : M) : curvature he A i j x = -curvature he A j i x := by
  rw [curvature, curvature, extDeriv_swap, Ring.lie_def, Ring.lie_def]
  abel

/-- The density of the energy as a sum over all pairs of fields. -/
theorem two_mul_energyDensity (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (x : M) :
    2 * energyDensity he A x = ∑ i, ∑ j, ‖curvature he A i j x‖ ^ 2 := by
  have h0 (i) : curvature he A i i x = 0 := by
    have h := curvature_swap he A i i x
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  have h1 (i j) : ‖curvature he A i j x‖ = ‖curvature he A j i x‖ := by
    rw [curvature_swap, norm_neg]
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have e4 : (1 : Fin 3) + 1 = 2 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (1 : Fin 3) + 2 = 0 := rfl
  have e7 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [energyDensity, Fin.sum_univ_three, zero_add, e1, e2, e3, e4, e5, e6, e7,
    Fin.sum_univ_four, h0, h1 1 0, h1 2 0, h1 3 0, h1 2 1, h1 3 1, h1 3 2, norm_zero]
  ring

variable [CompleteSpace E] (hR : frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x)
include hR hA

/-- **The density of the energy in a turned frame.** -/
theorem energyDensity_formIn : energyDensity hf (formIn he f A) x = energyDensity he A x := by
  have h := sum_norm_rotated_sq (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
    fun k l => curvature he A k l x
  simp only [← curvature_formIn (hf := hf) hA, ← two_mul_energyDensity] at h
  linarith

/-- **The density of the charge in a turned frame.** -/
theorem chargeDensity_formIn : chargeDensity hf (formIn he f A) x = chargeDensity he A x := by
  have h1 := energyDensity_eq hf (formIn he f A) x
  have h2 (v : FormSpace) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ∑ i : Fin 3, ‖v i.succ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have h3 : ∑ i, ‖selfDualCurvature hf (formIn he f A) i x‖ ^ 2 =
      ∑ i, ‖selfDualCurvature he A i x‖ ^ 2 := by
    have h := congrArg (· ^ 2) (norm_formTurn_valueTurn hR
      (WithLp.toLp 2 (Fin.cons 0 fun i => selfDualCurvature he A i x)))
    simpa only [h2, formTurn_valueTurn_zero, formTurn_valueTurn_succ, Fin.cons_zero, Fin.cons_succ,
      add_right_inj, ← selfDualCurvature_formIn (hf := hf) hR hA] using h
  rw [energyDensity_formIn hR hA, h3, energyDensity_eq he A x] at h1
  linarith

end FurtherProofs.PropertyP
