import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Extension

/-!
# The twist of the first handles

Conjugation by the surface word of genus `h` fixes it; extended by the identity to `h + n` handles
it is the twist about the curve that bounds the first `h` handles.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.handleTwist`: this element.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.crossed_eq_zero_of_conj`: an
  automorphism moving each generator by a conjugation with a word of class zero is killed by the
  crossed homomorphism. -/

open Matrix

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open _root_.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

variable {g n : ℕ}

variable (g) in
/-- Conjugation by the surface word. -/
def relatorConj : wordStabilizer g :=
  ⟨MulAut.conj (Surface.surfaceRelator g), by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, MulAut.conj_apply, mul_inv_cancel_right]⟩

variable (g n) in
/-- **The twist of the first `g` handles** among `g + n`. -/
def handleTwist : wordStabilizer (g + n) := addHandles g n (relatorConj g)

/-- A word of class zero is invisible to the function of the form on conjugates. -/
theorem formFun_conj {z : FreeGroup (Fin g ⊕ Fin g)} (hz : cl z = 0)
    (x : FreeGroup (Fin g ⊕ Fin g)) : formFun (z * x * z⁻¹) = formFun x := by
  have h := formFun_mul z z⁻¹
  rw [mul_inv_cancel, show formFun (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 from quadraticLift_one _ _,
    hz, map_zero, LinearMap.zero_apply, add_zero] at h
  rw [formFun_mul, formFun_mul, cl_mul, cl_inv, hz]
  simp only [map_zero, LinearMap.zero_apply, neg_zero, add_zero]
  linear_combination -h

/-- An automorphism that moves each generator by a conjugation with a word of class zero acts
trivially on the classes and is killed by `k`. -/
theorem crossed_eq_zero_of_conj {α : Aut g}
    (h : ∀ a, ∃ z, cl z = 0 ∧ α⁻¹ (FreeGroup.of a) = z * FreeGroup.of a * z⁻¹) :
    classMatrix α⁻¹ = 1 ∧ crossed α = 0 := by
  constructor
  · ext p a
    obtain ⟨z, hz, he⟩ := h a
    simp [classMatrix, he, hz, Matrix.one_apply, Pi.single_apply]
  · refine eq_of_omega_eq fun a => ?_
    obtain ⟨z, hz, he⟩ := h a
    rw [map_zero, LinearMap.zero_apply, crossed, omega_dualVec, he, formFun_conj hz, sub_self]

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
