/-
Complex structures for the deformation operator in a turned frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation

/-!
# Complex structures in a turned frame

A rotation of the frame carries left multiplication of the form part by a function `s` to that by
another function.  The commutators with the deformation operators of the two frames correspond.

## Main results

* `FurtherProofs.PropertyP.deformationAt_formLeft_eq_add`: the commutator with the deformation
  operator.
* `FurtherProofs.PropertyP.leftCommutator_turn`: the commutator in a turned frame.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {A : Fin 4 → M → ℍ[ℝ]} {s t : M → ℍ[ℝ]} {u : M → FormSpace}
  {x : M}

/-- The commutator with the deformation operator. -/
theorem deformationAt_formLeft_eq_add (hs : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) s x)
    (hu : MDifferentiableAt I 𝓘(ℝ, FormSpace) u x) :
    deformationAt he A (fun y => formLeft (s y) (u y)) x =
      formLeft (s x) (deformationAt he A u x) + leftCommutator he s x (u x) := by
  have h1 : ∀ k, frameDeriv e k (fun y => formLeft (s y) (u y)) x =
      formLeft (frameDeriv e k s x) (u x) + formLeft (s x) (frameDeriv e k u x) := fun k =>
    frameDeriv_fun_bilin e k isBoundedLinearMap_formLeft.toContinuousLinearMap hs hu
  simp only [leftCommutator, add_apply, FunLike.coe_sum, Finset.sum_apply, sub_apply,
    ContinuousLinearMap.comp_apply, deformationAt, h1, map_add, map_sum, deformationSymbol_formLeft,
    Finset.sum_add_distrib, deformationPotential_eq he A, formBracket_formLeft]
  abel

/-- **The commutator in a turned frame.** -/
theorem leftCommutator_turn [CompleteSpace E]
    (hR : ∀ x, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (ht : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ t)
    (hst : ∀ x, t x = quaternionTurn (frameMatrix he f x) (s x)) (x : M) (a : FormSpace) :
    leftCommutator hf t x (formTurn (frameMatrix he f x) a) =
      formTurn (valueTurn (frameMatrix he f x)) (leftCommutator he s x a) := by
  have h0 : formIn he f (0 : Fin 4 → M → ℍ[ℝ]) = 0 := by
    funext i y
    simp [formIn]
  have ha : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun _ : M => a := contMDiff_const
  have hsa : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun y => formLeft (s y) a :=
    isBoundedLinearMap_formLeft.contDiff.contMDiff.comp hs |>.clm_apply ha
  have hRa := contMDiffAt_turned (x := x) (fun i k => contMDiff_frameMatrix he hf i k x) (ha x)
  have h1 := deformationAt_formLeft_eq_add (he := hf) (A := 0)
    ((ht x).mdifferentiableAt (by simp)) (hRa.mdifferentiableAt (by simp))
  have h2 := deformationAt_formLeft_eq_add (he := he) (A := 0) (u := fun _ => a)
    ((hs x).mdifferentiableAt (by simp)) ((ha x).mdifferentiableAt (by simp))
  have h3 : (fun y => formLeft (t y) (formTurn (frameMatrix he f y) a)) =
      fun y => formTurn (frameMatrix he f y) (formLeft (s y) a) := funext fun y => by
    rw [formTurn_formLeft (hR y), hst]
  have h4 := deformationAt_formIn (hf := hf) (A := 0) hR (hsa x)
  have h5 := deformationAt_formIn (hf := hf) (A := 0) hR (ha x)
  rw [h0] at h4 h5
  rw [h3, h4, h2, h5, map_add, valueTurn_formLeft (hR x), hst, add_right_inj] at h1
  exact h1.symm

end FurtherProofs.PropertyP
