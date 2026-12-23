/-
One-forms in two frames.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# One-forms in two frames

The components of a one-form in a second frame determine those in the first one, and the forms of
connections are the same for two invariant frames.

## Main results

* `FurtherProofs.PropertyP.formIn_formIn`: the components determine each other.
* `FurtherProofs.PropertyP.IsConnection.formIn`: connections.
* `FurtherProofs.PropertyP.covForm_formIn`: covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ) {A : Fin 4 → M → ℍ[ℝ]}

theorem formIn_add (a b : Fin 4 → M → ℍ[ℝ]) :
    formIn he f (a + b) = formIn he f a + formIn he f b := by
  funext i x
  simp [formIn, smul_add, Finset.sum_add_distrib]

theorem formIn_sub (a b : Fin 4 → M → ℍ[ℝ]) :
    formIn he f (a - b) = formIn he f a - formIn he f b := by
  funext i x
  simp [formIn, smul_sub, Finset.sum_sub_distrib]

theorem formIn_smul (c : ℝ) (a : Fin 4 → M → ℍ[ℝ]) :
    formIn he f (c • a) = c • formIn he f a := by
  funext i x
  simp only [formIn, Pi.smul_apply, Finset.smul_sum, smul_comm c]

/-- **The components in two frames determine each other.** -/
theorem formIn_formIn (a : Fin 4 → M → ℍ[ℝ]) : formIn he f (formIn hf e a) = a := by
  funext i x
  have h1 : ∀ k, ∑ j, frameMatrix he f x i j * frameMatrix hf e x j k =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i k := fun k => by
    rw [← Matrix.mul_apply, frameMatrix_mul_symm he hf]
  simp only [formIn, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h1, Matrix.one_apply]

variable {he hf}

/-- The values of the form in the second frame. -/
theorem toForm_formIn (a : Fin 4 → M → ℍ[ℝ]) (x : M) :
    toForm (formIn he f a) x = formTurn (frameMatrix he f x) (toForm a x) := rfl

/-- **Connections in the second frame.** -/
theorem IsConnection.formIn (hA : IsConnection I q A) (ht : IsTwist e q) (ht' : IsTwist f q)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ) :
    IsConnection I q (formIn he f A) := fun i =>
  ⟨contMDiff_finsetSum fun j _ => (contMDiff_frameMatrix he hf i j).smul (hA j).1, fun x => by
    have h1 : realPart (∑ j, frameMatrix he f x i j • A j x) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_smul, realPart_apply, (hA j).2.1, smul_zero]
    exact h1, fun g x => by
    simp only [PropertyP.formIn, ht.frameMatrix_smul ht' he, (hA _).2.2 g x, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]⟩

/-- **Covariant derivatives in the second frame.** -/
theorem covForm_formIn (φ : M → ℍ[ℝ]) (x : M) :
    covForm f (formIn he f A) φ x = formTurn (frameMatrix he f x) (covForm e A φ x) := by
  ext i : 1
  simp only [covForm_apply, formTurn_apply, formIn, frameDeriv_eq_sum_frameMatrix_smul he f i φ,
    smul_add, Finset.sum_add_distrib, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_sub,
    Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]

end FurtherProofs.PropertyP
