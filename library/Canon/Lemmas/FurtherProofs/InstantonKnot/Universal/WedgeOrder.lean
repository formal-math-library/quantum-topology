/-
Products of forms on spaces of sections in the other order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionForm

/-!
# Products of forms in the other order

The product of two forms on the sections of a bundle is graded commutative.

## Main result

* `FurtherProofs.InstantonKnot.SectionForm.wedge_comm_apply`
-/

open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.SectionForm

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ}

/-- **Products are graded commutative.** -/
theorem wedge_comm_apply (Ω : SectionForm M V k) (Ω' : SectionForm M V l) (A : M → V)
    (a : Fin (k + l) → M → V) : Ω.wedge Ω' A a =
      (-1) ^ (k * l) * Ω'.wedge Ω A (a ∘ finCongr (Nat.add_comm l k)) := by
  let B (c : Fin (k + l) → ℝ) : M → V := A + ∑ i, c i • a i
  have h0 : B 0 = A := by simp [B]
  have h1 (i : Fin (k + l)) : variation B 0 (Pi.single i 1) = a i := by
    funext x
    have h2 : HasFDerivAt (fun c : Fin (k + l) → ℝ => B c x)
        (∑ i, (ContinuousLinearMap.proj i : (Fin (k + l) → ℝ) →L[ℝ] ℝ).smulRight (a i x)) 0 := by
      have h3 : (fun c : Fin (k + l) → ℝ => B c x) = fun c => A x + ∑ i, c i • a i x := by
        funext c
        simp [B]
      rw [h3]
      exact (HasFDerivAt.fun_sum fun i _ => (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + l) => ℝ) i)).smul_const
          (a i x)).const_add _
    rw [variation_apply, h2.fderiv]
    simp [Pi.single_apply]
  have h4 {m : ℕ} (Ω : SectionForm M V m) (e : Fin m → Fin (k + l)) :
      Ω.pullback B 0 (fun i => Pi.single (e i) 1) = Ω A (a ∘ e) := by
    rw [pullback_apply, h0]
    exact congrArg _ (funext fun i => h1 (e i))
  have h5 := WedgeAlgebra.wedgeAt_comm (Ω.pullback B 0) (Ω'.pullback B 0) fun i => Pi.single i 1
  rw [← pullback_wedge, ← pullback_wedge, smul_eq_mul] at h5
  exact (h4 (Ω.wedge Ω') id).symm.trans (h5.trans (congrArg _ (h4 (Ω'.wedge Ω) _)))

end FurtherProofs.InstantonKnot.SectionForm
