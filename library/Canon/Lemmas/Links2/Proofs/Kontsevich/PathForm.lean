import Canon.Lemmas.Links2.Proofs.Kontsevich.KZForm
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.PathTransport
import Canon.Published2.KZ.Gaudin
import Canon.Published2.KZ.PathForm

/-!
# Gaudin elements and the Knizhnik–Zamolodchikov form along a path

The Gaudin elements from the proof of the invariance of the Kontsevich integral are the official
ones. The form along a path of moving points is `2πi` times the official pull-back.

## Main results

* `Published2.Links.Kontsevich.gaudin_eq`
* `Published2.Links.Kontsevich.pathForm_eq_smul_pathForm`
-/

noncomputable section

namespace Published2.Links.Kontsevich

variable {N : ℕ}

/-- **The Gaudin elements agree.** For all complex points `z` and all elements `T` of an algebra the
element `Canon.Kontsevich.gaudin T S z a` is `Published2.KZ.gaudin T z S a`. -/
theorem gaudin_eq {A : Type*} [Ring A] [Algebra ℂ A] (T : Fin N → Fin N → A) (S : Finset (Fin N))
    (z : Fin N → ℂ) (a : Fin N) :
    Canon.Kontsevich.gaudin T S z a = Published2.KZ.gaudin T z S a :=
  rfl

/-- **The forms along a path agree.** Let `T a b = T b a`, and let the points `z a` with `a` in `S`
be differentiable at the time `t`. Then `Canon.Kontsevich.pathForm T S z t` is `2πi` times the value
of `Published2.KZ.pathForm` for the points of `S`, numbered in increasing order. -/
theorem pathForm_eq_smul_pathForm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {T : Fin N → Fin N → A} (hT : ∀ a b, T a b = T b a) {S : Finset (Fin N)} {z : Fin N → ℝ → ℂ}
    {t : ℝ} (hz : ∀ a ∈ S, DifferentiableAt ℝ (z a) t) :
    Canon.Kontsevich.pathForm T S z t = (2 * Real.pi * Complex.I : ℂ) •
      Published2.KZ.pathForm
        (fun p => T (S.orderEmbOfFin rfl p.1.1) (S.orderEmbOfFin rfl p.1.2))
        (fun s a => z (S.orderEmbOfFin rfl a) s) t := by
  have hd : deriv (fun s a => z (S.orderEmbOfFin rfl a) s) t =
      fun a => deriv (z (S.orderEmbOfFin rfl a)) t :=
    deriv_pi fun a => hz _ (S.orderEmbOfFin_mem rfl a)
  rw [Canon.Kontsevich.pathForm, kzForm_eq_comp, kzForm_univ_eq_sum fun _ _ => hT _ _,
    Published2.KZ.pathForm, smul_inv_smul₀ Complex.two_pi_I_ne_zero, hd, ← Fintype.sum_prod_type',
    ← Finset.sum_filter,
    Finset.sum_subtype (p := fun p : Fin S.card × Fin S.card => p.1 < p.2) _ (by simp)]
  exact Finset.sum_congr rfl fun p _ => by simp [div_eq_inv_mul]

end Published2.Links.Kontsevich

end
