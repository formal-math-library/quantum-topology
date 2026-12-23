/-
Brackets with one-forms and products with self-dual two-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormProduct

/-!
# Brackets commute with products

The deformation operator of the anti-self-dual equation depends on the connection by a bracket.  It
commutes with the products with self-dual two-forms.

## Main result

* `FurtherProofs.InstantonKnot.formBracket_formProduct`: the theorem.
-/

open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The brackets with a one-form commute with the products with self-dual two-forms. -/
theorem formBracket_formProduct (A : FormSpace) (w : PiLp 2 fun _ : Fin 4 => ℝ) (a : FormSpace) :
    formBracket A (formProduct ℍ[ℝ] w a) = formProduct ℍ[ℝ] w (formBracket A a) := by
  have h1 (b : FormSpace) : formBracket A b =
      ∑ k, valueSymbol ℍ[ℝ] k (WithLp.toLp 2 fun i => ⁅A k, b i⁆) := by
    ext i : 1
    simp only [valueSymbol_quaternion, WithLp.ofLp_sum, Finset.sum_apply]
    refine Fin.cases rfl (fun i => ?_) i
    simp only [PropertyP.formBracket_apply_succ, PropertyP.deformationSymbol_apply_succ,
      PropertyP.selfDual, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h2 (k : Fin 4) : (WithLp.toLp 2 fun i => ⁅A k, formProduct ℍ[ℝ] w a i⁆ : FormSpace) =
      formProduct ℍ[ℝ] w (WithLp.toLp 2 fun i => ⁅A k, a i⁆) := by
    ext i : 1
    simp only [formProduct_apply, Ring.lie_def, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, smul_sub]
  simp only [h1, h2, valueSymbol_formProduct, map_sum]

end FurtherProofs.InstantonKnot
