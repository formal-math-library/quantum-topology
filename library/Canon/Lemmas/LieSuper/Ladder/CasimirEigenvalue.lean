import Canon.Lemmas.LieSuper.Ladder.RungCubic
import Canon.Lemmas.LieSuper.Ladder.Schur

/-!
# The Killing form from the rung operator on the Casimir tensor

On a metrized Lie superalgebra whose Killing form `str (ad x ad y)` is `2 t B(x, y)` the rung
operator multiplies the Casimir tensor by `-2 t`. On a simple Lie superalgebra of finite
dimension over an algebraically closed field of characteristic zero the Killing form is some
multiple of the form, so the converse holds: the scalar by which the rung operator multiplies
the Casimir tensor gives the Killing form. In a matrix model this replaces the computation of
the Killing form by one value of the rung operator.

## Main results

* `LieSuperalgebraB.lid_map_form_casimirTensor`: contracting the Casimir tensor with a vector
  through the form gives the vector back; in particular the Casimir tensor of a nonzero space
  is not zero.
* `LieSuperalgebraB.IsMetrized.supertrace_bracket_comp_bracket_of_rung_casimirTensor`: the
  Killing form is `2 t B` if the rung operator multiplies the Casimir tensor by `-2 t`.
-/

noncomputable section

open TensorProduct

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- Contracting the first factor of the Casimir tensor of a form with a vector `X` through the
form gives `X` back. -/
theorem lid_map_form_casimirTensor {w : Module.Basis ι K L}
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det) (X : L) :
    TensorProduct.lid K L (TensorProduct.map (B X) LinearMap.id (casimirTensor B w)) = X := by
  simp only [casimirTensor, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.lid_tmul]
  exact sum_form_dualVec_smul hG X

/-- **The Killing form from the Casimir tensor.** On a simple Lie superalgebra of finite
dimension over an algebraically closed field of characteristic zero, metrized by `B`, if the
rung operator multiplies the Casimir tensor by `-2 t` then the Killing form `str (ad x ad y)`
is `2 t B(x, y)`. -/
theorem IsMetrized.supertrace_bracket_comp_bracket_of_rung_casimirTensor [IsAlgClosed K]
    [CharZero K] [FiniteDimensional K L] (h : g.IsMetrized B) (hs : g.IsSimple)
    (b : g.HomogeneousBasis ι) {t : K}
    (ht : rung g B b (casimirTensor B b.basis) = -((2 * t) • casimirTensor B b.basis))
    (x y : L) : g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y := by
  obtain ⟨t', ht'⟩ := h.exists_supertrace_bracket_comp_bracket hs
  have h1 := RungCalc.rung_casimirTensor h b ht'
  rw [ht] at h1
  obtain ⟨u, v, huv⟩ := hs.1
  have hu : u ≠ 0 := fun hu => huv (by rw [hu, map_zero, LinearMap.zero_apply])
  have h2 := congrArg
    (fun T => TensorProduct.lid K L (TensorProduct.map (B u) LinearMap.id T)) h1
  simp only [map_neg, map_smul, lid_map_form_casimirTensor (h.isUnit_det_toMatrix b.basis),
    neg_inj] at h2
  have h3 : t = t' := by
    have h4 : (2 * t - 2 * t') • u = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.1 h4 with h5 | h5
    · have h6 : (2 : K) * (t - t') = 0 := by linear_combination h5
      exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left two_ne_zero)
    · exact absurd h5 hu
  rw [h3]
  exact ht' x y

end LieSuperalgebraB
