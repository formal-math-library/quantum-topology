/-
The fibres over three close points near a double locus.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.BlockSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.NearCore

/-!
# The fibres over three close points

Over the points `-η`, `0`, `η` and others the coordinates near the double locus make the fibre a
bundle of surfaces over a fibre of the smaller slice.

## Main results

* `SeidelSmith.cubicChart_mem_fibre_iff`: the equations of the surfaces.
-/

open Matrix Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {c' : Fin (2 * (n + 1)) → ℂ} {η : ℂ}

/-- The determinant of the polynomial of a point of a fibre. -/
theorem det_blockPolynomial_of_mem_fibre {y : Slice (n + 1)} (hy : y ∈ fibre (n + 1) c')
    (hs : ∑ k, c' k = ∑ k, c k) :
    (blockPolynomial y).det = taylorAlgHom (-place c) (∏ k, (X - C (c' k))) := by
  have h : (∑ j, c' j) / (2 * ((n + 1 : ℕ) : ℂ)) = -place c := by
    rw [hs, place]
    push_cast
    ring
  rw [← charpoly_sliceMatrix, hy, map_prod, h]
  refine Finset.prod_congr rfl fun k _ => ?_
  change _ = taylor _ (X - C _)
  simp only [map_sub, taylor_X, taylor_C, C_neg]
  ring

/-- **The equations of the surfaces.**  The points `-η`, `0`, `η` replace the point `0` of the
smaller configuration. -/
theorem cubicChart_mem_fibre_iff (hn : 1 ≤ n) (hc : Function.Injective c) (h0 : c k₀ = 0)
    {Q : Slice n} (hQ : Q ∈ fibre n c) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P = kernelProjection (rootWeight c k₀) (place c) (shifted (place c) Q))
    (hc' : ∏ k, (X - C (c' k)) =
      (X ^ 3 - C (η ^ 2) * X) * ∏ k ∈ Finset.univ.erase k₀, (X - C (c k)))
    (m : Matrix (Fin 2) (Fin 2) ℂ) :
    cubicChart (place c) 0 (rootWeight c k₀) (Q, m) ∈ fibre (n + 1) c' ↔
      (P * m).trace = ((1 - P) * m).trace ^ 2 - η ^ 2 ∧ m.det = 0 := by
  have hP' : P = kernelProjection (rootWeight c k₀) (c k₀ + place c) (shifted (place c) Q) := by
    rw [h0, zero_add, hP]
  constructor
  · intro h
    have hs : ∑ k, c' k = ∑ k, c k := by
      have h1 := congrArg nextCoeff hc'
      have h2 : (X ^ 3 - C (η ^ 2) * X : ℂ[X]) = (⟨1, 0, -η ^ 2, 0⟩ : Cubic ℂ).toPoly := by
        simp only [Cubic.toPoly, C_1, C_0, C_neg]
        ring
      rw [h2, prod_X_sub_C_nextCoeff, (Cubic.monic_of_a_eq_one rfl).nextCoeff_mul
        (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _), prod_X_sub_C_nextCoeff,
        nextCoeff_of_natDegree_pos (by
          rw [Cubic.natDegree_of_a_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0)]
          exact three_pos),
        Cubic.natDegree_of_a_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0), Cubic.coeff_eq_b, zero_add] at h1
      rw [neg_injective h1, ← Finset.add_sum_erase _ c (Finset.mem_univ k₀), h0, zero_add]
    have h1 := det_blockPolynomial_of_mem_fibre h hs
    have h2 : ∀ μ : ℂ, taylorAlgHom (-place c) (X - C μ) = X - C (μ + place c) := fun μ => by
      change taylor _ (X - C μ) = _
      simp only [map_sub, taylor_X, taylor_C, C_neg, C_add]
      ring
    have h3 := blockPolynomial_cubicChart hn hc hQ k₀ m
    have h4 := det_cubicModel (e := place c) (m := m) (det_shifted_eq_mul hn hQ k₀)
      (rootWeight_mul_eval hc)
    rw [← h3, h0, zero_add, h1, hc', map_mul, map_prod, mul_comm, ← hP] at h4
    simp only [h2] at h4
    have h5 := mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun k _ => X_sub_C_ne_zero _) h4
    have h6 : taylorAlgHom (-place c) (X ^ 3 - C (η ^ 2) * X) =
        (X - C (place c)) ^ 3 - C (η ^ 2) * (X - C (place c)) := by
      change taylor _ _ = _
      rw [map_sub, taylor_X_pow, taylor_mul, taylor_X, taylor_C, C_neg, ← sub_eq_add_neg]
    rw [h6] at h5
    have h7 := congrArg (eval (place c)) h5
    have h8 := congrArg (eval (place c + 1)) h5
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, sub_self,
      add_sub_cancel_left] at h7 h8
    have h9 : m.det = 0 := by linear_combination -h7
    exact ⟨by linear_combination -h8 - h9, h9⟩
  · rintro ⟨h1, h2⟩
    have h := (cubicChart_mem_fibre (m := m) hn hc hQ hP' (hc'.trans ?_)).2
    · rwa [h0] at h
    · rw [h0, h1, h2]
      simp only [C_0, C_sub, C_pow]
      ring

end SeidelSmith
