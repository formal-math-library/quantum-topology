/-
The tangent vectors of a fibre that conjugate the polynomial of matrices.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleResidue
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowBlowDown

/-!
# Vectors of conjugation

A fibre of the adjoint quotient is kept by the conjugation of the polynomial of matrices with a
constant matrix.  So each matrix gives a tangent vector of the fibre, along which the values of the
polynomial at the roots change by their commutators with the matrix.

## Main results

* `SymplecticKhovanov.exists_derivAt_rootValue_eq`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Polynomial FurtherProofs.SeidelSmith
  SeidelSmith Set
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] {ι : M → Slice n} {μ : Fin (2 * n) → ℂ}

/-- **The vectors of conjugation.** -/
theorem exists_derivAt_rootValue_eq (hn : 1 ≤ n) (hι : IsKahlerEmbedding (d := 2 * n) ι)
    (hμ : Function.Injective μ) (hY : range ι = fibre n μ) (x : M) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ v : Fin (2 * n) → ℂ, ∀ k a b,
      derivAt (E := Fin (2 * n) → ℂ) (fun x => rootValue μ (ι x) k a b) x v =
        (T * rootValue μ (ι x) k - rootValue μ (ι x) k * T) a b := by
  set P := blockPolynomial (ι x) with hP
  set S : Matrix (Fin 2) (Fin 2) ℂ[X] := T.map C
  have h0 : P * S - S * P = S * tail (ι x) - tail (ι x) * S := by
    rw [hP, blockPolynomial, sub_mul, mul_sub, Matrix.scalar_commute _ (Commute.all _)]
    abel
  obtain ⟨u, hu⟩ := exists_tail_eq (n := n) (T := P * S - S * P) (fun a b => by
    have h1 : ∀ c d e f, C (T e f) * tail (ι x) c d ∈ degreeLT ℂ n := fun c d e f =>
      C_mul_mem_degreeLT _ (mem_degreeLT.2 (degree_tail_lt (ι x) c d))
    rw [h0, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, mul_comm (tail (ι x) a 0), mul_comm (tail (ι x) a 1)]
    exact mem_degreeLT.1 (sub_mem (add_mem (h1 _ _ _ _) (h1 _ _ _ _))
      (add_mem (h1 _ _ _ _) (h1 _ _ _ _)))) (by
    rw [← coeff_add, show (P * S - S * P) 0 0 + (P * S - S * P) 1 1 = 0 by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring, coeff_zero])
  have h1 : fderiv ℂ (adjointQuotient n) (ι x) u = 0 := funext fun k => by
    have h2 : mixedDet P (tail u) = 0 := by
      simp only [hu, mixedDet, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [fderiv_adjointQuotient_apply, h2, coeff_zero, neg_zero, Pi.zero_apply]
  obtain ⟨v, hv⟩ := (mem_tangent_range_iff hι).1
    (hY ▸ ((mem_tangent_fibre_iff hn hμ (hY ▸ mem_range_self x)).2 u).2 h1)
  refine ⟨v, fun k a b => ?_⟩
  have h2 := derivAt_comp hι (x := x) ((valueEntry (centred μ k) a b).hasFDerivAt.const_add
    (rootValue μ 0 k a b)) v
  have h3 : (fun x => rootValue μ (ι x) k a b) =
      (fun y => rootValue μ 0 k a b + valueEntry (centred μ k) a b y) ∘ ι :=
    funext fun x => eval_blockPolynomial_centred μ (ι x) k a b
  rw [h3, h2, hv, valueEntry_apply, hu]
  simp [rootValue, value, S, hP, Matrix.mul_apply, Fin.sum_univ_two]

end SymplecticKhovanov
