/-
The crossing identity.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Split
import Canon.Lemmas.Jacobi.Strands.Plane.Union

/-!
# The end values of the pieces are the sums over the crossings

## Main results

* `Jacobi.Strands.crossingIdentity`: the identity that makes the field of pieces flat.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ} {p v w : Feet n} {D : ℕ}

/-- **The end values of the pieces are the sums over the crossings.** -/
theorem crossingIdentity (hgen : ∀ a b, v a = v b → w a = w b) : CrossingIdentity p v w D := by
  intro d hd φ ψ hψ hU hbdd
  obtain ⟨C, hC⟩ := hbdd
  have hψ' : Measurable fun y : Fin 2 → ℝ => ψ (y 0, y 1) :=
    hψ.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hfeet : ∀ y : Fin 2 → ℝ, ψ (y 0, y 1) ≠ 0 → FeetDistinct p v w y := fun y hy => by
    have h := not_imp_comm.1 (hU (y 0, y 1)) hy
    have e : (![y 0, y 1] : Fin 2 → ℝ) = y := funext fun j => by fin_cases j <;> rfl
    simpa [distinctRegion, e] using h
  have h := sum_endValue_add_pairEndValue p v w φ hψ' (fun y => hC _) hfeet hd
  set I := fun i k : BoundedPiece n D => ∫ u, ∫ u', crossIntegrand p v w i k ψ u u' with hI
  have hswap : ∑ i : BoundedPiece n D,
      ∑ k ∈ Finset.univ.filter (fun k : BoundedPiece n D => i.1.degree + k.1.degree = d),
        φ (k.1.value * i.1.value) * I i k = -∑ i : BoundedPiece n D,
      ∑ k ∈ Finset.univ.filter (fun k : BoundedPiece n D => i.1.degree + k.1.degree = d),
        φ (i.1.value * k.1.value) * I i k := by
    simp only [Finset.sum_filter, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm]
    split_ifs
    · rw [hI]
      exact (congrArg (φ (i.1.value * k.1.value) * ·)
        (integral_crossIntegrand_swap p v w i k ψ hψ hC)).trans (mul_neg _ _)
    · simp
  have he : ∀ i k : BoundedPiece n D, pairEndValue i.1 k.1 φ p v w (fun y => ψ (y 0, y 1)) =
      φ (i.1.value * k.1.value - k.1.value * i.1.value) * I i k := fun i k =>
    pairEndValue_eq p v w φ i k ψ hgen hψ hC
  simp only [he, map_sub, sub_mul, Finset.sum_sub_distrib, hswap, sub_neg_eq_add] at h
  refine Eq.trans ?_ (show ∑ i : BoundedPiece n D,
      ∑ k ∈ Finset.univ.filter (fun k : BoundedPiece n D => i.1.degree + k.1.degree = d),
        φ (i.1.value * k.1.value) * I i k = _ from rfl)
  refine neg_eq_iff_add_eq_zero.2 (Eq.trans ?_ h)
  congr 1
  ring

end Jacobi.Strands

end
