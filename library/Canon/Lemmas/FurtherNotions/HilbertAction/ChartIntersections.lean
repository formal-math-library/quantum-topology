/-
Intersections of the charts of the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartGrading
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartLocalisation
import Mathlib.RingTheory.GradedAlgebra.RingHom

/-!
# Intersections of charts

Let the charts `M ⊆ M'` have the same sizes.  The smaller chart `M'` is the locus in `M` where a
homogeneous function is invertible, and its intersection with further charts is the locus where the
same function is invertible.

## Main results

* `Supplements.HilbertKTheory.exists_eq_mul`, `Supplements.HilbertKTheory.exists_mul_eq`: the
  localisation in homogeneous form.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open Functions

variable {M M' : Finset (Finset (ℕ × ℕ))}

/-- The restriction to a smaller chart keeps the homogeneous parts. -/
theorem res_proj (h : M ⊆ M') (w : ℤ × ℤ) (f : Functions M) :
    res h (GradedRing.proj (piece M) w f) = GradedRing.proj (piece M') w (res h f) :=
  GradedRingHom.map_directSumDecompose (𝒜 := piece M) (ℬ := piece M')
    { (res h : Functions M →+* Functions M') with map_mem := res_mem_piece h }

/-- Powers of homogeneous functions are homogeneous. -/
theorem pow_mem_piece {v : ℤ × ℤ} {f : Functions M} (hf : f ∈ piece M v) (k : ℕ) :
    f ^ k ∈ piece M (k • v) :=
  SetLike.pow_mem_graded k hf

variable {N N' : Finset (Finset (ℕ × ℕ))}

/-- Functions on the intersection of a smaller chart with further charts are fractions, with a
denominator from the larger chart that is invertible on the smaller one. -/
theorem exists_eq_mul (h : M ⊆ M') (hs : M'.image Finset.card = M.image Finset.card)
    (hMN : M ⊆ N) (hN : N ⊆ N') (hM' : M' ⊆ N') (hN' : N' ⊆ N ∪ M') {w : ℤ × ℤ} {y : Functions N'}
    (hy : y ∈ piece N' w) :
    ∃ (v : ℤ × ℤ) (Δ : Functions M) (x : Functions N), Δ ∈ piece M v ∧ IsUnit (res h Δ) ∧
      x ∈ piece N (w + v) ∧ res hN x = res (hMN.trans hN) Δ * y := by
  obtain ⟨v, Δ, hΔ, hu, hloc, -⟩ := exists_localisation h hs
  obtain ⟨k, x, hx⟩ := (hloc hMN hN hM' hN').1 y
  refine ⟨k • v, Δ ^ k, GradedRing.proj (piece N) (w + k • v) x, pow_mem_piece hΔ k, ?_,
    SetLike.coe_mem _, ?_⟩
  · rw [map_pow]
    exact hu.pow k
  · rw [res_proj, hx, ← map_pow]
    refine DirectSum.decompose_of_mem_same (piece N') ?_
    rw [add_comm]
    exact mul_mem_piece (res_mem_piece _ (pow_mem_piece hΔ k)) hy

/-- A function that is invertible on the intersection of a smaller chart with further charts divides
a function from the larger chart that is invertible on the smaller one. -/
theorem exists_mul_eq (h : M ⊆ M') (hs : M'.image Finset.card = M.image Finset.card)
    (hMN : M ⊆ N) (hN : N ⊆ N') (hM' : M' ⊆ N') (hN' : N' ⊆ N ∪ M') {w : ℤ × ℤ} {u : Functions N}
    (hu : u ∈ piece N w) (hunit : IsUnit (res hN u)) :
    ∃ (v : ℤ × ℤ) (Δ : Functions M) (z : Functions N), Δ ∈ piece M v ∧ IsUnit (res h Δ) ∧
      z ∈ piece N (v - w) ∧ res hMN Δ = u * z := by
  obtain ⟨v, Δ, hΔ, hΔu, hloc, -⟩ := exists_localisation h hs
  obtain ⟨y, hy⟩ := hunit.exists_right_inv
  obtain ⟨k, x, hx⟩ := (hloc hMN hN hM' hN').1 y
  obtain ⟨l, hl⟩ := (hloc hMN hN hM' hN').2 (u * x - res hMN Δ ^ k) (by
    rw [map_sub, map_mul, hx, map_pow, scale_scale, one_mul, mul_left_comm, hy, mul_one, sub_self])
  rw [mul_sub, sub_eq_zero, ← pow_add] at hl
  have hm := pow_mem_piece hΔ (l + k)
  refine ⟨(l + k) • v, Δ ^ (l + k), GradedRing.proj (piece N) ((l + k) • v - w)
    (res hMN Δ ^ l * x), hm, ?_, SetLike.coe_mem _, ?_⟩
  · rw [map_pow]
    exact hΔu.pow _
  · have h1 := DirectSum.decompose_of_mem_same (piece N) (res_mem_piece hMN hm)
    have h2 := DirectSum.coe_decompose_mul_add_of_left_mem (piece N) (i := w)
      (j := (l + k) • v - w) (b := res hMN Δ ^ l * x) hu
    rw [add_sub_cancel, mul_left_comm, hl, ← map_pow] at h2
    exact h1.symm.trans h2

end Supplements.HilbertKTheory

end
