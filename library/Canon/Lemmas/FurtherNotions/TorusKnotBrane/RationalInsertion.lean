/-
The vertices of a graph as rational functions of the parameter of an insertion.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Insertions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Rational functions of the parameter of an insertion

The contribution of a vertex with an insertion `[p₀] / (z - ψ)` is a rational function of `z`.

## Main definitions

* `FurtherNotions.TorusKnotBrane.rationalFunctions`: the functions given by a rational function without
  poles on a set.

## Main results

* `FurtherNotions.TorusKnotBrane.rationalFunctions.markedVertexContribution_mem`: the contribution of a
  vertex whose flags are such functions is one.
-/

noncomputable section

open Finset Polynomial GromovWitten GromovWitten.TorusKnotBrane

namespace FurtherNotions.TorusKnotBrane

variable {K : Type*} [Field K] {S : Set K}

/-- The functions given on `S` by a quotient of polynomials whose denominator has no zero there. -/
def rationalFunctions (S : Set K) : Subring (K → K) where
  carrier := {F | ∃ f h : K[X], ∀ y ∈ S, h.eval y ≠ 0 ∧ F y = f.eval y / h.eval y}
  mul_mem' := by
    rintro F G ⟨f, h, hF⟩ ⟨f', h', hG⟩
    refine ⟨f * f', h * h', fun y hy => ?_⟩
    rw [eval_mul, eval_mul, Pi.mul_apply, (hF y hy).2, (hG y hy).2, div_mul_div_comm]
    exact ⟨mul_ne_zero (hF y hy).1 (hG y hy).1, rfl⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := by
    rintro F G ⟨f, h, hF⟩ ⟨f', h', hG⟩
    refine ⟨f * h' + h * f', h * h', fun y hy => ?_⟩
    rw [eval_add, eval_mul, eval_mul, eval_mul, Pi.add_apply, (hF y hy).2, (hG y hy).2,
      div_add_div _ _ (hF y hy).1 (hG y hy).1]
    exact ⟨mul_ne_zero (hF y hy).1 (hG y hy).1, rfl⟩
  zero_mem' := ⟨0, 1, by simp⟩
  neg_mem' := by
    rintro F ⟨f, h, hF⟩
    exact ⟨-f, h, fun y hy => ⟨(hF y hy).1, by rw [Pi.neg_apply, (hF y hy).2, eval_neg, neg_div]⟩⟩

namespace rationalFunctions

/-- Constants. -/
theorem const_mem (q : K) : (fun _ => q) ∈ rationalFunctions S :=
  ⟨C q, 1, by simp⟩

/-- The argument. -/
theorem id_mem : (fun y : K => y) ∈ rationalFunctions S :=
  ⟨X, 1, by simp⟩

/-- Inverses of functions without zeros. -/
theorem inv_mem {F : K → K} (hF : F ∈ rationalFunctions S) (h0 : ∀ y ∈ S, F y ≠ 0) :
    F⁻¹ ∈ rationalFunctions S := by
  obtain ⟨f, h, hF⟩ := hF
  refine ⟨h, f, fun y hy => ⟨fun hf => h0 y hy ?_, ?_⟩⟩
  · rw [(hF y hy).2, hf, zero_div]
  · rw [Pi.inv_apply, (hF y hy).2, inv_div]

/-- Finite sums. -/
theorem sum_apply_mem {ι : Type*} {u : Finset ι} {F : ι → K → K}
    (h : ∀ i ∈ u, F i ∈ rationalFunctions S) : (fun y => ∑ i ∈ u, F i y) ∈ rationalFunctions S := by
  simpa only [← Finset.sum_apply] using sum_mem h

/-- Finite products. -/
theorem prod_apply_mem {ι : Type*} {u : Finset ι} {F : ι → K → K}
    (h : ∀ i ∈ u, F i ∈ rationalFunctions S) : (fun y => ∏ i ∈ u, F i y) ∈ rationalFunctions S := by
  simpa only [← Finset.prod_apply] using prod_mem h

/-- A vertex, where no flag is zero and no two flags cancel. -/
theorem markedVertexContribution_mem [Algebra ℚ K] (g : ℕ) (w : Fin 3 → K) {m : ℕ}
    {z : Fin m → K → K} (hz : ∀ j, z j ∈ rationalFunctions S) (h0 : ∀ j, ∀ y ∈ S, z j y ≠ 0)
    (h2 : m = 2 → ∀ y ∈ S, ∑ j, z j y ≠ 0) (c : Multiset ℕ) :
    (fun y => markedVertexContribution g w (fun j => z j y) c) ∈ rationalFunctions S := by
  have hi : ∀ j k, (fun y => (z j y ^ k)⁻¹) ∈ rationalFunctions S := fun j k =>
    inv_mem (pow_mem (hz j) k) fun y hy => pow_ne_zero k (h0 j y hy)
  simp only [markedVertexContribution]
  split_ifs with h1 h3
  · simp only [vertexContribution, div_eq_mul_inv]
    refine mul_mem (prod_apply_mem fun j _ => hz j) ?_
    split_ifs with h4 h5
    · exact const_mem _
    · obtain ⟨-, rfl⟩ := h5
      refine mul_mem (mul_mem (const_mem _) (prod_apply_mem fun j _ => hi j 2))
        (inv_mem (sum_apply_mem fun j _ => mul_mem (const_mem _) ?_) fun y hy => ?_)
      · simpa using hi j 1
      · have := h2 rfl y hy
        rw [Fin.sum_univ_two] at this ⊢
        rw [Nat.cast_one, one_mul, one_mul, inv_add_inv (h0 0 y hy) (h0 1 y hy)]
        exact div_ne_zero this (mul_ne_zero (h0 0 y hy) (h0 1 y hy))
    · exact mul_mem (const_mem _) (sum_apply_mem fun k _ => mul_mem (prod_apply_mem fun j _ =>
        mul_mem (const_mem _) (hi j _)) (const_mem _))
  · exact prod_apply_mem fun j _ => pow_mem (neg_mem (hz j)) _
  · simp only [inv_pow]
    exact mul_mem (const_mem _) (sum_apply_mem fun k _ => mul_mem (prod_apply_mem fun j _ => hi j _)
      (const_mem _))

end rationalFunctions

end FurtherNotions.TorusKnotBrane
