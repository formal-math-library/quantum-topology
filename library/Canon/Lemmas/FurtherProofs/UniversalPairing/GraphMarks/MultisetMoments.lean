/-
Signed measures on multisets with vanishing moments.
-/
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Moments of multisets

Let finitely many multisets have weights, and for every real function `u` let the moments of all
orders of the sums of `u` over these multisets vanish.  Then the weighted sum of any function of the
multisets vanishes.

## Main results

* `UniversalPairing.sum_mul_eq_zero_of_moments`
-/

open Function Polynomial

namespace UniversalPairing

variable {Ω T : Type*}

/-- Finitely many multisets are told apart by the sums of one real function. -/
theorem exists_sum_map_injective [Finite Ω] (N : Ω → Multiset T) :
    ∃ u : T → ℝ, ∀ ω ω', ((N ω).map u).sum = ((N ω').map u).sum → N ω = N ω' := by
  classical
  let v : Multiset T → T →₀ ℝ := fun M => (M.map fun t => Finsupp.single t 1).sum
  have hv : ∀ M t, v M t = M.count t := fun M t => by
    induction M using Multiset.induction_on with
    | empty => simp [v]
    | cons s M ih =>
      have h : v (s ::ₘ M) = Finsupp.single s 1 + v M := by simp [v]
      rw [h, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
      by_cases hs : s = t
      · rw [if_pos hs, if_pos hs.symm]
        push_cast
        ring
      · rw [if_neg hs, if_neg fun e => hs e.symm, zero_add, add_zero]
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : {p : Ω × Ω // N p.1 ≠ N p.2} => v (N p.1.1) - v (N p.1.2)) fun p h =>
      p.2 (Multiset.ext.2 fun t => by
        have h' := DFunLike.congr_fun (sub_eq_zero.1 h) t
        rw [hv, hv] at h'
        exact_mod_cast h')
  have hsum : ∀ M, f (v M) = (M.map fun t => f (Finsupp.single t 1)).sum := fun M => by
    rw [map_multiset_sum, Multiset.map_map]
    rfl
  refine ⟨fun t => f (Finsupp.single t 1), fun ω ω' h => by_contra fun hne => hf ⟨(ω, ω'), hne⟩ ?_⟩
  rw [map_sub, hsum, hsum, h, sub_self]

/-- **Signed measures on multisets.**  If all moments of all sums over the multisets vanish, then so
does the integral of every function. -/
theorem sum_mul_eq_zero_of_moments [Fintype Ω] (w : Ω → ℝ) (N : Ω → Multiset T)
    (h : ∀ (u : T → ℝ) (d : ℕ), ∑ ω, w ω * ((N ω).map u).sum ^ d = 0) (F : Multiset T → ℝ) :
    ∑ ω, w ω * F (N ω) = 0 := by
  classical
  obtain ⟨u, hu⟩ := exists_sum_map_injective N
  let s : Ω → ℝ := fun ω => ((N ω).map u).sum
  have hF : FactorsThrough (F ∘ N) s := fun ω ω' hs => congrArg F (hu ω ω' hs)
  let p : ℝ[X] := Lagrange.interpolate (Finset.univ.image s) id (extend s (F ∘ N) 0)
  have hp : ∀ ω, p.eval (s ω) = F (N ω) := fun ω =>
    (Lagrange.eval_interpolate_at_node (v := id) _ injective_id.injOn
      (Finset.mem_image_of_mem s (Finset.mem_univ ω))).trans (hF.extend_apply 0 ω)
  simp only [← hp, eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h' := congrArg (p.coeff i * ·) (h u i)
  simp only [Finset.mul_sum, mul_zero] at h'
  exact (Finset.sum_congr rfl fun ω _ => by ring).trans h'

end UniversalPairing
