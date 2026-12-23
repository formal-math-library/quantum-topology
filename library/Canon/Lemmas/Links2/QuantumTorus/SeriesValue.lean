/-
Values of power series with a functional equation in topological rings.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Values of power series in topological rings

The quantum dilogarithm is a power series with `Ψ (p² x) = (1 + p x) Ψ x`.  This file applies the
functional equation to its values at elements of a topological ring, which need not be commutative.

## Main results

* `Published2.QuantumTorus.hasSum_rescale`: the functional equation, applied `r` times.
-/

namespace Published2.QuantumTorus

open PowerSeries

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalRing A]

/-- If the power series `f` has the value `s` at `z`, then `(1 + c x) f` has the value
`(1 + c z) s`. -/
theorem hasSum_one_add_mul {f : PowerSeries R} {z s : A} (c : R)
    (hs : HasSum (fun n => coeff n f • z ^ n) s) :
    HasSum (fun n => coeff n ((1 + c • X) * f) • z ^ n) ((1 + c • z) * s) := by
  have h1 : HasSum (fun n => coeff n (c • (X * f)) • z ^ n) (c • z * s) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [coeff_succ_X_mul, pow_succ', mul_smul, smul_mul_assoc, mul_smul_comm, smul_comm c]
      using hs.mul_left (c • z)
  simpa [add_mul, add_smul] using hs.add h1

/-- The functional equation `Ψ (p² x) = (1 + p x) Ψ x`, applied `r` times, for the value at `z`. -/
theorem hasSum_rescale {p : R} {f : PowerSeries R} (hf : rescale (p ^ 2) f = (1 + p • X) * f)
    {z s : A} (hs : HasSum (fun n => coeff n f • z ^ n) s) (r : ℕ) :
    HasSum (fun n => (p ^ (2 * r)) ^ n • coeff n f • z ^ n)
      (((List.range r).map fun k : ℕ => 1 + p ^ (2 * k + 1) • z).prod * s) := by
  suffices h : HasSum (fun n => coeff n (rescale (p ^ (2 * r)) f) • z ^ n)
      (((List.range r).map fun k : ℕ => 1 + p ^ (2 * k + 1) • z).prod * s) by
    simpa only [coeff_rescale, mul_smul] using h
  induction r with
  | zero => simpa using hs
  | succ r ih =>
    have h1 : rescale (p ^ (2 * (r + 1))) f =
        (1 + p ^ (2 * r + 1) • X) * rescale (p ^ (2 * r)) f := by
      rw [mul_add, mul_one, pow_add, mul_comm (p ^ (2 * r)), ← rescale_rescale, hf, map_mul]
      congr 1
      ext n
      rw [coeff_rescale]
      rcases n with - | - | n <;> simp [coeff_X, coeff_one, pow_succ, -coeff_zero_eq_constantCoeff]
    have h2 : Commute (1 + p ^ (2 * r + 1) • z)
        ((List.range r).map fun k : ℕ => 1 + p ^ (2 * k + 1) • z).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      exact (Commute.one_left _).add_left (((Commute.one_right _).add_right
        ((Commute.refl z).smul_right _)).smul_left _)
    rw [h1, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← h2.eq, mul_assoc]
    exact hasSum_one_add_mul _ ih

end Published2.QuantumTorus
