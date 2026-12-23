/-
The terms in the derivative of a sum over covers with marked points at both ends.
-/
import Canon.Lemmas.GromovWitten.AnyLift.AmplitudeFlow
import Canon.Lemmas.GromovWitten.AnyLift.TwoSided

/-!
# The flow at one fixed point and at both

If one weight `c` at a fixed point moves with speed one, the derivative of an amplitude is a linear
combination of amplitudes with other marked points, up to a multiple of the amplitude.  These terms
are linear in the amplitude, so the sums over covers with marked points at both fixed points have
them as well.

## Main definitions

* `GromovWitten.AnyLift.chernFlow`: the terms at one fixed point.
* `GromovWitten.AnyLift.twoSidedFlow`: those of the sum over covers.
* `GromovWitten.AnyLift.legScalar`: the multiple of an amplitude, from its flags.

## Main results

* `GromovWitten.AnyLift.amplitudeFlow_eq_chernFlow`: the derivative of an amplitude.
-/

noncomputable section

open Finset GraphSum SymmetricFunction TopologicalVertex TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The terms of the derivative in the weight `c` at a fixed point, where the weights have the
product `W`, of a function `F` of the marked points `k` there: the Chern characters up to `N` and
the power of the weights. -/
def chernFlow (c W : K) (N : ℕ) (F : Multiset ℕ → LaurentSeries K) (k : Multiset ℕ) :
    LaurentSeries K :=
  ∑ p ∈ range N, HahnSeries.C (algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
      c⁻¹ ^ (2 * p + 2)) *
      (HahnSeries.single (-1) W⁻¹ * F ((2 * p + 2) ::ₘ k) -
        (k.map fun j => F ((j + (2 * p + 1)) ::ₘ k.erase j)).sum -
        HahnSeries.C (2 * W)⁻¹ *
          ∑ i ∈ range (2 * p + 1), (-1) ^ i * F (i ::ₘ (2 * p - i) ::ₘ k)) +
    HahnSeries.C c⁻¹ * (HahnSeries.single (-1) (2 * W)⁻¹ * F (1 ::ₘ k) +
      HahnSeries.C ((k.card : K) / 2) * F k)

/-- The terms of the derivative in `b` of the sum over covers of degree `d` with the marked points
`k` and `k'` at the two fixed points. -/
def twoSidedFlow (a b : K) (d N : ℕ) (k k' : Multiset ℕ) : LaurentSeries K :=
  chernFlow b (a * b) N (fun l => twoSidedSum a b d l k') k +
    chernFlow (b + 1) (-((a + 1) * (b + 1))) N (fun l => twoSidedSum a b d k l) k'

/-- The terms are linear in the function. -/
theorem chernFlow_mul_add (c W : K) (N : ℕ) (x : LaurentSeries K)
    (F G : Multiset ℕ → LaurentSeries K) (k : Multiset ℕ) :
    chernFlow c W N (fun l => x * F l + G l) k = x * chernFlow c W N F k + chernFlow c W N G k := by
  simp only [chernFlow]
  rw [mul_add x, mul_sum, add_add_add_comm, ← sum_add_distrib]
  refine congrArg₂ _ (sum_congr rfl fun p _ => ?_) (by ring)
  simp only [mul_add, sum_add_distrib, Multiset.sum_map_add, Multiset.sum_map_mul_left,
    mul_left_comm _ x, ← mul_sum]
  ring

/-- The terms of a linear combination. -/
theorem chernFlow_sum {ι : Type*} (s : Finset ι) (c W : K) (N : ℕ) (x : ι → LaurentSeries K)
    (F : ι → Multiset ℕ → LaurentSeries K) (k : Multiset ℕ) :
    chernFlow c W N (fun l => ∑ i ∈ s, x i * F i l) k = ∑ i ∈ s, x i * chernFlow c W N (F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernFlow]
  | insert i s hi ih =>
    rw [sum_insert hi, ← ih, ← chernFlow_mul_add]
    simp only [sum_insert hi]

/-- The multiple of an amplitude with the flags `L` in its derivative in the weight `w 2`. -/
def legScalar (w : Fin 3 → K) (N : ℕ) (L : Multiset (Fin 3 × ℕ)) : K :=
  L.card / 2 * (w 2)⁻¹ - ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
    (w 2)⁻¹ ^ (2 * p + 2) * (L.map fun y => flagParameter w y ^ (2 * p + 1)).sum

/-- **The derivative of an amplitude** in the weight `w 2`. -/
theorem amplitudeFlow_eq_chernFlow {D : Derivation ℚ K K} {w : Fin 3 → K} (h0 : D (w 0) = 0)
    (h1 : D (w 1) = 0) (h2 : D (w 2) = 1) (N : ℕ) (L : Multiset (Fin 3 × ℕ)) (k : Multiset ℕ) :
    amplitudeFlow D w N (L.map .inl + k.map .inr) =
      chernFlow (w 2) (∏ i, w i) N (markedAmplitude w L) k +
        HahnSeries.C (legScalar w N L) * markedAmplitude w L k := by
  have h (n : ℕ) : ∑ i, D (w i) / w i ^ n = (w 2)⁻¹ ^ n := by
    rw [Fin.sum_univ_three, h0, h1, h2, zero_div, zero_div, zero_add, zero_add, one_div, inv_pow]
  have h' : ∑ i, D (w i) / w i = (w 2)⁻¹ := by simpa using h 1
  have e (x y z u : LaurentSeries K) : x + y + (z - u) = x - u + (y + z) := by ring
  rw [amplitudeFlow_map, chernFlow, legScalar, h', map_sub, map_sum, sub_mul, sum_mul, e,
    ← sum_sub_distrib]
  refine congrArg₂ _ (sum_congr rfl fun p _ => ?_) ?_
  · rw [h, map_mul HahnSeries.C (_ * _) (Multiset.sum _)]
    ring
  · rw [Nat.cast_add, add_div, map_add, map_mul]
    ring

end GromovWitten.AnyLift
