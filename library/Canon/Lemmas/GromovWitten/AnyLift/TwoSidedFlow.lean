/-
The derivative of a sum over covers with marked points at both ends.
-/
import Canon.Lemmas.GromovWitten.AnyLift.CoverDerivative
import Canon.Lemmas.GromovWitten.AnyLift.VertexFlow
import Canon.Lemmas.GromovWitten.AnyLift.WeightRing

/-!
# The flow of the sums over covers

The sums over covers with marked points at both fixed points change with the weight `b` of the torus
by an equation between these sums.  The vertices at the two ends and the edges between them give
multiples of the sum as well.  Those of the ends and of the edges cancel, up to one that depends on
the degree alone and a high power of `b⁻¹`.

## Main results

* `GromovWitten.AnyLift.coeff_coeffDerivation_twoSidedSum`: the derivative, with all multiples.
* `GromovWitten.AnyLift.exists_coeff_coeffDerivation_twoSidedSum`: **the flow.**
-/

noncomputable section

open Finset GraphSum SymmetricFunction SplitProduct TopologicalVertex
open TopologicalVertex.Continuation TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- An amplitude has no power of `x` before `x⁻ᵐ` for `m` flags and marked points. -/
theorem coeff_markedAmplitude_eq_zero (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) (k : Multiset ℕ)
    {n : ℤ} (hn : n < -(L.card + k.card)) : (markedAmplitude w L k).coeff n = 0 :=
  coeff_gatheringSum_eq_zero (markedSeries_zero w) (fun S _ => coeff_markedSeries_eq_zero w S) _
    (by simpa using hn)

/-- The terms without flags and marked points. -/
theorem vertexFlow_zero {D : Derivation ℚ K K} {w : Fin 3 → K} (h0 : D (w 0) = 0)
    (h1 : D (w 1) = 0) (h2 : D (w 2) = 1) (N : ℕ) :
    vertexFlow D w N 0 = chernFlow (w 2) (∏ i, w i) N (markedAmplitude w 0) 0 := by
  have h := splitMul_vertexFlow D w N 0
  have h' := amplitudeFlow_eq_chernFlow h0 h1 h2 N 0 0
  rw [splitMul_zero, gatheringSum_zero, mul_one] at h
  rw [Multiset.map_zero, Multiset.map_zero, add_zero] at h'
  rw [h, h']
  simp [legScalar]

/-- The derivative of an amplitude with flags on the first axis, up to a power of `x`. -/
theorem coeff_coeffDerivation_markedAmplitude_sub {D : Derivation ℚ K K} {w : Fin 3 → K}
    (hw : ∀ i, w i ≠ 0) (h0 : D (w 0) = 0) (h1 : D (w 1) = 0) (h2 : D (w 2) = 1) {N : ℕ}
    {L : Multiset (Fin 3 × ℕ)} (hL : ∀ y ∈ L, y.1 = 0 ∧ 0 < y.2) {k : Multiset ℕ} {n : ℤ}
    (hn : n < N - 1 - (L.card + k.card)) :
    (coeffDerivation D (markedAmplitude w L k) -
      (chernFlow (w 2) (∏ i, w i) N (markedAmplitude w L) k + (HahnSeries.C (legScalar w N L) -
        chernFlow (w 2) (∏ i, w i) N (markedAmplitude w 0) 0) * markedAmplitude w L k)).coeff n =
      0 := by
  have h : ∀ M ≤ L.map .inl + k.map .inr, M ≠ 0 → ∀ i ≤ (N - 2 : ℤ),
      (coeffDerivation D (markedSeries w M)).coeff i = (vertexFlow D w N M).coeff i :=
    fun M hM hM0 i hi => coeff_coeffDerivation_markedSeries_of_fst_eq_zero hw h0 hM0
      (fun y hy => hL y (by simpa using Multiset.mem_of_le hM hy)) (by omega)
  rw [HahnSeries.coeff_sub, coeff_coeffDerivation_markedAmplitude h (by omega),
    amplitudeFlow_eq_chernFlow h0 h1 h2, vertexFlow_zero h0 h1 h2, sub_eq_zero]
  congr 1
  ring

/-- The sum over covers of degree zero. -/
theorem twoSidedSum_zero (a b : K) (k k' : Multiset ℕ) :
    twoSidedSum a b 0 k k' = markedAmplitude ![1, a, b] 0 k *
      markedAmplitude ![-1, a + 1, b + 1] 0 k' := by
  rw [twoSidedSum, sum_eq_single_of_mem 0 (mem_cycleTypes.2 (map_zero _)) fun μ hμ h => (h ?_).elim]
  · simp [coverWeight, coverFlags, cycleParts]
  · have h0 := (mem_finsupp_iff.1 (mem_filter.1 hμ).1).1
    rwa [range_zero, subset_empty, Finsupp.support_eq_empty] at h0

/-- A cycle type of degree `d` has at most `d` covers. -/
theorem card_coverFlags_le {d : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ cycleTypes d) :
    (coverFlags μ).card ≤ d := by
  rw [← mem_cycleTypes.1 hμ, Finsupp.weight_apply, coverFlags, cycleParts, Multiset.card_map,
    Multiset.card_map, Finsupp.card_toMultiset]
  exact sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ j.succ_pos

variable {D : Derivation ℚ K K} {a b : K} {d : ℕ} {k k' : Multiset ℕ}

/-- **The derivative of the sum over covers** in `b` up to a power of `x`: `twoSidedFlow`, the terms
without covers and marked points, and the multiples from the covers and their flags. -/
theorem coeff_coeffDerivation_twoSidedSum (ha : D a = 0) (hb : D b = 1) (ha0 : a ≠ 0)
    (ha1 : a + 1 ≠ 0) (hb0 : b ≠ 0) (hb1 : b + 1 ≠ 0) {N : ℕ} {n : ℤ}
    (hn : n + (2 * d + k.card + k'.card + 2) ≤ N) :
    (coeffDerivation D (twoSidedSum a b d k k')).coeff n =
      (twoSidedFlow a b d N k k' - twoSidedFlow a b 0 N 0 0 * twoSidedSum a b d k k' +
        ∑ μ ∈ cycleTypes d, HahnSeries.C (D (coverWeight a b μ) +
          (legScalar ![1, a, b] N (coverFlags μ) +
            legScalar ![-1, a + 1, b + 1] N (coverFlags μ)) * coverWeight a b μ) *
          (markedAmplitude ![1, a, b] (coverFlags μ) k *
            markedAmplitude ![-1, a + 1, b + 1] (coverFlags μ) k')).coeff n := by
  set w : Fin 3 → K := ![1, a, b] with hw
  set w' : Fin 3 → K := ![-1, a + 1, b + 1] with hw'
  have hw0 : ∀ i, w i ≠ 0 := by
    simpa [hw, Fin.forall_fin_succ] using ⟨ha0, hb0⟩
  have hw0' : ∀ i, w' i ≠ 0 := by
    simpa [hw', Fin.forall_fin_succ] using ⟨ha1, hb1⟩
  have h0' : D (w' 0) = 0 := by simp [hw']
  have h1' : D (w' 1) = 0 := by simp [hw', ha]
  have h2' : D (w' 2) = 1 := by simp [hw', hb]
  have hp : ∏ i, w i = a * b := by simp [hw, Fin.prod_univ_three]
  have hp' : ∏ i, w' i = -((a + 1) * (b + 1)) := by
    rw [Fin.prod_univ_three]
    exact (congrArg (· * (b + 1)) (neg_one_mul _)).trans (neg_mul _ _)
  have e1 (l : Multiset ℕ) : twoSidedSum a b d l k' = ∑ μ ∈ cycleTypes d,
      HahnSeries.C (coverWeight a b μ) * markedAmplitude w' (coverFlags μ) k' *
        markedAmplitude w (coverFlags μ) l := sum_congr rfl fun μ _ => by ring
  have e2 (l : Multiset ℕ) : twoSidedSum a b d k l = ∑ μ ∈ cycleTypes d,
      HahnSeries.C (coverWeight a b μ) * markedAmplitude w (coverFlags μ) k *
        markedAmplitude w' (coverFlags μ) l := sum_congr rfl fun μ _ => by ring
  have e3 : twoSidedFlow a b 0 N 0 0 = chernFlow (w 2) (∏ i, w i) N (markedAmplitude w 0) 0 +
      chernFlow (w' 2) (∏ i, w' i) N (markedAmplitude w' 0) 0 := by
    have h1 (w : Fin 3 → K) : markedAmplitude w 0 0 = 1 := gatheringSum_zero _
    simp only [twoSidedFlow, twoSidedSum_zero, h1, mul_one, one_mul, hp, hp']
    rfl
  rw [← sub_eq_zero, ← HahnSeries.coeff_sub, twoSidedFlow, funext e1, funext e2, chernFlow_sum,
    chernFlow_sum, e3]
  simp only [map_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, HahnSeries.coeff_sum]
  refine sum_eq_zero fun μ hμ => ?_
  have hC (x : K) : coeffDerivation D (HahnSeries.C x) = HahnSeries.C (D x) := by
    ext i
    obtain rfl | hi := eq_or_ne i 0 <;> simp [HahnSeries.coeff_single_of_ne, *]
  have hs (x : LaurentSeries K) : coverWeight a b μ * x.coeff n =
      (HahnSeries.C (coverWeight a b μ) * x).coeff n := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hd := card_coverFlags_le hμ
  have hL : ∀ p ∈ coverFlags μ, p.1 = 0 ∧ 0 < p.2 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact ⟨rfl, pos_of_mem_cycleParts hq⟩
  have hA := coeff_mul_eq_zero_of_lt (n := n)
    (fun i hi => coeff_coeffDerivation_markedAmplitude_sub hw0 D.map_one_eq_zero ha hb (N := N) hL
      (k := k) hi)
    (fun i hi => coeff_markedAmplitude_eq_zero w' (coverFlags μ) k' hi) (by omega)
  have hA' := coeff_mul_eq_zero_of_lt (n := n)
    (fun i hi => coeff_coeffDerivation_markedAmplitude_sub hw0' h0' h1' h2' (N := N) hL
      (k := k') hi)
    (fun i hi => coeff_markedAmplitude_eq_zero w (coverFlags μ) k hi) (by omega)
  have := congrArg₂ (fun x y => coverWeight a b μ * x + coverWeight a b μ * y) hA hA'
  simp only [mul_zero, add_zero] at this
  rw [hs, hs, ← HahnSeries.coeff_add] at this
  refine (congrArg (fun x : LaurentSeries K => x.coeff n) ?_).trans this
  rw [Derivation.leibniz, Derivation.leibniz, hC, ← hp, ← hp']
  simp only [smul_eq_mul, map_add, map_mul]
  change _ - (_ * chernFlow (w 2) _ _ _ _ + _ * chernFlow (w' 2) _ _ _ _ - _ + _) = _
  ring

/-- **The flow of the sum over covers.**  Its derivative in `b` is `twoSidedFlow` and a multiple of
the sum, up to a high power of `b⁻¹` in each coefficient.  The ring `O` contains `b⁻¹` and its power
series that occur. -/
theorem exists_coeff_coeffDerivation_twoSidedSum (ha : D a = 0) (hb : D b = 1) (ha0 : a ≠ 0)
    (ha1 : a + 1 ≠ 0) {O : Subalgebra ℚ K} (hO : b⁻¹ ∈ O) (hO' : a * b⁻¹ ∈ O)
    (h0 : ∀ s : ℚ, b + s ≠ 0) (h1 : ∀ s : ℚ, (1 + s * b⁻¹)⁻¹ ∈ O) (d : ℕ) (k k' : Multiset ℕ)
    (n : ℤ) (r : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ c ∈ O,
      (coeffDerivation D (twoSidedSum a b d k k') - (twoSidedFlow a b d N k k' +
        (HahnSeries.C (d * ∑ i ∈ range (2 * N + 2), (-1) ^ i / (i + 1) * b⁻¹ ^ (i + 1)) -
          twoSidedFlow a b 0 N 0 0) * twoSidedSum a b d k k')).coeff n = c * b⁻¹ ^ r := by
  have hb0 : b ≠ 0 := by simpa using h0 0
  have hr : b ^ r * b⁻¹ ^ r = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb0, one_pow]
  choose M hM using fun μ => exists_pow_mul_coeff_mem hb0 hO hO' μ k k' n
  refine ⟨max (n + (2 * d + k.card + k'.card + 2)).toNat ((cycleTypes d).sup M + r),
    fun N hN => ?_⟩
  have hD := fun μ (hμ : μ ∈ cycleTypes d) => derivation_coverWeight D ha hb hO h0 h1 N hμ
  choose! c hc hD using hD
  set X : (ℕ →₀ ℕ) → LaurentSeries K := fun μ => HahnSeries.C (coverWeight a b μ) *
    (markedAmplitude ![1, a, b] (coverFlags μ) k *
      markedAmplitude ![-1, a + 1, b + 1] (coverFlags μ) k') with hX
  refine ⟨∑ μ ∈ cycleTypes d, c μ * b⁻¹ ^ (2 * N + 3) * (X μ).coeff n * b ^ r,
    sum_mem fun μ hμ => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show M μ + r ≤ 2 * N + 3 by
      have := le_sup (f := M) hμ
      omega)
    convert mul_mem (mul_mem (hc μ hμ) (hM μ)) (pow_mem hO j) using 1
    rw [hj, pow_add, pow_add]
    linear_combination c μ * b⁻¹ ^ M μ * (X μ).coeff n * b⁻¹ ^ j * hr
  · rw [HahnSeries.coeff_sub, coeff_coeffDerivation_twoSidedSum ha hb ha0 ha1 hb0
      (by simpa using h0 1) (N := N) (by omega), ← HahnSeries.coeff_sub, sum_mul]
    have e : ∀ μ ∈ cycleTypes d, c μ * b⁻¹ ^ (2 * N + 3) * (X μ).coeff n * b ^ r * b⁻¹ ^ r =
        (HahnSeries.C (c μ * b⁻¹ ^ (2 * N + 3)) * X μ).coeff n := fun μ _ => by
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc _ _ (b⁻¹ ^ r), hr,
        mul_one]
    rw [sum_congr rfl e, ← HahnSeries.coeff_sum]
    refine congrArg (fun x : LaurentSeries K => x.coeff n) ?_
    rw [sum_congr rfl fun μ hμ => show _ = HahnSeries.C (d * ∑ i ∈ range (2 * N + 2),
        (-1) ^ i / (i + 1) * b⁻¹ ^ (i + 1)) * X μ + HahnSeries.C (c μ * b⁻¹ ^ (2 * N + 3)) * X μ by
      rw [hD μ hμ]
      simp only [hX, map_add, map_sub, map_mul]
      ring, sum_add_distrib, ← mul_sum]
    change _ - _ * twoSidedSum a b d k k' + (_ * twoSidedSum a b d k k' + _) - _ = _
    ring

end GromovWitten.AnyLift
