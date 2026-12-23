/-
Coefficients of triangle maps with a cycle in one corner.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Coefficients with a cycle in one corner

Let `c x q v n` be the counts of the triangles between corners `x`, `q`, `v` of multiplicity `n`
and let them obey the Leibniz rule with the differentials of the three pairs.  Against a cycle `θ`
on the pairs `[q, k]`, `k ≤ 0`, of the middle corner the sums `∑ θ(q, k) c x q v (n + k)` are the
coefficients of a chain map.

## Main definitions

* `FloerTheory.TriangleEdges.cornerSum`: the coefficients.

## Main results

* `FloerTheory.TriangleEdges.sum_corner_eq_zero`: the term of the middle differential vanishes.
* `FloerTheory.TriangleEdges.convolve_cornerSum`: the chain map identity.
* `FloerTheory.TriangleEdges.convolve_subtype`: convolutions over a set of middle generators.
-/

open FloerAnalysis

noncomputable section

namespace FloerTheory.TriangleEdges

variable {R : Type*} [CommRing R] {A B C : Type*}

/-- The counts of `c` against the chain `θ` in the middle corner. -/
def cornerSum (c : A → B → C → ℤ → R) (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) (x : A) (v : C) (n : ℤ) :
    R :=
  θ.sum fun q r => r * c x q.1 v (n + (q.2 : ℤ))

variable {c : A → B → C → ℤ → R} (hc : ∀ x q v n, n < 0 → c x q v n = 0)

include hc in
/-- The sums vanish for negative multiplicities. -/
theorem cornerSum_of_neg (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) (x : A) (v : C) {n : ℤ} (hn : n < 0) :
    cornerSum c θ x v n = 0 := by
  refine Finset.sum_eq_zero fun q _ => ?_
  have hq : (q.2 : ℤ) ≤ 0 := q.2.2
  simp only [hc x q.1 v _ (by omega : n + (q.2 : ℤ) < 0), mul_zero]

variable [Finite B] (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R)

/-- **Against a cycle the middle differential contributes nothing.** -/
theorem sum_corner_eq_zero {d : B → B → ℤ → R} (hd : ∀ q q' n, n < 0 → d q q' n = 0)
    (hθ : ∀ q' (l : ℤ), l ≤ 0 → θ.sum (fun q r => r * d q.1 q' ((q.2 : ℤ) - l)) = 0)
    (x : A) (v : C) (n : ℤ) :
    θ.sum (fun q r => r * FlavourLevels.convolve d (fun q' v => c x q' v) q.1 v
      (n + (q.2 : ℤ))) = 0 := by
  have := Fintype.ofFinite B
  have key : ∀ q : B × ↥(Set.Iic (0 : ℤ)),
      FlavourLevels.convolve d (fun q' v => c x q' v) q.1 v (n + (q.2 : ℤ)) =
        ∑ q' : B, ∑ l ∈ Finset.Icc (-n) 0, d q.1 q' ((q.2 : ℤ) - l) * c x q' v (n + l) := by
    intro q
    have hq : (q.2 : ℤ) ≤ 0 := q.2.2
    rw [FlavourLevels.convolve, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [← Finset.sum_filter_of_ne (s := Finset.Icc (-n) 0) (p := fun l => l ≤ (q.2 : ℤ))
      fun l _ hl => not_lt.1 fun h => hl (by rw [hd _ _ _ (sub_neg.2 h), zero_mul])]
    refine Finset.sum_nbij' (fun j => (q.2 : ℤ) - j) (fun l => (q.2 : ℤ) - l) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
      omega
    · intro l hl
      simp only [Finset.mem_Icc, Finset.mem_filter] at hl ⊢
      omega
    · intro j _
      simp
    · intro l _
      simp
    · intro j _
      congr 2
      · ring
      · ring
  rw [Finsupp.sum, Finset.sum_congr rfl fun q _ => by rw [key q, Finset.mul_sum]]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun q' _ => ?_]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun l hl => ?_]
  have h := congrArg (· * c x q' v (n + l)) (hθ q' l (Finset.mem_Icc.1 hl).2)
  simpa only [Finsupp.sum, Finset.sum_mul, zero_mul, mul_assoc] using h

variable {dab : A → A → ℤ → R} {dbc : B → B → ℤ → R} {dac : C → C → ℤ → R}

include hc in
/-- **The sums against a cycle intertwine the differentials of the outer pairs.** -/
theorem convolve_cornerSum [Finite A] [Finite C] (hbc : ∀ q q' n, n < 0 → dbc q q' n = 0)
    (hθ : ∀ q' (l : ℤ), l ≤ 0 → θ.sum (fun q r => r * dbc q.1 q' ((q.2 : ℤ) - l)) = 0)
    (h : ∀ x v, ∀ q ∈ θ.support, ∀ m,
      FlavourLevels.convolve dab (fun x' v => c x' q.1 v) x v m +
          FlavourLevels.convolve dbc (fun q' v => c x q' v) q.1 v m =
        FlavourLevels.convolve (fun x v' => c x q.1 v') dac x v m) :
    FlavourLevels.convolve dab (cornerSum c θ) = FlavourLevels.convolve (cornerSum c θ) dac := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite C
  funext x v n
  have h1 : FlavourLevels.convolve dab (cornerSum c θ) x v n = θ.sum fun q r =>
      r * FlavourLevels.convolve dab (fun x' v => c x' q.1 v) x v (n + (q.2 : ℤ)) := by
    simp only [FlavourLevels.convolve, cornerSum, Finsupp.sum, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := θ.support)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : (q.2 : ℤ) ≤ 0 := q.2.2
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hj' => ?_).symm.trans
      (Finset.sum_congr rfl fun j _ => ?_)
    · simp only [Finset.mem_Icc] at hj hj'
      rw [hc x' q.1 v _ (by omega), mul_zero, mul_zero]
    · rw [show n + (q.2 : ℤ) - j = n - j + (q.2 : ℤ) by ring]
      ring
  have h2 : FlavourLevels.convolve (cornerSum c θ) dac x v n = θ.sum fun q r =>
      r * FlavourLevels.convolve (fun x v' => c x q.1 v') dac x v (n + (q.2 : ℤ)) := by
    simp only [FlavourLevels.convolve, cornerSum, Finsupp.sum, finsum_eq_sum_of_fintype,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := θ.support)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : (q.2 : ℤ) ≤ 0 := q.2.2
    rw [← Finset.sum_filter_of_ne (s := Finset.Icc 0 n) (p := fun j => 0 ≤ j + (q.2 : ℤ))
      fun j _ hj => not_lt.1 fun h => hj (by rw [hc x q.1 v' _ h]; simp)]
    refine Finset.sum_nbij' (fun j => j + (q.2 : ℤ)) (fun i => i - (q.2 : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_filter] at hi ⊢
      omega
    · intro j _
      simp
    · intro i _
      simp
    · intro j _
      rw [show n + (q.2 : ℤ) - (j + (q.2 : ℤ)) = n - j by ring]
      ring
  rw [h1, h2, ← add_zero (θ.sum _), ← sum_corner_eq_zero (c := c) θ hbc hθ x v n, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun q hq => by rw [← mul_add, h x v q hq]

omit [Finite B] in
/-- A convolution over all middle generators is one over a set of them, off which one of the
factors vanishes. -/
theorem convolve_subtype {G : Set B} {a : A → B → ℤ → R} {b : B → C → ℤ → R} (x : A) (v : C)
    (hG : ∀ q ∉ G, (∀ k, a x q k = 0) ∨ ∀ k, b q v k = 0) (n : ℤ) :
    FlavourLevels.convolve a b x v n =
      FlavourLevels.convolve (fun x (q : G) => a x q) (fun (q : G) v => b q v) x v n := by
  have e := finsum_set_coe_eq_finsum_mem
    (f := fun q => ∑ k ∈ Finset.Icc 0 n, a x q k * b q v (n - k)) G
  rw [finsum_mem_def] at e
  refine (finsum_congr fun q => ?_).trans e.symm
  by_cases hq : q ∈ G
  · rw [Set.indicator_of_mem hq]
  · rw [Set.indicator_of_notMem hq]
    exact Finset.sum_eq_zero fun k _ => by
      rcases hG q hq with h | h <;> rw [h] <;> simp only [zero_mul, mul_zero]

end FloerTheory.TriangleEdges

end
