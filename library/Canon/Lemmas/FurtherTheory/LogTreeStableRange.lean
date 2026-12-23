/-
The two logarithms of the tree part agree below twice the first degree that is not zero.
-/
import Canon.Lemmas.FurtherTheory.LogTreeChange

/-!
# The stable range of the logarithm of the tree part

If the terms of an element of a graded completion vanish modulo an ideal below the degree `k`,
then products of two of its terms of positive degree have degree at least `2k`, so modulo the ideal
its logarithm is the element itself in all degrees below `2k`, whatever the product.

* `FurtherTheory.LogTree.component_log_sub_mem_of_lt_two_mul`: the algebra.
* `FurtherTheory.LogTree.symmEquiv_component_log_sub_mem_of_lt_two_mul`: in the degrees below `2k`
  the logarithm for disjoint union of `χ⁻¹ G` is `χ⁻¹` of the logarithm for stacking, modulo the
  diagrams with a cycle.
-/

namespace FurtherTheory

namespace LogTree

open GradedCompletion

section Algebra

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜] {N : Submodule R A}

omit [Algebra ℚ R] in
/-- If the terms of `x` below the degree `k` lie in the ideal `N`, so do the terms below `2k` of
its powers with exponent at least `2`. -/
theorem component_pow_mem_of_lt_two_mul (hl : ∀ y, ∀ x ∈ N, y * x ∈ N)
    (hr : ∀ y, ∀ x ∈ N, x * y ∈ N) {x : GradedCompletion 𝒜} {k : ℕ}
    (hx : ∀ n < k, component 𝒜 n x ∈ N) {d : ℕ} (hd : d < 2 * k) (j : ℕ) :
    component 𝒜 d (x ^ (j + 2)) ∈ N := by
  have hlow : ∀ i, ∀ p < k, component 𝒜 p (x ^ (i + 1)) ∈ N := by
    intro i
    induction i with
    | zero => intro p hp; rw [pow_one]; exact hx p hp
    | succ i ih =>
      intro p hp
      rw [pow_succ, component_mul]
      refine Submodule.sum_mem _ fun q hq => hl _ _ (hx _ ?_)
      have := Finset.mem_antidiagonal.mp hq
      omega
  rw [pow_succ, component_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp' : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  by_cases h2 : p.2 < k
  · exact hl _ _ (hx _ h2)
  · exact hr _ _ (hlow j p.1 (by omega))

/-- **The stable range of the logarithm.** If the terms of `g` in the degrees `0 < n < k` lie in
the ideal `N`, then the logarithm agrees with `g` modulo `N` in all degrees `0 < d < 2k`. -/
theorem component_log_sub_mem_of_lt_two_mul (hl : ∀ y, ∀ x ∈ N, y * x ∈ N)
    (hr : ∀ y, ∀ x ∈ N, x * y ∈ N) {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) {k : ℕ}
    (h : ∀ n, 0 < n → n < k → component 𝒜 n g ∈ N) {d : ℕ} (hd0 : 0 < d) (hd : d < 2 * k) :
    component 𝒜 d (log g) - component 𝒜 d g ∈ N := by
  have hx : ∀ i < k, component 𝒜 i (g - 1) ∈ N := fun i hi => by
    rw [component_sub_one hg]
    split_ifs with h0
    · exact Submodule.zero_mem _
    · exact h i (Nat.pos_of_ne_zero h0) hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  rw [component_log, Finset.sum_range_succ']
  have h1 : algebraMap ℚ R ((-1) ^ 0 / ((0 : ℕ) + 1)) •
      component 𝒜 (d + 1) ((g - 1) ^ (0 + 1)) = component 𝒜 (d + 1) g := by
    rw [pow_zero, Nat.cast_zero, zero_add, div_one, map_one, one_smul, pow_one,
      component_sub_one hg, if_neg (Nat.succ_ne_zero d)]
  rw [h1, add_sub_cancel_right]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (component_pow_mem_of_lt_two_mul hl hr hx hd j)

end Algebra

open Jacobi Kontsevich

variable {m : ℕ}

/-- **The two logarithms agree below twice the first degree that is not zero.** Let the terms of a
series `G` on strands of degree `0 < n < k` be combinations of diagrams with a cycle, and let the
series `z` of `B(m)` represent `χ⁻¹ G` modulo cycles. Then in every degree `0 < d < 2k` the term of
the logarithm of `z` for disjoint union represents that of `χ⁻¹ (log G)`. -/
theorem symmEquiv_component_log_sub_mem_of_lt_two_mul
    {G : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval))}
    (hG : component _ 0 G = 1) {k : ℕ}
    (hlow : ∀ n, 0 < n → n < k → component _ n G ∈ TangleSpace.cyclePart ℂ _)
    {z : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hz0 : component _ 0 z = 1)
    (hz : ∀ n, symmEquiv m (component _ n z) - component _ n G ∈ TangleSpace.cyclePart ℂ _)
    {d : ℕ} (hd0 : 0 < d) (hd : d < 2 * k) :
    symmEquiv m (component _ d (log z)) - component _ d (log G) ∈ TangleSpace.cyclePart ℂ _ := by
  have h1 := component_log_sub_mem_of_lt_two_mul (fun y _ hx => mul_mem_cyclePart y hx)
    (fun y _ hx => cyclePart_mul_mem hx y) hG hlow hd0 hd
  have h2 := symmEquiv_mem_cyclePart_iff.2 <| component_log_sub_mem_of_lt_two_mul
    colour_mul_mem_cyclePart colour_mem_cyclePart_mul hz0 (fun n hn0 hn => by
      rw [← symmEquiv_mem_cyclePart_iff]
      simpa using Submodule.add_mem _ (hz n) (hlow n hn0 hn)) hd0 hd
  have e := Submodule.sub_mem _ (Submodule.add_mem _ h2 (hz d)) h1
  rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at e

end LogTree

end FurtherTheory
