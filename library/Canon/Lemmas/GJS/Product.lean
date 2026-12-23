/-
The product of the left multiplications by two boxes.
-/
import Canon.Lemmas.GJS.Adjoint

/-!
# The product of two left multiplications

Up to combinations of norm zero, the product of the left multiplications by two boxes of the
same level is the sum of the left multiplications by the terms of their product: the terms of
the two bracketings of a triple product correspond to each other by isotopies.
-/

open scoped ComplexConjugate ComplexOrder

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

omit [∀ k, InvolutiveStar (L k)] in
/-- The left multiplication by a box kills the lists of slices that are not boxes. -/
theorem lmul_wd_of_not (x : List (Slice L)) {w : List (Slice L)} (hw : ¬ IsGJS w) :
    lmul x (WordCalc.wd w : V L) = 0 := by
  rw [lmul, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => lmulTerm_wd_of_not x fun h => hw h.1

/-- A finite sum of combinations of norm zero has norm zero. -/
theorem gram_sum_self_eq_zero (h : Std Φ δ) {ι : Type*} (s : Finset ι) (f : ι → V L)
    (hf : ∀ i ∈ s, gram Φ (f i) (f i) = 0) :
    gram Φ (∑ i ∈ s, f i) (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, gram_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact gram_add_self_eq_zero h (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A linear map whose values on the lists of slices have norm zero has only values of norm
zero. -/
theorem gram_map_self_eq_zero (h : Std Φ δ) (D : V L →ₗ[ℂ] V L)
    (hD : ∀ w : List (Slice L), gram Φ (D (WordCalc.wd w)) (D (WordCalc.wd w)) = 0) (u : V L) :
    gram Φ (D u) (D u) = 0 := by
  induction u using WordCalc.induction_wd with
  | zero => rw [map_zero, gram_zero_left]
  | add f g hf hg =>
    rw [map_add]
    exact gram_add_self_eq_zero h hf hg
  | smul_wd c w => rw [map_smul, gram_smul_left, gram_smul_right, hD, mul_zero, mul_zero]

/-- The exchange of indices between the two bracketings of a triple product is an involution
between the two sets of indices: the terms `(j, i)` of `x (y w)`, where `j` top points of `y`
are joined to `w` and then `i` top points of `x` to the result, and the terms `(i, j)` of
`(x y) w`. -/
theorem assoc_index (dx dy dw : ℕ) :
    ∃ g : ℕ × ℕ → ℕ × ℕ,
      (∀ p, g p = if p.1 + p.2 ≤ dy then (p.2, p.1) else (dy - p.1, p.2 + 2 * p.1 - dy)) ∧
      (∀ p ∈ ((Finset.range (dy + 1)) ×ˢ (Finset.range (dx + 1))).filter
          (fun p => p.1 ≤ dw ∧ p.2 + 2 * p.1 ≤ dy + dw),
        g p ∈ ((Finset.range (dx + 1)) ×ˢ (Finset.range (dw + 1))).filter
          (fun p => p.1 ≤ dy ∧ p.2 + 2 * p.1 ≤ dx + dy) ∧ g (g p) = p) ∧
      (∀ p ∈ ((Finset.range (dx + 1)) ×ˢ (Finset.range (dw + 1))).filter
          (fun p => p.1 ≤ dy ∧ p.2 + 2 * p.1 ≤ dx + dy),
        g p ∈ ((Finset.range (dy + 1)) ×ˢ (Finset.range (dx + 1))).filter
          (fun p => p.1 ≤ dw ∧ p.2 + 2 * p.1 ≤ dy + dw) ∧ g (g p) = p) := by
  refine ⟨fun p => if p.1 + p.2 ≤ dy then (p.2, p.1) else (dy - p.1, p.2 + 2 * p.1 - dy),
    fun p => rfl, ?_, ?_⟩
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    by_cases hle : j + i ≤ dy
    · have h2 : i + j ≤ dy := by omega
      simp only [if_pos hle, if_pos h2]
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, trivial⟩
    · have h2 : ¬ (dy - j + (i + 2 * j - dy) ≤ dy) := by omega
      simp only [if_neg hle, if_neg h2]
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
      exact Prod.ext (by simp only; omega) (by simp only; omega)
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    by_cases hle : i + j ≤ dy
    · have h2 : j + i ≤ dy := by omega
      simp only [if_pos hle, if_pos h2]
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, trivial⟩
    · have h2 : ¬ (dy - i + (j + 2 * i - dy) ≤ dy) := by omega
      simp only [if_neg hle, if_neg h2]
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
      exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- The two bracketings of a triple product of boxes of a common level: the left multiplication
by `x` of the left multiplication by `y` of a box differs from the sum of the left
multiplications by the terms of `x y` by a combination of norm zero. -/
theorem gram_lmul_lmul_wd_sub (h : Std Φ δ) {K : ℕ} {x y w : List (Slice L)} (hx : IsAt K x)
    (hy : IsAt K y) (hw : IsAt K w) :
    gram Φ
      (lmul x (lmul y (WordCalc.wd w)) -
        ∑ i ∈ Finset.range (min (deg x) (deg y) + 1), lmul (mulW i x y) (WordCalc.wd w))
      (lmul x (lmul y (WordCalc.wd w)) -
        ∑ i ∈ Finset.range (min (deg x) (deg y) + 1), lmul (mulW i x y) (WordCalc.wd w)) = 0 := by
  obtain ⟨g, hg, hgA, hgB⟩ := assoc_index (deg x) (deg y) (deg w)
  -- the terms of `x (y w)`
  have e1 : lmul x (lmul y (WordCalc.wd w : V L)) =
      ∑ p ∈ ((Finset.range (deg y + 1)) ×ˢ (Finset.range (deg x + 1))).filter
        (fun p => p.1 ≤ deg w ∧ p.2 + 2 * p.1 ≤ deg y + deg w),
        WordCalc.wd (mulW p.2 x (mulW p.1 y w)) := by
    rw [lmul_wd y ⟨K, hw⟩, map_sum]
    refine Eq.trans ?_ (Finset.sum_finset_product' _ (Finset.range (min (deg y) (deg w) + 1))
      (fun j => Finset.range (min (deg x) (deg y + deg w - 2 * j) + 1)) (fun p => ?_)
      (f := fun j i => (WordCalc.wd (mulW i x (mulW j y w)) : V L))).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjy : j ≤ deg y := by omega
      have hjw : j ≤ deg w := by omega
      rw [lmul_wd x ⟨K, isAt_mulW hy hw hjy hjw⟩, deg_mulW hy hw hjy hjw]
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  -- the terms of `(x y) w`
  have e2 : ∑ i ∈ Finset.range (min (deg x) (deg y) + 1), lmul (mulW i x y) (WordCalc.wd w : V L) =
      ∑ p ∈ ((Finset.range (deg x + 1)) ×ˢ (Finset.range (deg w + 1))).filter
        (fun p => p.1 ≤ deg y ∧ p.2 + 2 * p.1 ≤ deg x + deg y),
        WordCalc.wd (mulW p.2 (mulW p.1 x y) w) := by
    refine Eq.trans ?_ (Finset.sum_finset_product' _ (Finset.range (min (deg x) (deg y) + 1))
      (fun i => Finset.range (min (deg x + deg y - 2 * i) (deg w) + 1)) (fun p => ?_)
      (f := fun i j => (WordCalc.wd (mulW j (mulW i x y) w) : V L))).symm
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hix : i ≤ deg x := by omega
      have hiy : i ≤ deg y := by omega
      rw [lmul_wd (mulW i x y) ⟨K, hw⟩, deg_mulW hx hy hix hiy]
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  -- the terms of `(x y) w` in the order of the terms of `x (y w)`
  have e3 : ∑ p ∈ ((Finset.range (deg x + 1)) ×ˢ (Finset.range (deg w + 1))).filter
        (fun p => p.1 ≤ deg y ∧ p.2 + 2 * p.1 ≤ deg x + deg y),
        (WordCalc.wd (mulW p.2 (mulW p.1 x y) w) : V L) =
      ∑ p ∈ ((Finset.range (deg y + 1)) ×ˢ (Finset.range (deg x + 1))).filter
        (fun p => p.1 ≤ deg w ∧ p.2 + 2 * p.1 ≤ deg y + deg w),
        WordCalc.wd (mulW (g p).2 (mulW (g p).1 x y) w) :=
    (Finset.sum_nbij' g g (fun p hp => (hgA p hp).1) (fun p hp => (hgB p hp).1)
      (fun p hp => (hgA p hp).2) (fun p hp => (hgB p hp).2) (fun p _ => rfl)).symm
  rw [e1, e2, e3, ← Finset.sum_sub_distrib]
  refine gram_sum_self_eq_zero h _ _ ?_
  rintro ⟨j, i⟩ hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  have hjy : j ≤ deg y := by omega
  have hjw : j ≤ deg w := by omega
  have hix : i ≤ deg x := by omega
  have hyw : IsAt K (mulW j y w) := isAt_mulW hy hw hjy hjw
  have hdyw : deg (mulW j y w) = deg y + deg w - 2 * j := deg_mulW hy hw hjy hjw
  have hiyw : i ≤ deg (mulW j y w) := by omega
  have hT : IsAt K (mulW i x (mulW j y w)) := isAt_mulW hx hyw hix hiyw
  have hdT : deg x + deg y + deg w - 2 * i - 2 * j + K = deg (mulW i x (mulW j y w)) + K := by
    rw [deg_mulW hx hyw hix hiyw, hdyw]
    omega
  rw [hg]
  by_cases hle : j + i ≤ deg y
  · simp only [if_pos hle]
    refine gram_sub_of_isotopic h hT ?_
    rw [← hdT]
    exact isotopic_assoc_of_le hx hy hw hix hjw (by omega)
  · simp only [if_neg hle]
    refine gram_sub_of_isotopic h hT ?_
    rw [← hdT]
    exact isotopic_assoc_of_lt hx hy hw hix hjw hjy (by omega) (by omega)

/-- The product of the left multiplications by two boxes of the same level is, up to
combinations of norm zero, the sum of the left multiplications by the terms of their
product. -/
theorem gram_lmul_lmul_sub (h : Std Φ δ) {k : ℕ} {x y : List (Slice L)} (hx : IsAt k x)
    (hy : IsAt k y) (u : V L) :
    gram Φ (lmul x (lmul y u) - ∑ i ∈ Finset.range (min (deg x) (deg y) + 1), lmul (mulW i x y) u)
      (lmul x (lmul y u) - ∑ i ∈ Finset.range (min (deg x) (deg y) + 1), lmul (mulW i x y) u)
      = 0 := by
  have key := gram_map_self_eq_zero h
    ((lmul x).comp (lmul y) - ∑ i ∈ Finset.range (min (deg x) (deg y) + 1), lmul (mulW i x y))
    (fun w => ?_) u
  · simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply] using key
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply]
    by_cases hw : IsGJS w
    · obtain ⟨k', hk'⟩ := hw
      exact gram_lmul_lmul_wd_sub h (hx.mono (le_max_left k k')) (hy.mono (le_max_left k k'))
        (hk'.mono (le_max_right k k'))
    · rw [lmul_wd_of_not y hw, map_zero, Finset.sum_eq_zero fun i _ => lmul_wd_of_not _ hw,
        sub_zero, gram_zero_left]

end PlanarAlgebraB.GJS
