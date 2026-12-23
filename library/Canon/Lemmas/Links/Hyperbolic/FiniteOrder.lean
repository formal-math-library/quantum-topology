/-
Isometries of hyperbolic space of finite order.
-/
import Canon.Lemmas.Links.Hyperbolic.IsometryForm

/-!
# Isometries of hyperbolic space of finite order

For a finite nonempty family of points of hyperbolic space, the sum of the hyperbolic cosines of the
distances from these points is smallest at exactly one point. An isometry that permutes the family
fixes this point, so that each isometry of finite order has a fixed point.
-/

noncomputable section

open Hyperbolic

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The sum of the hyperbolic cosines of the distances from finitely many points is smallest at
exactly one point. -/
theorem exists_eq_of_sum_cosh_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x : ι → HalfSpaceModel n) :
    ∃ y₀, ∀ y, ∑ i ∈ s, Real.cosh (dist y (x i)) ≤ ∑ i ∈ s, Real.cosh (dist y₀ (x i)) → y = y₀ := by
  have hh : ∀ i, 0 < (x i).height := fun i => (x i).2
  set A : ℝ := ∑ i ∈ s, (x i).height⁻¹ with hA
  have hA0 : 0 < A := Finset.sum_pos (fun i _ => inv_pos.2 (hh i)) hs
  set c : EuclideanSpace ℝ (Fin n) := A⁻¹ • ∑ i ∈ s, (x i).height⁻¹ • base (x i) with hc
  set C : ℝ := ∑ i ∈ s, (x i).height⁻¹ * (‖c - base (x i)‖ ^ 2 + (x i).height ^ 2) with hC
  have hC0 : 0 < C := Finset.sum_pos (fun i _ => mul_pos (inv_pos.2 (hh i))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hh i) 2))) hs
  have hsum : ∑ i ∈ s, (x i).height⁻¹ • (c - base (x i)) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hA, hc, smul_inv_smul₀ hA0.ne', sub_self]
  have hf : ∀ y : HalfSpaceModel n, ∑ i ∈ s, Real.cosh (dist y (x i)) =
      (A * ‖base y - c‖ ^ 2 + A * y.height ^ 2 + C) / (2 * y.height) := fun y => by
    have hy : 0 < y.height := y.2
    have h1 : ∀ i, Real.cosh (dist y (x i)) = ((x i).height⁻¹ * ‖base y - c‖ ^ 2 +
        2 * inner ℝ (base y - c) ((x i).height⁻¹ • (c - base (x i))) +
        (x i).height⁻¹ * y.height ^ 2 +
        (x i).height⁻¹ * (‖c - base (x i)‖ ^ 2 + (x i).height ^ 2)) / (2 * y.height) := fun i => by
      have h2 := norm_add_sq_real (base y - c) (c - base (x i))
      rw [sub_add_sub_cancel] at h2
      have h3 : point (base y) y.height hy = y := ext_point (base_point _ _) (height_point _ _)
      have h4 : point (base (x i)) (x i).height (hh i) = x i :=
        ext_point (base_point _ _) (height_point _ _)
      have h5 := cosh_dist_point (base y) (base (x i)) hy (hh i)
      rw [h3, h4, h2] at h5
      have := hh i
      rw [h5, inner_smul_right]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← inner_sum, hsum, inner_zero_right, mul_zero, add_zero]
  obtain ⟨r, hr, hrC⟩ : ∃ r : ℝ, 0 < r ∧ C = A * r ^ 2 :=
    ⟨√(C / A), Real.sqrt_pos.2 (div_pos hC0 hA0), by
      rw [Real.sq_sqrt (div_pos hC0 hA0).le, mul_div_cancel₀ _ hA0.ne']⟩
  refine ⟨point c r hr, fun y hy => ?_⟩
  have hy0 : 0 < y.height := y.2
  rw [hf, hf, base_point, height_point, sub_self, norm_zero, div_le_div_iff₀ (by positivity)
    (by positivity), hrC] at hy
  have h1 : ‖base y - c‖ ^ 2 + (y.height - r) ^ 2 ≤ 0 := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hA0 hr)
    nlinarith
  have h2 : ‖base y - c‖ = 0 := by nlinarith [sq_nonneg ‖base y - c‖, sq_nonneg (y.height - r)]
  have h3 : y.height - r = 0 := by nlinarith [sq_nonneg ‖base y - c‖, sq_nonneg (y.height - r)]
  exact ext_point ((sub_eq_zero.1 (norm_eq_zero.1 h2)).trans (base_point _ _).symm)
    ((sub_eq_zero.1 h3).trans (height_point _ _).symm)

/-- An isometry of hyperbolic space of finite order has a fixed point. -/
theorem exists_apply_eq_of_isOfFinOrder {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hg : IsOfFinOrder g) : ∃ x, g x = x := by
  have hm : 0 < orderOf g := hg.orderOf_pos
  let o : HalfSpaceModel n := point 0 1 one_pos
  obtain ⟨y, hy⟩ := exists_eq_of_sum_cosh_le
    (Finset.nonempty_range_iff.2 hm.ne') fun i => (g ^ i) o
  refine ⟨y, hy _ (le_of_eq ?_)⟩
  have h1 := Finset.sum_range_succ (fun i => Real.cosh (dist (g y) ((g ^ i) o))) (orderOf g)
  rw [Finset.sum_range_succ', pow_orderOf_eq_one, pow_zero, add_left_inj] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ', IsometryEquiv.mul_apply, g.dist_eq]

end Published.Hyperbolic

end
