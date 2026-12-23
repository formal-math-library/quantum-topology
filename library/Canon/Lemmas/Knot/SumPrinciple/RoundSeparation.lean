/-
Large round spheres through the two points of a curve in sum position on the plane `x = 0`.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.StandardCurves

/-!
# Separation of a curve in sum position by large round spheres

A closed curve `k` in sum position meets the plane `x = 0` in the two points `(0, ±1, 0)`.  The
round sphere with centre `(-R, 0, 0)` and radius `√(R² + 1)` passes through these two points, and
for large `R` it is close to the plane on every bounded set.  This file shows that for all large
`R` the sphere separates the two parts of the curve: the part at the parameters with `cos t < 0`
is inside the sphere and the part at the parameters with `cos t > 0` is outside.

## Main statements

* `Knot.dist_sq_neg_single`: the squared distance to the centre `(-R, 0, 0)`.
* `Knot.exists_forall_dist_lt_of_isSumPosition`: the separation, for all large radii.
-/

open Set

namespace Knot

/-- The square of the distance of a point `q` of `ℝ³` from the point `(-R, 0, 0)`. -/
theorem dist_sq_neg_single (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    dist q !₂[-R, 0, 0] ^ 2 = (q 0 + R) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- A continuous function that is negative on a compact set is bounded away from zero on it. -/
theorem exists_pos_forall_le_neg_of_isCompact {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) (h : ∀ x ∈ K, f x < 0) : ∃ δ > 0, ∀ x ∈ K, f x ≤ -δ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hf
    exact ⟨-f x, by linarith [h x hx], fun y hy => by linarith [isMaxOn_iff.1 hmax y hy]⟩

/-- **Separation by large round spheres.**  Let `k` be a continuous closed curve in sum position.
For every sufficiently large `R` the round sphere with centre `(-R, 0, 0)` through the points
`(0, ±1, 0)`, whose radius is `√(R² + 1)`, has the part of `k` at the parameters with `cos t < 0`
in its inside and the part at the parameters with `cos t > 0` in its outside. -/
theorem exists_forall_dist_lt_of_isSumPosition {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk : Continuous k) (hper : Function.Periodic k (2 * Real.pi)) (h : IsSumPosition k₁ k₂ k) :
    ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ R, R₀ ≤ R → ∀ t,
      (Real.cos t < 0 → dist (k t) !₂[-R, 0, 0] < Real.sqrt (R ^ 2 + 1)) ∧
      (0 < Real.cos t → Real.sqrt (R ^ 2 + 1) < dist (k t) !₂[-R, 0, 0]) := by
  obtain ⟨⟨c₁, hc₁, hcap₁, hneg₁⟩, ⟨c₂, hc₂, hcap₂, hpos₂⟩, hk₂, hk₁⟩ := h
  have hk0 : Continuous fun t => (k t) 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hk
  -- the curve is bounded on a period
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hk.continuousOn (s := Icc (0 : ℝ) (2 * Real.pi)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM 0 ⟨le_rfl, by positivity⟩)
  -- off the circle the left part is at a definite distance on the left of the plane
  have hK₁ : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ∩ {t | Real.cos t ≤ c₁}) :=
    isCompact_Icc.inter_right (isClosed_le Real.continuous_cos continuous_const)
  obtain ⟨δ₁, hδ₁, hle₁⟩ := exists_pos_forall_le_neg_of_isCompact hK₁ hk0.continuousOn
    (fun t ht => by
      have hcos : Real.cos t < 0 := lt_of_le_of_lt ht.2 hc₁
      show (k t) 0 < 0
      rw [hk₁ t hcos.le]
      exact hneg₁ t hcos)
  -- off the circle the right part is at a definite distance on the right of the plane
  have hK₂ : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ∩ {t | c₂ ≤ Real.cos t}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const Real.continuous_cos)
  obtain ⟨δ₂, hδ₂, hle₂⟩ := exists_pos_forall_le_neg_of_isCompact hK₂
    (f := fun t => -(k t) 0) hk0.neg.continuousOn
    (fun t ht => by
      have hcos : 0 < Real.cos t := lt_of_lt_of_le hc₂ ht.2
      show -(k t) 0 < 0
      rw [hk₂ t hcos.le]
      linarith [hpos₂ t hcos])
  refine ⟨max 4 (max ((M ^ 2 + 1) / (2 * δ₁)) ((M ^ 2 + 1) / (2 * δ₂))), le_max_left _ _,
    fun R hR t => ?_⟩
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hR
  have hR₁ : M ^ 2 + 1 ≤ 2 * δ₁ * R := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hR₂ : M ^ 2 + 1 ≤ 2 * δ₂ * R := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  -- reduce to a parameter in the period `[0, 2π]`
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
  simp only [zsmul_eq_mul, zero_add] at hn
  set s := t + n * (2 * Real.pi) with hs
  have hks : k s = k t := hper.int_mul n t
  have hcs : Real.cos s = Real.cos t := Real.cos_add_int_mul_two_pi t n
  have hsI : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hn.1, hn.2.le⟩
  rw [← hks, ← hcs]
  have hnorm : (k s) 0 ^ 2 + (k s) 1 ^ 2 + (k s) 2 ^ 2 ≤ M ^ 2 := by
    have h1 : ‖k s‖ ^ 2 = (k s) 0 ^ 2 + (k s) 1 ^ 2 + (k s) 2 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
        Fin.sum_univ_three]
      simp [sq_abs]
    rw [← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM s hsI) 2
  have hdist := dist_sq_neg_single (k s) R
  have hsq : Real.sqrt (R ^ 2 + 1) ^ 2 = R ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsqrt0 : 0 ≤ Real.sqrt (R ^ 2 + 1) := Real.sqrt_nonneg _
  constructor
  · intro hcos
    refine lt_of_pow_lt_pow_left₀ 2 hsqrt0 ?_
    rw [hdist, hsq]
    rcases lt_or_ge c₁ (Real.cos s) with hc | hc
    · -- on the circle
      have hcirc : k s = !₂[Real.cos s, Real.sin s, 0] := by rw [hk₁ s hcos.le, hcap₁ s hc]
      rw [hcirc]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith [Real.sin_sq_add_cos_sq s]
    · -- off the circle
      have h0 : (k s) 0 ≤ -δ₁ := hle₁ s ⟨hsI, hc⟩
      nlinarith
  · intro hcos
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [hdist, hsq]
    rcases lt_or_ge (Real.cos s) c₂ with hc | hc
    · -- on the circle
      have hcirc : k s = !₂[Real.cos s, Real.sin s, 0] := by rw [hk₂ s hcos.le, hcap₂ s hc]
      rw [hcirc]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith [Real.sin_sq_add_cos_sq s]
    · -- off the circle
      have h0 : δ₂ ≤ (k s) 0 := by
        have := hle₂ s ⟨hsI, hc⟩
        linarith
      nlinarith [sq_nonneg ((k s) 1), sq_nonneg ((k s) 2), sq_nonneg ((k s) 0)]

end Knot
