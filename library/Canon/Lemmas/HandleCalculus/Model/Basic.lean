/-
The four-dimensional model one-handlebody as a regular sublevel set.
-/
import Canon.Lemmas.Surface.StandardModel
import Canon.Trisection.Diagram
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The model of a four-dimensional one-handlebody

`Trisection.model k` is the sublevel set of the function `q ↦ q₂² + q₃² - P (q₀, q₁)`, where `P`
is the profile of the standard surface of genus `k`, and zero is a regular value.  So the model is
a compact domain with smooth boundary, invariant under the rotations of the last two coordinates,
and it is the union of round discs over the disc with holes, which shrink to points at the rim.

## Main results

* `HandleCalculus.Model.fderiv_height_ne_zero`: zero is a regular value.
* `HandleCalculus.Model.interior_model`, `HandleCalculus.Model.frontier_model`.
* `HandleCalculus.Model.isPathConnected_model`, `HandleCalculus.Model.isPathConnected_frontier`.
-/

open Set Metric Topology
open scoped ContDiff

noncomputable section

namespace HandleCalculus.Model

open Surface.StandardModel

/-- The function `q ↦ q₂² + q₃² - P (q₀, q₁)` that defines the model. -/
def height (k : ℕ) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  q 2 ^ 2 + q 3 ^ 2 - profile k (q 0) (q 1)

/-- The model is the sublevel set of `height k` at zero. -/
theorem model_eq (k : ℕ) : Trisection.model k = {q | height k q ≤ 0} := by
  ext q
  exact (sub_nonpos (a := q 2 ^ 2 + q 3 ^ 2) (b := profile k (q 0) (q 1))).symm

/-- A point is in the model iff the height is not positive there. -/
theorem mem_model_iff {k : ℕ} {q : EuclideanSpace ℝ (Fin 4)} : q ∈ Trisection.model k ↔ height k q ≤ 0 := by
  rw [model_eq]
  rfl

/-- The defining function is smooth. -/
theorem contDiff_height (k : ℕ) : ContDiff ℝ ∞ (height k) := by
  unfold height profile
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  fun_prop

/-- The defining function is continuous. -/
theorem continuous_height (k : ℕ) : Continuous (height k) :=
  (contDiff_height k).continuous

/-- The model is closed. -/
theorem isClosed_model (k : ℕ) : IsClosed (Trisection.model k) := by
  rw [model_eq]
  exact isClosed_le (continuous_height k) continuous_const

/-- On the model the profile is nonnegative: the model lies over the disc with holes. -/
theorem profile_nonneg {k : ℕ} {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Trisection.model k) :
    0 ≤ profile k (q 0) (q 1) := by
  have := mem_model_iff.1 hq
  unfold height at this
  nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]

/-- The model is bounded. -/
theorem model_subset_closedBall (k : ℕ) :
    Trisection.model k ⊆ closedBall 0 (Real.sqrt (1 + 5 ^ k)) := by
  intro q hq
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 (profile_nonneg hq)
  have hprod : ∏ i : Fin k, hole k i (q 0) (q 1) ≤ 5 ^ k := by
    calc ∏ i : Fin k, hole k i (q 0) (q 1) ≤ ∏ _i : Fin k, (5 : ℝ) :=
          Finset.prod_le_prod (fun i _ => hholes i) (fun i _ => hole_le_five i hu)
      _ = 5 ^ k := by simp
  have h0 : 0 ≤ ∏ i : Fin k, hole k i (q 0) (q 1) := Finset.prod_nonneg fun i _ => hholes i
  have hq' := mem_model_iff.1 hq
  rw [height, profile_eq] at hq'
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

/-- The model is compact. -/
theorem isCompact_model (k : ℕ) : IsCompact (Trisection.model k) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_model k) (model_subset_closedBall k)

/-- Zero is a regular value of the defining function. -/
theorem fderiv_height_ne_zero {k : ℕ} {q : EuclideanSpace ℝ (Fin 4)} (hq : height k q = 0) :
    fderiv ℝ (height k) q ≠ 0 := by
  obtain ⟨d, D, hD, hder⟩ : ∃ (d : EuclideanSpace ℝ (Fin 4)) (D : ℝ), D ≠ 0 ∧
      HasDerivAt (fun t : ℝ => height k (q + t • d)) D 0 := by
    by_cases h3 : q 3 = 0
    · -- the slice is the standard handlebody
      obtain ⟨a, b, c, D, hD, hder⟩ := exists_hasDerivAt_sq_sub_profile_ne_zero
        (show q 2 ^ 2 = profile k (q 0) (q 1) by
          rw [height, h3] at hq
          linarith)
      refine ⟨!₂[a, b, c, 0], D, hD, hder.congr_of_eventuallyEq (.of_forall fun t => ?_)⟩
      simp [height, h3]
    · -- off the slice the last coordinate moves
      refine ⟨!₂[0, 0, 0, 1], 2 * q 3, mul_ne_zero two_ne_zero h3, ?_⟩
      have h1 : HasDerivAt (fun t : ℝ => q 3 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have h2 := ((h1.pow 2).const_add (q 2 ^ 2)).sub_const (profile k (q 0) (q 1))
      refine (h2.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp)
      simp [height]
  intro h0
  have hline : HasDerivAt (fun t : ℝ => height k (q + t • d)) (fderiv ℝ (height k) q d) 0 :=
    ((contDiff_height k).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt d
  rw [h0] at hline
  exact hD (hder.unique hline)

/-- The interior of the model is where the height is negative. -/
theorem interior_model (k : ℕ) :
    interior (Trisection.model k) = {q | height k q < 0} := by
  refine Subset.antisymm (fun q hq => ?_) (interior_maximal (fun q hq => ?_)
    (isOpen_lt (continuous_height k) continuous_const))
  · refine (mem_model_iff.1 (interior_subset hq)).lt_of_ne fun h0 =>
      fderiv_height_ne_zero h0 (IsLocalMax.fderiv_eq_zero ?_)
    filter_upwards [mem_interior_iff_mem_nhds.1 hq] with p hp
    rw [h0]
    exact mem_model_iff.1 hp
  · exact mem_model_iff.2 (le_of_lt hq)

/-- The boundary of the model is where the height vanishes. -/
theorem frontier_model (k : ℕ) :
    frontier (Trisection.model k) = {q | height k q = 0} := by
  rw [(isClosed_model k).frontier_eq, interior_model]
  ext q
  simp only [mem_sdiff, mem_model_iff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- The point `(x, y, z, w)` over the point `x + i y` of the plane. -/
def point (v : ℂ) (z w : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[v.re, v.im, z, w]

/-- The height at `point v z w`. -/
theorem height_point (k : ℕ) (v : ℂ) (z w : ℝ) :
    height k (point v z w) = z ^ 2 + w ^ 2 - profile k v.re v.im := by
  simp [height, point]

/-- Every point is over some point of the plane. -/
theorem point_eta (q : EuclideanSpace ℝ (Fin 4)) : point ⟨q 0, q 1⟩ (q 2) (q 3) = q := by
  ext i
  fin_cases i <;> simp [point]

/-- The model is path connected. -/
theorem isPathConnected_model (k : ℕ) : IsPathConnected (Trisection.model k) := by
  have hc : Continuous fun v : ℂ => point v 0 0 := by unfold point; fun_prop
  obtain ⟨x, hx, hj⟩ := (isPathConnected_region k).image hc
  have hsub : (fun v : ℂ => point v 0 0) '' {v : ℂ | 0 ≤ profile k v.re v.im} ⊆
      Trisection.model k := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_model_iff, height_point]
    simpa using hv
  refine ⟨x, hsub hx, fun {q} hq => ((hj ⟨⟨q 0, q 1⟩, profile_nonneg hq, rfl⟩).mono hsub).trans
    ⟨⟨⟨fun t => point ⟨q 0, q 1⟩ ((t : ℝ) * q 2) ((t : ℝ) * q 3), by unfold point; fun_prop⟩,
      by simp [point], by simp [point_eta]⟩, fun t => ?_⟩⟩
  have h := mem_model_iff.1 hq
  rw [mem_model_iff]
  show height k (point _ _ _) ≤ 0
  rw [height_point, mul_pow, mul_pow, ← mul_add]
  rw [height] at h
  have ht : (t : ℝ) ^ 2 ≤ 1 := pow_le_one₀ t.2.1 t.2.2
  have hnn : 0 ≤ q 2 ^ 2 + q 3 ^ 2 := by positivity
  show (t : ℝ) ^ 2 * (q 2 ^ 2 + q 3 ^ 2) - profile k (q 0) (q 1) ≤ 0
  nlinarith

/-- The boundary of the model is swept out by the circles over the disc with holes. -/
theorem frontier_model_eq_image (k : ℕ) :
    frontier (Trisection.model k) =
      (fun p : ℂ × ℂ => point p.1 (Real.sqrt (profile k p.1.re p.1.im) * p.2.re)
        (Real.sqrt (profile k p.1.re p.1.im) * p.2.im)) ''
          ({v : ℂ | 0 ≤ profile k v.re v.im} ×ˢ sphere (0 : ℂ) 1) := by
  rw [frontier_model]
  refine Subset.antisymm (fun q hq => ?_) ?_
  · have hq' : q 2 ^ 2 + q 3 ^ 2 = profile k (q 0) (q 1) := sub_eq_zero.1 hq
    refine ⟨(⟨q 0, q 1⟩, Complex.exp ((⟨q 2, q 3⟩ : ℂ).arg * Complex.I)), ⟨?_, ?_⟩, ?_⟩
    · show 0 ≤ profile k (q 0) (q 1)
      rw [← hq']; positivity
    · simp [Complex.norm_exp_ofReal_mul_I]
    · have hn : Real.sqrt (profile k (q 0) (q 1)) = ‖(⟨q 2, q 3⟩ : ℂ)‖ := by
        rw [← hq', Complex.norm_def, Complex.normSq_mk]
        ring_nf
      conv_rhs => rw [← point_eta q]
      simp only [hn]
      congr 1
      · simp
      · simp
  · rintro _ ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
    have hu' : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := Complex.sq_norm u
      rw [mem_sphere_zero_iff_norm.1 hu, Complex.normSq_apply] at this
      linarith
    show height k (point v _ _) = 0
    rw [height_point, mul_pow, mul_pow, Real.sq_sqrt hv, ← mul_add, hu']
    ring

/-- The boundary of the model is path connected. -/
theorem isPathConnected_frontier (k : ℕ) :
    IsPathConnected (frontier (Trisection.model k)) := by
  rw [frontier_model_eq_image]
  refine IsPathConnected.image ((isPathConnected_region k).prod
    (isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)) ?_
  unfold point profile
  fun_prop

/-- The point `(0, 9/10, 0, 0)` is in the interior of every model. -/
theorem interior_model_nonempty (k : ℕ) : (interior (Trisection.model k)).Nonempty := by
  refine ⟨point ⟨0, 9 / 10⟩ 0 0, ?_⟩
  rw [interior_model]
  show height k (point _ 0 0) < 0
  rw [height_point]
  have h : 0 < profile k 0 (9 / 10) := by
    refine mul_pos (by norm_num) (Finset.prod_pos fun i _ => ?_)
    have hr := radius_pos i
    have hle : 1 / (3 * (k : ℝ)) ≤ 1 / 3 := by
      have hg : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Fin.pos i)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith [sq_nonneg ((0 : ℝ) - (-1 + (2 * (i : ℝ) + 1) / k))]
  show (0 : ℝ) ^ 2 + 0 ^ 2 - profile k 0 (9 / 10) < 0
  linarith

end HandleCalculus.Model
