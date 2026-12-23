/-
Differences of smooth maps near compact sets.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differences of smooth maps near compact sets

Near a compact set the differences of the values of a smooth map are those of its derivatives, up to
a small multiple of the distance.  For maps like the addition of vectors this also holds for the
derivatives.

## Main results

* `FarFloer.Taubes.exists_forall_norm_sub_sub_fderiv_le`
* `FarFloer.Taubes.exists_forall_addition_le`
-/

open Filter Metric Set
open scoped ContDiff Topology

namespace FarFloer.Taubes

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : V → G} {O K : Set V} {ε : ℝ}

/-- **Uniform differentiability** of smooth maps on compact sets. -/
theorem exists_forall_norm_sub_sub_fderiv_le (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hε : 0 < ε) :
    ∃ r > 0, ∀ y ∈ K, ∀ a ∈ ball y r, ∀ b ∈ ball y r, a ∈ O ∧
      ‖f b - f a - fderiv ℝ f y (b - a)‖ ≤ ε * ‖b - a‖ := by
  refine hK.induction_on (p := fun s => ∃ r > 0, ∀ y ∈ s, ∀ a ∈ ball y r, ∀ b ∈ ball y r, a ∈ O ∧
    ‖f b - f a - fderiv ℝ f y (b - a)‖ ≤ ε * ‖b - a‖) ⟨1, one_pos, fun y hy => hy.elim⟩
    (fun s t hst ⟨r, hr, h⟩ => ⟨r, hr, fun y hy => h y (hst hy)⟩)
    (fun s t ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨min r r', lt_min hr hr', fun y hy a ha b hb =>
      hy.elim (fun hy => h y hy a (ball_subset_ball (min_le_left _ _) ha) b
        (ball_subset_ball (min_le_left _ _) hb)) fun hy => h' y hy a
          (ball_subset_ball (min_le_right _ _) ha) b (ball_subset_ball (min_le_right _ _) hb)⟩)
    fun y₀ hy₀ => ?_
  have h0 := hf.contDiffAt (hO.mem_nhds (hKO hy₀))
  have h1 := (h0.hasStrictFDerivAt (by simp)).isLittleO.def (half_pos hε)
  have h2 := ((h0.fderiv_right (m := ∞) (by simp)).continuousAt.eventually
    (closedBall_mem_nhds (fderiv ℝ f y₀) (half_pos hε)))
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and
    ((hO.prod hO).mem_nhds (show (y₀, y₀) ∈ O ×ˢ O from ⟨hKO hy₀, hKO hy₀⟩)))
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨ball y₀ (min (r₁ / 2) r₂), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
    r₁ / 2, by positivity, fun y hy a ha b hb => ?_⟩
  have hy1 := (mem_ball.1 hy).trans_le (min_le_left _ _)
  have h3 {a : V} (ha : a ∈ ball y (r₁ / 2)) : dist a y₀ < r₁ := by
    have := dist_triangle a y y₀
    have := mem_ball.1 ha
    linarith
  obtain ⟨h4, h5⟩ := h1 (b, a) (by rw [← ball_prod_same]; exact ⟨h3 hb, h3 ha⟩)
  refine ⟨h5.2, ?_⟩
  have h6 := h2 y ((mem_ball.1 hy).trans_le (min_le_right _ _))
  rw [dist_comm, dist_eq_norm] at h6
  have h7 : f b - f a - fderiv ℝ f y (b - a) = (f b - f a - fderiv ℝ f y₀ (b - a)) +
      (fderiv ℝ f y₀ - fderiv ℝ f y) (b - a) := by
    rw [sub_apply]
    abel
  rw [h7]
  refine (norm_add_le _ _).trans ((add_le_add h4 ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)))).trans_eq ?_)
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : F × F → F} {O : Set (F × F)}
  {K : Set F}

/-- **Local additions**: differences of a map like the addition of vectors, and of its
derivatives. -/
theorem exists_forall_addition_le (hO : IsOpen O) (hN : ContDiffOn ℝ ∞ N O) (hK : IsCompact K)
    (hKO : ∀ y ∈ K, (y, 0) ∈ O)
    (h1 : ∀ y, (y, 0) ∈ O → ∀ a b, fderiv ℝ N (y, 0) (a, b) = a + b) :
    ∃ C, 0 ≤ C ∧ ∀ ε > 0, ∃ r > 0, ∀ y ∈ K, ∀ ξ₁ ∈ ball (0 : F) r, ∀ ξ₂ ∈ ball (0 : F) r,
      (y, ξ₁) ∈ O ∧ ‖N (y, ξ₂) - N (y, ξ₁) - (ξ₂ - ξ₁)‖ ≤ ε * ‖ξ₂ - ξ₁‖ ∧
        ∀ a b, ‖fderiv ℝ N (y, ξ₂) (a, b) - fderiv ℝ N (y, ξ₁) (a, b)‖ ≤
          ‖ξ₂ - ξ₁‖ * (ε * ‖a‖ + C * ‖b‖) := by
  have hN' := hN.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hN'' := (hN'.fderiv_of_isOpen hO (m := ∞) (by simp)).continuousOn
  have hK0 : IsCompact (K ×ˢ {(0 : F)}) := hK.prod isCompact_singleton
  have hKO0 : K ×ˢ {(0 : F)} ⊆ O := by
    rintro ⟨y, ξ⟩ ⟨hy, rfl : ξ = 0⟩
    exact hKO y hy
  obtain ⟨C, hC⟩ := hK0.exists_bound_of_continuousOn (hN''.mono hKO0)
  -- the mixed second derivative vanishes
  have key (y : F) (hy : y ∈ K) (ξ a b : F) :
      ‖fderiv ℝ (fderiv ℝ N) (y, 0) (0, ξ) (a, b)‖ ≤ max C 0 * ‖ξ‖ * ‖b‖ := by
    have h2 := (hN'.contDiffAt (hO.mem_nhds (hKO y hy))).differentiableAt (by simp)
    have h3 : fderiv ℝ (fderiv ℝ N) (y, 0) (0, ξ) (a, 0) = 0 := by
      have hs : IsSymmSndFDerivAt ℝ N (y, 0) := (hN.contDiffAt
        (hO.mem_nhds (hKO y hy))).isSymmSndFDerivAt
          (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
      rw [hs.eq]
      have h4 := (h2.hasFDerivAt.comp (f := fun y => (y, 0)) y
        (hasFDerivAt_prodMk_left y (0 : F))).clm_apply (hasFDerivAt_const ((0, ξ) : F × F) y)
      have h5 : (fun y => fderiv ℝ N (y, 0) (0, ξ)) =ᶠ[𝓝 y] fun _ => ξ := by
        filter_upwards [(hO.preimage (by fun_prop : Continuous fun y : F => (y, (0 : F)))).mem_nhds
          (hKO y hy)] with y hy
        rw [h1 y hy, zero_add]
      have h6 := DFunLike.congr_fun (h4.unique ((hasFDerivAt_const ξ y).congr_of_eventuallyEq h5)) a
      simpa using h6
    have h4 : ((a, b) : F × F) = (a, 0) + (0, b) := by simp
    rw [h4, map_add, h3, zero_add]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    rw [Prod.norm_def, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      max_eq_right (norm_nonneg _)]
    gcongr
    exact (hC (y, 0) ⟨hy, rfl⟩).trans (le_max_left _ _)
  refine ⟨max C 0 + 1, by positivity, fun ε hε => ?_⟩
  obtain ⟨r₁, hr₁, h2⟩ := exists_forall_norm_sub_sub_fderiv_le hO hN hK0 hKO0 hε
  obtain ⟨r₂, hr₂, h3⟩ := exists_forall_norm_sub_sub_fderiv_le hO hN' hK0 hKO0
    (lt_min hε one_pos)
  refine ⟨min r₁ r₂, by positivity, fun y hy ξ₁ hξ₁ ξ₂ hξ₂ => ?_⟩
  have hb {ξ : F} {r : ℝ} (hξ : ‖ξ‖ < r) : (y, ξ) ∈ ball ((y, 0) : F × F) r := by
    rw [← ball_prod_same]
    exact ⟨mem_ball_self ((norm_nonneg _).trans_lt hξ), mem_ball_zero_iff.2 hξ⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hξ₁ hξ₂
  obtain ⟨h4, h5⟩ := h2 (y, 0) ⟨hy, rfl⟩ _ (hb hξ₁.1) _ (hb hξ₂.1)
  have hd : ((y, ξ₂) : F × F) - (y, ξ₁) = (0, ξ₂ - ξ₁) := by simp
  have hdn : ‖((0, ξ₂ - ξ₁) : F × F)‖ = ‖ξ₂ - ξ₁‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rw [hd, h1 y (hKO y hy), hdn, zero_add] at h5
  refine ⟨h4, h5, fun a b => ?_⟩
  have h7 := (h3 (y, 0) ⟨hy, rfl⟩ _ (hb hξ₁.2) _ (hb hξ₂.2)).2
  rw [hd, hdn] at h7
  have h8 := norm_add_le ((fderiv ℝ N (y, ξ₂) - fderiv ℝ N (y, ξ₁) -
    fderiv ℝ (fderiv ℝ N) (y, 0) (0, ξ₂ - ξ₁)) (a, b))
      (fderiv ℝ (fderiv ℝ N) (y, 0) (0, ξ₂ - ξ₁) (a, b))
  rw [sub_apply, sub_add_cancel, sub_apply] at h8
  have h9 := (ContinuousLinearMap.le_opNorm (fderiv ℝ N (y, ξ₂) - fderiv ℝ N (y, ξ₁) -
    fderiv ℝ (fderiv ℝ N) (y, 0) (0, ξ₂ - ξ₁)) (a, b)).trans
      (mul_le_mul h7 (max_le_add_of_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg _)
        (by positivity))
  rw [sub_apply, sub_apply] at h9
  refine h8.trans ((add_le_add h9 (key y hy _ a b)).trans ?_)
  have h10 : min ε 1 * ‖ξ₂ - ξ₁‖ * ‖b‖ ≤ 1 * ‖ξ₂ - ξ₁‖ * ‖b‖ := by gcongr; exact min_le_right _ _
  have h11 : min ε 1 * ‖ξ₂ - ξ₁‖ * ‖a‖ ≤ ε * ‖ξ₂ - ξ₁‖ * ‖a‖ := by gcongr; exact min_le_left _ _
  linarith

end FarFloer.Taubes
