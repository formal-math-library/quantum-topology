/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.GeneralPosition
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.SmoothPath

/-!
# Transverse paths of a planar surface

Smooth paths of a planar surface that run straight into the interior at their ends are moved into
general position with fixed ends and fixed directions there, within their homotopy classes.

## Main results

* `GoldmanTuraev.PlanarSurface.IsInward`: a vector at a boundary point that points into the surface.
* `GoldmanTuraev.PlanarSurface.exists_transverse_paths`
-/

open Filter Metric Set Topology
open scoped ContDiff unitInterval RealInnerProductSpace
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev.PlanarSurface

variable {n : ℕ} {P : PlanarSurface n}

/-- The vector `v` points from `p` into the surface: a cone around the ray lies in the interior. -/
def IsInward (P : PlanarSurface n) (p v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ κ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ball (p + t • v) (κ * t) ⊆ P.openPart

theorem IsInward.eventually {p v : EuclideanSpace ℝ (Fin 2)} (h : P.IsInward p v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ P.openPart := by
  obtain ⟨κ, hκ, h⟩ := h
  filter_upwards [h, self_mem_nhdsWithin] with t ht h0
  exact ht (mem_ball_self (mul_pos hκ h0))

/-- A vector at a point of the outer circle that makes an acute angle with the radius to the centre
points into the surface. -/
theorem isInward_of_inner_pos {p v : EuclideanSpace ℝ (Fin 2)} (hp : dist p P.centre = P.radius)
    (hv : 0 < ⟪v, P.centre - p⟫) : P.IsInward p v := by
  have hR := P.radius_pos
  set m := ⟪v, P.centre - p⟫
  have hκ : 0 < m / (2 * P.radius) := by positivity
  refine ⟨m / (2 * P.radius), hκ, ?_⟩
  set κ := m / (2 * P.radius)
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * (‖v‖ + κ) ^ 2 < m :=
    (((continuous_id.mul continuous_const).tendsto' 0 _ (by simp)).eventually_lt_const
      hv).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      P.holeRadius i + t * (‖v‖ + κ) < dist p (P.holeCentre i) := by
    refine eventually_all.2 fun i => ?_
    have hi : P.holeRadius i < dist p (P.holeCentre i) := not_le.1 fun h =>
      (mem_ball.1 (P.subset_ball i (mem_closedBall.2 h))).ne hp
    exact (((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 _
      (by simp)).eventually_lt_const hi).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2, self_mem_nhdsWithin] with t h1 h2 ht x hx
  rw [mem_Ioi] at ht
  obtain ⟨y, rfl⟩ : ∃ y, p + t • v + y = x := ⟨x - (p + t • v), by abel⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at hx
  have hn : ‖t • v + y‖ ≤ t * (‖v‖ + κ) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  refine ⟨mem_ball.2 ?_, fun hm => ?_⟩
  · rw [dist_eq_norm] at hp ⊢
    have h3 : ‖p + t • v + y - P.centre‖ ^ 2 =
        P.radius ^ 2 - 2 * (t * m) - 2 * ⟪P.centre - p, y⟫ + ‖t • v + y‖ ^ 2 := by
      rw [show p + t • v + y - P.centre = (p - P.centre) + (t • v + y) by abel, norm_add_sq_real,
        hp, inner_add_right, inner_smul_right, ← neg_sub P.centre p, inner_neg_left, inner_neg_left,
        real_inner_comm v]
      ring
    have h4 : -⟪P.centre - p, y⟫ ≤ P.radius * (κ * t) := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [norm_sub_rev, hp]
      exact mul_le_mul_of_nonneg_left hx.le hR.le
    have h5 : P.radius * (κ * t) = t * m / 2 := by
      simp only [κ]
      field_simp
    have h6 : ‖t • v + y‖ ^ 2 ≤ (t * (‖v‖ + κ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    refine lt_of_pow_lt_pow_left₀ 2 hR.le ?_
    nlinarith
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    have h3 := dist_triangle p (p + t • v + y) (P.holeCentre i)
    have h4 : dist p (p + t • v + y) ≤ t * (‖v‖ + κ) := by
      rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
      exact hn
    linarith [h2 i, mem_closedBall.1 hi]

/-- A curve with straight ends that point into the surface has room around it that shrinks
linearly at its ends. -/
theorem eventually_closedBall_subset {p q v w : EuclideanSpace ℝ (Fin 2)} (hv : P.IsInward p v)
    (hw : P.IsInward q w) {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : Continuous g) {η : ℝ}
    (hη : 0 < η) (h0 : ∀ t ∈ Icc 0 η, g t = p + t • v)
    (h1 : ∀ t ∈ Icc (1 - η) 1, g t = q + (1 - t) • w)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ P.openPart) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) 1,
      closedBall (g t) (ε * (t * (1 - t))) ⊆ P.openPart := by
  obtain ⟨κ, hκ, hv⟩ := hv
  obtain ⟨μ, hμ, hw⟩ := hw
  obtain ⟨a, ha, hva⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hv
  obtain ⟨b, hb, hwb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hw
  rw [mem_Ioi] at ha hb
  obtain ⟨δ, hδ, hδa, hδb, hδη, hδ1⟩ : ∃ δ > 0, δ ≤ a ∧ δ ≤ b ∧ δ ≤ η ∧ δ < 1 :=
    ⟨min (min a b) (min η (1 / 2)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)⟩
  obtain ⟨r, hr, hrP⟩ := ((isCompact_Icc (a := δ) (b := 1 - δ)).image hg
    ).exists_thickening_subset_open P.openPart.2 (image_subset_iff.2 fun t ht =>
      hin t ⟨hδ.trans_le ht.1, by linarith [ht.2]⟩)
  filter_upwards [(eventually_lt_nhds hκ).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hμ).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ε hεκ hεμ hεr hε t ht x hx
  rw [mem_Ioi] at hε
  rw [mem_closedBall] at hx
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  rcases le_or_gt t δ with h | h
  · refine hva ⟨ht.1, h.trans hδa⟩ (mem_ball.2 ?_)
    rw [h0 t ⟨ht.1.le, h.trans hδη⟩] at hx
    refine hx.trans_lt ?_
    nlinarith [mul_pos hε ht.1, mul_pos ht.1 (sub_pos.2 hεκ)]
  rcases le_or_gt (1 - δ) t with h' | h'
  · refine hwb ⟨ht1, by linarith⟩ (mem_ball.2 ?_)
    rw [h1 t ⟨by linarith, ht.2.le⟩] at hx
    refine hx.trans_lt ?_
    nlinarith [mul_pos hε ht1, mul_pos ht1 (sub_pos.2 hεμ)]
  · refine hrP (mem_thickening_iff.2 ⟨g t, mem_image_of_mem _ ⟨h.le, h'.le⟩, hx.trans_lt ?_⟩)
    nlinarith [mul_pos hε ht.1, mul_pos hε ht1, ht.1, ht.2, mul_pos ht.1 ht1]

/-- The velocity of a curve at a straight end. -/
theorem deriv_eq_of_straight {p v : EuclideanSpace ℝ (Fin 2)} {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {η : ℝ} (hη : 0 < η) (h0 : ∀ t ≤ η, g t = p + t • v) : deriv g 0 = v := by
  have h : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  exact (h.congr_of_eventuallyEq ((eventually_le_nhds hη).mono fun t ht => h0 t ht)).deriv

/-- The velocity of a curve at a straight last end. -/
theorem deriv_eq_neg_of_straight {q w : EuclideanSpace ℝ (Fin 2)}
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {η : ℝ} (hη : 0 < η)
    (h1 : ∀ t, 1 - η ≤ t → g t = q + (1 - t) • w) : deriv g 1 = -w := by
  have h : HasDerivAt (fun t : ℝ => q + (1 - t) • w) (-w) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).const_sub 1).smul_const w).const_add q
  exact (h.congr_of_eventuallyEq
    ((eventually_ge_nhds (by linarith)).mono fun t ht => h1 t ht)).deriv

/-- **Transverse paths.**  Finitely many smooth paths that run straight into the interior at both
ends may be moved, within their classes, so that they are immersed and cross themselves and each
other transversally, with a small change of velocity that vanishes at the ends. -/
theorem exists_transverse_paths {ι : Type*} [Finite ι] {p q : ι → P.carrier}
    {v w : ι → EuclideanSpace ℝ (Fin 2)} (hv : ∀ i, P.IsInward (p i) (v i))
    (hw : ∀ i, P.IsInward (q i) (w i)) {g : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {η : ℝ} (hη : 0 < η)
    (h0 : ∀ i, ∀ t ≤ η, g i t = p i + t • v i)
    (h1 : ∀ i t, 1 - η ≤ t → g i t = q i + (1 - t) • w i)
    (hin : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, g i t ∈ P.openPart) {d : ∀ i, Path (p i) (q i)}
    (hd : ∀ i (t : I), (d i t : EuclideanSpace ℝ (Fin 2)) = g i t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ι → ℝ → EuclideanSpace ℝ (Fin 2)) (γ : ∀ i, Path (p i) (q i)),
      (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, deriv (c i) 0 = v i) ∧ (∀ i, deriv (c i) 1 = -w i) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (c i) t - deriv (g i) t‖ ≤ ε) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, deriv (c i) t ≠ 0) ∧
      (∀ i j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (i = j → s ≠ t) → c i s = c j t →
        planeDet (deriv (c i) s) (deriv (c j) t) ≠ 0) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, c i t ∈ P.openPart) ∧
      (∀ i (t : I), (γ i t : EuclideanSpace ℝ (Fin 2)) = c i t) ∧
      ∀ i, (γ i).Homotopic (d i) := by
  obtain ⟨ε', ⟨hε'P, hε'ε⟩, hε'⟩ := (((eventually_all.2 fun i =>
    eventually_closedBall_subset (hv i) (hw i) (hg i).continuous hη (fun t ht => h0 i t ht.2)
      (fun t ht => h1 i t ht.1) (hin i)).and
      ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  obtain ⟨c, hc, hc0, hc1, himm, htrans⟩ := exists_small_generic_paths hg hε'
  have hseg : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      g i t + u • (c i t - g i t) ∈ P.openPart := fun i t ht u hu => by
    refine hε'P i t ht (mem_closedBall.2 ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hc0 i t (Ioo_subset_Icc_self ht))
  have hcin : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, c i t ∈ P.openPart := fun i t ht => by
    simpa using hseg i t ht 1 (right_mem_Icc.2 zero_le_one)
  have hend : ∀ i t, t = 0 ∨ t = 1 → c i t = g i t := fun i t ht => by
    have h := hc0 i t (by rcases ht with rfl | rfl <;> simp)
    have h' : t * (1 - t) = 0 := by rcases ht with rfl | rfl <;> simp
    rw [h', mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  choose γ hγ hγd using fun i => exists_path_of_segment (d i) (hc i).continuous
    (by rw [hend i 0 (.inl rfl), h0 i 0 hη.le, zero_smul, add_zero])
    (by rw [hend i 1 (.inr rfl), h1 i 1 (by linarith), sub_self, zero_smul, add_zero])
    fun t ht u hu => by
      rw [hd]
      exact hseg i t ht u hu
  refine ⟨c, γ, hc, fun i => ?_, fun i => ?_, fun i t ht => (hc1 i t ht).trans ?_, himm, htrans,
    hcin, hγ, hγd⟩
  · have h := hc1 i 0 (left_mem_Icc.2 zero_le_one)
    rw [zero_mul, mul_zero, deriv_eq_of_straight hη (h0 i)] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  · have h := hc1 i 1 (right_mem_Icc.2 zero_le_one)
    rw [sub_self, mul_zero, mul_zero, deriv_eq_neg_of_straight hη (h1 i)] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  · have h : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith [mul_le_mul_of_nonneg_left h (le_of_lt hε')]

end GoldmanTuraev.PlanarSurface

end
