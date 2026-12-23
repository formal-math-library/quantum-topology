/-
Uniqueness of tubular neighbourhoods of a link in a 3-manifold, up to a homeomorphism of the
ambient manifold that fixes the link.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Monotone.Union
import Canon.Lemmas.Knot.FibrePush

/-!
# Uniqueness of tubes

Let `T` and `T'` be two tubular neighbourhoods of a link `L` in a Hausdorff 3-manifold `M`.
There is a homeomorphism of `M` that fixes `L` pointwise and carries the solid tori, the boundary
tori and the exterior of `T` onto those of `T'` (`Knot.Tube.exists_homeomorph_image_eq`).  In
particular the exterior of a link does not depend on the tube, up to homeomorphism
(`Knot.Tube.nonempty_homeomorph_exterior`).

The homeomorphism is a composition of three radial homeomorphisms.  Near the core the disc
coordinate of `T`, read in the coordinates of `T'`, is a smooth map `ψ` whose derivative across
the core is injective; by a first order estimate its norm increases strictly along the rays of
the discs of `T'`, so that a small solid torus of `T` is star-shaped in each disc of `T'` and a
radial homeomorphism in the coordinates of `T'` carries it onto a round solid torus of `T'`.  Two
further radial homeomorphisms, in the coordinates of `T` and of `T'`, adjust the radii.

## Main statements

* `Knot.Tube.exists_homeomorph_radialOf`: radial homeomorphisms along a tube.
* `Knot.Tube.exists_homeomorph_shrink`: shrinking the solid tori of a tube.
* `Knot.Tube.exists_radial_estimates`: the first order estimate.
* `Knot.Tube.exists_homeomorph_image_eq`, `Knot.Tube.nonempty_homeomorph_exterior`: uniqueness.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Knot.Tube

/-! ### Estimates in the plane -/

/-- If `x - y` is close to `δ a` and `x + y` is close to `σ a`, for positive `δ` and `σ`, then
the inner product of `x - y` and `x + y` is positive. -/
theorem inner_pos_of_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a e e₂ : E} {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (ha : a ≠ 0) (he : ‖e‖ ≤ δ * ‖a‖ / 4)
    (he₂ : ‖e₂‖ ≤ σ * ‖a‖ / 4) : 0 < inner ℝ (δ • a + e) (σ • a + e₂) := by
  have hα : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : inner ℝ (δ • a + e) (σ • a + e₂) =
      δ * σ * ‖a‖ ^ 2 + δ * inner ℝ a e₂ + σ * inner ℝ e a + inner ℝ e e₂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have h2 : -(‖a‖ * ‖e₂‖) ≤ inner ℝ a e₂ := by
    have := abs_real_inner_le_norm a e₂
    linarith [neg_abs_le (inner ℝ a e₂)]
  have h3 : -(‖e‖ * ‖a‖) ≤ inner ℝ e a := by
    have := abs_real_inner_le_norm e a
    exact (neg_le_neg this).trans (neg_abs_le (inner ℝ e a))
  have h4 : -(‖e‖ * ‖e₂‖) ≤ inner ℝ e e₂ := by
    have := abs_real_inner_le_norm e e₂
    exact (neg_le_neg this).trans (neg_abs_le (inner ℝ e e₂))
  have hne : 0 ≤ ‖e‖ := norm_nonneg e
  have hne₂ : 0 ≤ ‖e₂‖ := norm_nonneg e₂
  rw [h1]
  have h5 : δ * (‖a‖ * ‖e₂‖) ≤ δ * (‖a‖ * (σ * ‖a‖ / 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₂ hα.le) hδ.le
  have h6 : σ * (‖e‖ * ‖a‖) ≤ σ * (δ * ‖a‖ / 4 * ‖a‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hα.le) hσ.le
  have h7 : ‖e‖ * ‖e₂‖ ≤ (δ * ‖a‖ / 4) * (σ * ‖a‖ / 4) :=
    mul_le_mul he he₂ hne₂ (by positivity)
  have h8 : 0 < δ * σ * ‖a‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le, mul_le_mul_of_nonneg_left h3 hσ.le]

/-- If `x - y` is close to `δ a` and `x + y` is close to `σ a`, for positive `δ` and `σ`, then
`y` is shorter than `x`. -/
theorem norm_lt_norm_of_sub_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a x y : E} {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (ha : a ≠ 0)
    (he : ‖x - y - δ • a‖ ≤ δ * ‖a‖ / 4) (he₂ : ‖x + y - σ • a‖ ≤ σ * ‖a‖ / 4) : ‖y‖ < ‖x‖ := by
  have h := inner_pos_of_norm_le hδ hσ ha he he₂
  rw [add_sub_cancel, add_sub_cancel] at h
  have h1 : inner ℝ (x - y) (x + y) = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm x y]
    ring
  rw [h1] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg x) (by linarith)

/-- **Radial estimates near the axis.**  Let `ψ` be a map of `ℝ × ℂ` into the plane, of class
`C¹` on an open set `V` that contains `I × {0}` for a compact set `I`, which vanishes on
`I × {0}` and whose derivative in the direction of the plane is injective there.  Then on a
small disc, uniformly over `I`, the norm of `ψ (t, ·)` is comparable with the norm, and it
increases strictly along every ray. -/
theorem exists_radial_estimates {ψ : ℝ × ℂ → ℂ} {V : Set (ℝ × ℂ)} {I : Set ℝ}
    (hI : IsCompact I) (hV : IsOpen V) (hIV : ∀ t ∈ I, (t, (0 : ℂ)) ∈ V)
    (hψ : ∀ q ∈ V, ContDiffAt ℝ 1 ψ q) (h0 : ∀ t ∈ I, ψ (t, 0) = 0)
    (hinj : ∀ t ∈ I, ∀ v : ℂ, fderiv ℝ ψ (t, 0) (0, v) = 0 → v = 0) :
    ∃ s₁ μ K : ℝ, 0 < s₁ ∧ 0 < μ ∧ 0 < K ∧
      (∀ t ∈ I, ∀ w : ℂ, ‖w‖ ≤ s₁ → (t, w) ∈ V) ∧
      (∀ t ∈ I, ∀ w : ℂ, w ≠ 0 →
        StrictMonoOn (fun s : ℝ => ‖ψ (t, s • w)‖) {s | 0 ≤ s ∧ s * ‖w‖ ≤ s₁}) ∧
      (∀ t ∈ I, ∀ w : ℂ, ‖w‖ ≤ s₁ → ‖ψ (t, w)‖ ≤ K * ‖w‖) ∧
      (∀ t ∈ I, ∀ w : ℂ, ‖w‖ ≤ s₁ → μ * ‖w‖ ≤ ‖ψ (t, w)‖) := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, by simp, by simp, by simp, by simp⟩
  -- the derivative in the direction of the plane
  set D : ℝ × ℂ → (ℂ →L[ℝ] ℂ) := fun q =>
    (fderiv ℝ ψ q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) with hD
  have hDc : ∀ q ∈ V, ContinuousAt D q := by
    intro q hq
    have h1 : ContinuousAt (fderiv ℝ ψ) q :=
      ((hψ q hq).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact h1.clm_comp continuousAt_const
  have hD0c : ∀ t ∈ I, ContinuousAt (fun t : ℝ => D (t, 0)) t := by
    intro t ht
    exact ContinuousAt.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) (hDc (t, 0) (hIV t ht))
      (continuous_id.prodMk continuous_const).continuousAt
  have hDapply : ∀ t (v : ℂ), D (t, 0) v = fderiv ℝ ψ (t, 0) (0, v) := fun t v => rfl
  -- a lower bound for the derivative on the axis
  obtain ⟨m, hm, hmD⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ I, ∀ v : ℂ, m * ‖v‖ ≤ ‖D (t, 0) v‖ := by
    have hcomp : IsCompact (I ×ˢ sphere (0 : ℂ) 1) := hI.prod (isCompact_sphere 0 1)
    have hne : (I ×ˢ sphere (0 : ℂ) 1).Nonempty := by
      obtain ⟨t, ht⟩ := hIne
      exact ⟨(t, 1), ht, by simp⟩
    have hcont : ContinuousOn (fun p : ℝ × ℂ => ‖D (p.1, 0) p.2‖) (I ×ˢ sphere (0 : ℂ) 1) := by
      rintro ⟨t, u⟩ ⟨ht, -⟩
      have h1 : ContinuousAt (fun p : ℝ × ℂ => D (p.1, 0)) (t, u) :=
        ContinuousAt.comp (f := fun p : ℝ × ℂ => p.1) (g := fun t : ℝ => D (t, 0))
          (hD0c t ht) continuousAt_fst
      exact (h1.clm_apply continuousAt_snd).norm.continuousWithinAt
    obtain ⟨⟨t₀, u₀⟩, ⟨ht₀, hu₀⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont
    have hu₀' : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.1 hu₀
    refine ⟨‖D (t₀, 0) u₀‖, norm_pos_iff.2 fun h => ?_, fun t ht v => ?_⟩
    · have := hinj t₀ ht₀ u₀ h
      rw [this, norm_zero] at hu₀'
      exact zero_ne_one hu₀'
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
        have hmem : (t, (‖v‖⁻¹ : ℝ) • v) ∈ I ×ˢ sphere (0 : ℂ) 1 := by
          refine ⟨ht, mem_sphere_zero_iff_norm.2 ?_⟩
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
        have h1 : ‖D (t₀, 0) u₀‖ ≤ ‖D (t, 0) ((‖v‖⁻¹ : ℝ) • v)‖ := hmin hmem
        rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
        calc ‖D (t₀, 0) u₀‖ * ‖v‖ ≤ ‖v‖⁻¹ * ‖D (t, 0) v‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_right h1 hnv.le
          _ = ‖D (t, 0) v‖ := by field_simp
  -- an upper bound for the derivative on the axis
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, ∀ t ∈ I, ‖D (t, 0)‖ ≤ K₀ :=
    hI.exists_bound_of_continuousOn fun t ht => (hD0c t ht).continuousWithinAt
  have hK₀0 : 0 ≤ K₀ := by
    obtain ⟨t, ht⟩ := hIne
    exact (norm_nonneg _).trans (hK₀ t ht)
  -- a disc on which the derivative stays close to its value on the axis
  obtain ⟨s₁, hs₁, hs₁V⟩ : ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ t ∈ I, ∀ w : ℂ, ‖w‖ ≤ s₁ →
      (t, w) ∈ V ∧ ‖D (t, w) - D (t, 0)‖ < m / 4 := by
    set V₀ : Set (ℝ × ℂ) := V ∩ (fun q : ℝ × ℂ => ((q.1, 0) : ℝ × ℂ)) ⁻¹' V with hV₀
    have hV₀o : IsOpen V₀ := hV.inter (hV.preimage (continuous_fst.prodMk continuous_const))
    have hδc : ContinuousOn (fun q : ℝ × ℂ => ‖D q - D (q.1, 0)‖) V₀ := by
      rintro q ⟨hq, hq0⟩
      have h1 : ContinuousAt (fun q : ℝ × ℂ => D (q.1, 0)) q :=
        ContinuousAt.comp (f := fun q : ℝ × ℂ => ((q.1, 0) : ℝ × ℂ)) (hDc (q.1, 0) hq0)
          (continuous_fst.prodMk continuous_const).continuousAt
      exact ((hDc q hq).sub h1).norm.continuousWithinAt
    have hV'o : IsOpen (V₀ ∩ (fun q : ℝ × ℂ => ‖D q - D (q.1, 0)‖) ⁻¹' Iio (m / 4)) :=
      hδc.isOpen_inter_preimage hV₀o isOpen_Iio
    have hsub : I ×ˢ ({0} : Set ℂ) ⊆
        V₀ ∩ (fun q : ℝ × ℂ => ‖D q - D (q.1, 0)‖) ⁻¹' Iio (m / 4) := by
      rintro ⟨t, w⟩ ⟨ht, hw⟩
      have hw' : w = 0 := hw
      subst hw'
      refine ⟨⟨hIV t ht, hIV t ht⟩, ?_⟩
      show ‖D (t, 0) - D (t, 0)‖ < m / 4
      rw [sub_self, norm_zero]
      positivity
    obtain ⟨u, v, -, hvo, hIu, h0v, huv⟩ :=
      generalized_tube_lemma hI isCompact_singleton hV'o hsub
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hvo 0 (h0v rfl)
    refine ⟨ε / 2, by positivity, fun t ht w hw => ?_⟩
    have hmem : (t, w) ∈ u ×ˢ v :=
      ⟨hIu ht, hεv (mem_ball_zero_iff.2 (hw.trans_lt (half_lt_self hε)))⟩
    exact ⟨(huv hmem).1.1, (huv hmem).2⟩
  -- the Lipschitz estimate for `ψ (t, ·)` minus its linear part
  have hlip : ∀ t ∈ I, ∀ z z' : ℂ, ‖z‖ ≤ s₁ → ‖z'‖ ≤ s₁ →
      ‖(ψ (t, z') - D (t, 0) z') - (ψ (t, z) - D (t, 0) z)‖ ≤ m / 4 * ‖z' - z‖ := by
    intro t ht z z' hz hz'
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z : ℂ => ψ (t, z) - D (t, 0) z) (f' := fun z => D (t, z) - D (t, 0))
      (s := closedBall (0 : ℂ) s₁) (fun x hx => ?_) (fun x hx => ?_) (convex_closedBall 0 s₁)
      (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hz')
    · have hx' : ‖x‖ ≤ s₁ := mem_closedBall_zero_iff.1 hx
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ (t, x)) (t, x) :=
        ((hψ _ (hs₁V t ht x hx').1).differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasFDerivAt (fun z : ℂ => ψ (t, z)) (D (t, x)) x :=
        h1.comp x (hasFDerivAt_prodMk_right t x)
      exact (h2.sub (D (t, 0)).hasFDerivAt).hasFDerivWithinAt
    · exact (hs₁V t ht x (mem_closedBall_zero_iff.1 hx)).2.le
  have hlip0 : ∀ t ∈ I, ∀ z : ℂ, ‖z‖ ≤ s₁ → ‖ψ (t, z) - D (t, 0) z‖ ≤ m / 4 * ‖z‖ := by
    intro t ht z hz
    have h := hlip t ht 0 z (by rw [norm_zero]; exact hs₁.le) hz
    rwa [h0 t ht, map_zero, sub_zero, sub_zero, sub_zero] at h
  refine ⟨s₁, m / 2, K₀ + m / 4, hs₁, by positivity, by positivity,
    fun t ht w hw => (hs₁V t ht w hw).1, fun t ht w hw => ?_, fun t ht w hw => ?_,
    fun t ht w hw => ?_⟩
  · -- strict monotonicity along the ray of `w`
    rintro s ⟨hs0, hs1⟩ s' ⟨hs'0, hs'1⟩ hss'
    have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
    set a : ℂ := D (t, 0) w with ha
    have ham : m * ‖w‖ ≤ ‖a‖ := hmD t ht w
    have ha0 : a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) ham)
    have hz : ‖s • w‖ ≤ s₁ := by rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    have hz' : ‖s' • w‖ ≤ s₁ := by rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'0]
    have h1 := hlip t ht (s • w) (s' • w) hz hz'
    have h2 := hlip0 t ht (s • w) hz
    rw [map_smul, map_smul] at h1
    rw [map_smul] at h2
    have h3 : ‖s' • w - s • w‖ = (s' - s) * ‖w‖ := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hss')]
    have h4 : ‖s • w‖ = s * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    rw [h3] at h1
    rw [h4] at h2
    refine norm_lt_norm_of_sub_add (a := a) (δ := s' - s) (σ := s' + s) (sub_pos.2 hss')
      (add_pos_of_pos_of_nonneg (hs0.trans_lt hss') hs0) ha0 ?_ ?_
    · have e : ψ (t, s' • w) - ψ (t, s • w) - (s' - s) • a =
          ψ (t, s' • w) - s' • a - (ψ (t, s • w) - s • a) := by
        rw [sub_smul]
        abel
      rw [e]
      calc ‖ψ (t, s' • w) - s' • a - (ψ (t, s • w) - s • a)‖ ≤ m / 4 * ((s' - s) * ‖w‖) := h1
        _ ≤ (s' - s) * ‖a‖ / 4 := by nlinarith
    · have e : ψ (t, s' • w) + ψ (t, s • w) - (s' + s) • a =
          (ψ (t, s' • w) - s' • a - (ψ (t, s • w) - s • a)) +
            (2 : ℝ) • (ψ (t, s • w) - s • a) := by
        rw [add_smul, two_smul]
        abel
      rw [e]
      calc ‖ψ (t, s' • w) - s' • a - (ψ (t, s • w) - s • a) +
              (2 : ℝ) • (ψ (t, s • w) - s • a)‖
          ≤ ‖ψ (t, s' • w) - s' • a - (ψ (t, s • w) - s • a)‖ +
              ‖(2 : ℝ) • (ψ (t, s • w) - s • a)‖ := norm_add_le _ _
        _ ≤ m / 4 * ((s' - s) * ‖w‖) + 2 * (m / 4 * (s * ‖w‖)) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ ≤ (s' + s) * ‖a‖ / 4 := by nlinarith
  · -- the upper bound
    have h1 := hlip0 t ht w hw
    have h2 : ‖D (t, 0) w‖ ≤ K₀ * ‖w‖ :=
      ((D (t, 0)).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hK₀ t ht) (norm_nonneg w))
    calc ‖ψ (t, w)‖ = ‖(ψ (t, w) - D (t, 0) w) + D (t, 0) w‖ := by rw [sub_add_cancel]
      _ ≤ ‖ψ (t, w) - D (t, 0) w‖ + ‖D (t, 0) w‖ := norm_add_le _ _
      _ ≤ m / 4 * ‖w‖ + K₀ * ‖w‖ := add_le_add h1 h2
      _ = (K₀ + m / 4) * ‖w‖ := by ring
  · -- the lower bound
    have h1 := hlip0 t ht w hw
    have h2 := hmD t ht w
    have h3 : ‖D (t, 0) w‖ ≤ ‖ψ (t, w) - D (t, 0) w‖ + ‖ψ (t, w)‖ := by
      have := norm_sub_le (ψ (t, w)) (ψ (t, w) - D (t, 0) w)
      rwa [sub_sub_cancel, add_comm] at this
    have hnw : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith

/-! ### The comparison profile -/

/-- The cut-off function that is `0` on `(-∞, c']`, `1` on `[c'', ∞)` and affine in between. -/
noncomputable def cutoff (c' c'' x : ℝ) : ℝ := max 0 (min 1 ((x - c') / (c'' - c')))

/-- The cut-off function is non-negative. -/
theorem cutoff_nonneg (c' c'' x : ℝ) : 0 ≤ cutoff c' c'' x := le_max_left _ _

/-- The cut-off function is at most `1`. -/
theorem cutoff_le_one (c' c'' x : ℝ) : cutoff c' c'' x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The cut-off function vanishes on `(-∞, c']`. -/
theorem cutoff_of_le {c' c'' x : ℝ} (hc : c' < c'') (hx : x ≤ c') : cutoff c' c'' x = 0 := by
  have h : (x - c') / (c'' - c') ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 hc.le)
  exact max_eq_left ((min_le_right _ _).trans h)

/-- The cut-off function is `1` on `[c'', ∞)`. -/
theorem cutoff_of_ge {c' c'' x : ℝ} (hc : c' < c'') (hx : c'' ≤ x) : cutoff c' c'' x = 1 := by
  have h : 1 ≤ (x - c') / (c'' - c') := by
    rw [le_div_iff₀ (sub_pos.2 hc)]
    linarith
  rw [cutoff, min_eq_left h, max_eq_right zero_le_one]

/-- The cut-off function is monotone. -/
theorem monotone_cutoff {c' c'' : ℝ} (hc : c' < c'') : Monotone (cutoff c' c'') := by
  intro x y hxy
  have h : (x - c') / (c'' - c') ≤ (y - c') / (c'' - c') :=
    div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 hc.le)
  exact max_le_max le_rfl (min_le_min le_rfl h)

/-- The cut-off function is continuous. -/
theorem continuous_cutoff (c' c'' : ℝ) : Continuous (cutoff c' c'') :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

/-- The comparison profile built from a map `ψ` of `ℝ × ℂ` into the plane: near the axis it is
`‖ψ‖ / K`, outside the disc of radius `s₁` it is the norm, and in between it interpolates. -/
noncomputable def compareProfile (ψ : ℝ × ℂ → ℂ) (s₁ K c' c'' : ℝ) (t : ℝ) (w : ℂ) : ℝ :=
  if ‖w‖ ≤ s₁ then
    ‖ψ (t, w)‖ / K + cutoff c' c'' (‖ψ (t, w)‖ / K) * (‖w‖ - ‖ψ (t, w)‖ / K)
  else ‖w‖

section

variable {ψ : ℝ × ℂ → ℂ} {s₁ K c' c'' : ℝ}

/-- The comparison profile on the disc of radius `s₁`. -/
theorem compareProfile_of_le {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ s₁) :
    compareProfile ψ s₁ K c' c'' t w =
      ‖ψ (t, w)‖ / K + cutoff c' c'' (‖ψ (t, w)‖ / K) * (‖w‖ - ‖ψ (t, w)‖ / K) :=
  if_pos hw

/-- The comparison profile vanishes at the origin, where `ψ` vanishes. -/
theorem compareProfile_zero (hs₁ : 0 < s₁) {t : ℝ} (h0 : ψ (t, 0) = 0) :
    compareProfile ψ s₁ K c' c'' t 0 = 0 := by
  rw [compareProfile_of_le (by rw [norm_zero]; exact hs₁.le), h0]
  simp

/-- Outside the open disc of radius `s₁` the comparison profile is the norm. -/
theorem compareProfile_of_ge (hc : c' < c'') {t : ℝ} {w : ℂ}
    (hμ : ‖w‖ = s₁ → c'' ≤ ‖ψ (t, w)‖ / K) (hw : s₁ ≤ ‖w‖) :
    compareProfile ψ s₁ K c' c'' t w = ‖w‖ := by
  rcases eq_or_lt_of_le hw with h | h
  · rw [compareProfile_of_le h.symm.le, cutoff_of_ge hc (hμ h.symm)]
    ring
  · exact if_neg (not_le.2 h)

/-- The comparison profile is jointly continuous. -/
theorem continuous_compareProfile (hc : c' < c'')
    (hcont : ContinuousOn ψ {q | ‖q.2‖ ≤ s₁})
    (hμ : ∀ t w, ‖w‖ = s₁ → c'' ≤ ‖ψ (t, w)‖ / K) :
    Continuous fun q : ℝ × ℂ => compareProfile ψ s₁ K c' c'' q.1 q.2 := by
  have hF : ContinuousOn (fun q : ℝ × ℂ => ‖ψ q‖ / K) {q | ‖q.2‖ ≤ s₁} :=
    hcont.norm.div_const K
  have h1 : ContinuousOn (fun q : ℝ × ℂ =>
      ‖ψ q‖ / K + cutoff c' c'' (‖ψ q‖ / K) * (‖q.2‖ - ‖ψ q‖ / K)) {q | ‖q.2‖ ≤ s₁} :=
    hF.add (((continuous_cutoff c' c'').comp_continuousOn hF).mul
      ((continuous_norm.comp continuous_snd).continuousOn.sub hF))
  refine continuous_if_le (continuous_norm.comp continuous_snd) continuous_const h1
    (continuous_norm.comp continuous_snd).continuousOn ?_
  rintro ⟨t, w⟩ hq
  have hq' : ‖w‖ = s₁ := hq
  show ‖ψ (t, w)‖ / K + cutoff c' c'' (‖ψ (t, w)‖ / K) * (‖w‖ - ‖ψ (t, w)‖ / K) = ‖w‖
  rw [cutoff_of_ge hc (hμ t w hq')]
  ring

/-- The comparison profile increases strictly along every ray. -/
theorem strictMonoOn_compareProfile (hs₁ : 0 < s₁) (hK : 0 < K) (hc : c' < c'') {t : ℝ} {w : ℂ}
    (hw : w ≠ 0)
    (hmono : StrictMonoOn (fun s : ℝ => ‖ψ (t, s • w)‖) {s | 0 ≤ s ∧ s * ‖w‖ ≤ s₁})
    (hle : ∀ z : ℂ, ‖z‖ ≤ s₁ → ‖ψ (t, z)‖ ≤ K * ‖z‖)
    (hμ : ∀ z : ℂ, ‖z‖ = s₁ → c'' ≤ ‖ψ (t, z)‖ / K) :
    StrictMonoOn (fun s : ℝ => compareProfile ψ s₁ K c' c'' t (s • w)) (Ici 0) := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖s • w‖ = s * ‖w‖ := fun s hs => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  -- the two pieces
  have h1 : StrictMonoOn (fun s : ℝ => compareProfile ψ s₁ K c' c'' t (s • w))
      {s | 0 ≤ s ∧ s * ‖w‖ ≤ s₁} := by
    rintro s ⟨hs0, hs1⟩ s' ⟨hs'0, hs'1⟩ hss'
    have hz : ‖s • w‖ ≤ s₁ := by rwa [hnorm s hs0]
    have hz' : ‖s' • w‖ ≤ s₁ := by rwa [hnorm s' hs'0]
    show compareProfile ψ s₁ K c' c'' t (s • w) < compareProfile ψ s₁ K c' c'' t (s' • w)
    rw [compareProfile_of_le hz, compareProfile_of_le hz', hnorm s hs0, hnorm s' hs'0]
    have hf : ‖ψ (t, s • w)‖ / K < ‖ψ (t, s' • w)‖ / K :=
      div_lt_div_of_pos_right (hmono ⟨hs0, hs1⟩ ⟨hs'0, hs'1⟩ hss') hK
    have hσ : s * ‖w‖ < s' * ‖w‖ := mul_lt_mul_of_pos_right hss' hnw
    have hfσ : ‖ψ (t, s • w)‖ / K ≤ s * ‖w‖ := by
      rw [div_le_iff₀ hK, ← hnorm s hs0, mul_comm]
      exact hle _ hz
    have hχ : cutoff c' c'' (‖ψ (t, s • w)‖ / K) ≤ cutoff c' c'' (‖ψ (t, s' • w)‖ / K) :=
      monotone_cutoff hc hf.le
    have hχ0 := cutoff_nonneg c' c'' (‖ψ (t, s • w)‖ / K)
    have hχ'0 := cutoff_nonneg c' c'' (‖ψ (t, s' • w)‖ / K)
    have hχ'1 := cutoff_le_one c' c'' (‖ψ (t, s' • w)‖ / K)
    set f := ‖ψ (t, s • w)‖ / K
    set f' := ‖ψ (t, s' • w)‖ / K
    set χ := cutoff c' c'' f
    set χ' := cutoff c' c'' f'
    set d := min (f' - f) (s' * ‖w‖ - s * ‖w‖) with hd
    have hd0 : 0 < d := lt_min (sub_pos.2 hf) (sub_pos.2 hσ)
    have hd1 : d ≤ f' - f := min_le_left _ _
    have hd2 : d ≤ s' * ‖w‖ - s * ‖w‖ := min_le_right _ _
    nlinarith [mul_nonneg (sub_nonneg.2 hχ'1) (sub_nonneg.2 hd1),
      mul_nonneg hχ'0 (sub_nonneg.2 hd2), mul_nonneg (sub_nonneg.2 hχ) (sub_nonneg.2 hfσ)]
  have h2 : StrictMonoOn (fun s : ℝ => compareProfile ψ s₁ K c' c'' t (s • w))
      {s | s₁ ≤ s * ‖w‖} := by
    intro s hs s' hs' hss'
    have hs0 : 0 ≤ s := by
      by_contra hneg
      have hs1 : s₁ ≤ s * ‖w‖ := hs
      exact hs₁.not_ge (hs1.trans_lt (mul_neg_of_neg_of_pos (not_le.1 hneg) hnw)).le
    have hs'0 : 0 ≤ s' := hs0.trans hss'.le
    have hs1 : s₁ ≤ s * ‖w‖ := hs
    have hs'1 : s₁ ≤ s' * ‖w‖ := hs'
    show compareProfile ψ s₁ K c' c'' t (s • w) < compareProfile ψ s₁ K c' c'' t (s' • w)
    rw [compareProfile_of_ge hc (hμ _) (by rwa [hnorm s hs0]),
      compareProfile_of_ge hc (hμ _) (by rwa [hnorm s' hs'0]), hnorm s hs0, hnorm s' hs'0]
    exact mul_lt_mul_of_pos_right hss' hnw
  have h3 : IsGreatest {s | 0 ≤ s ∧ s * ‖w‖ ≤ s₁} (s₁ / ‖w‖) := by
    refine ⟨⟨by positivity, by rw [div_mul_cancel₀ _ hnw.ne']⟩, fun s hs => ?_⟩
    rw [le_div_iff₀ hnw]
    exact hs.2
  have h4 : IsLeast {s | s₁ ≤ s * ‖w‖} (s₁ / ‖w‖) := by
    refine ⟨by show s₁ ≤ s₁ / ‖w‖ * ‖w‖; rw [div_mul_cancel₀ _ hnw.ne'], fun s hs => ?_⟩
    rw [div_le_iff₀ hnw]
    exact hs
  refine (h1.union h2 h3 h4).mono fun s hs => ?_
  have hs0 : (0 : ℝ) ≤ s := hs
  rcases le_total (s * ‖w‖) s₁ with h | h
  · exact Or.inl ⟨hs0, h⟩
  · exact Or.inr h

/-- The sublevel sets of the comparison profile below the level `c'` are those of `‖ψ‖`. -/
theorem compareProfile_le_iff (hK : 0 < K) (hc : c' < c'') (hcs : c'' ≤ s₁) {t : ℝ} {w : ℂ}
    (hle : ‖w‖ ≤ s₁ → ‖ψ (t, w)‖ ≤ K * ‖w‖) {r : ℝ} (hr : r ≤ c') :
    compareProfile ψ s₁ K c' c'' t w ≤ r ↔ ‖w‖ ≤ s₁ ∧ ‖ψ (t, w)‖ ≤ K * r := by
  constructor
  · intro h
    by_cases hw : ‖w‖ ≤ s₁
    · refine ⟨hw, ?_⟩
      rw [compareProfile_of_le hw] at h
      have h1 : ‖ψ (t, w)‖ / K ≤ ‖w‖ := by
        rw [div_le_iff₀ hK, mul_comm]
        exact hle hw
      have h2 := cutoff_nonneg c' c'' (‖ψ (t, w)‖ / K)
      have h3 : ‖ψ (t, w)‖ / K ≤ r := by nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]
      rwa [div_le_iff₀ hK, mul_comm] at h3
    · exfalso
      have h1 : compareProfile ψ s₁ K c' c'' t w = ‖w‖ := if_neg hw
      rw [h1] at h
      linarith [not_le.1 hw]
  · rintro ⟨hw, h⟩
    have h1 : ‖ψ (t, w)‖ / K ≤ r := by rwa [div_le_iff₀ hK, mul_comm]
    rw [compareProfile_of_le hw, cutoff_of_le hc (h1.trans hr), zero_mul, add_zero]
    exact h1

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-! ### Pushing fibrewise maps of the plane along a tube -/

/-- The fibrewise push of a tube is continuous at the point `T i (t, w)` if the family is
continuous at `(t, w)`. -/
theorem continuousAt_fibrePush_apply (T : Tube L) {φ : Fin n → ℝ → ℂ → ℂ}
    (hφ : ∀ i t w, φ i (t + 2 * Real.pi) w = φ i t w) (i : Fin n) (t : ℝ) (w : ℂ)
    (hc : ContinuousAt (fun q : ℝ × ℂ => φ i q.1 q.2) (t, w)) :
    ContinuousAt (T.fibrePush φ) (T i (t, w)) := by
  have h1 : ContinuousAt (fun p : ℝ × ℂ => T i (p.1, φ i p.1 p.2)) (t, w) := by
    have h2 : ContinuousAt (fun p : ℝ × ℂ => (p.1, φ i p.1 p.2)) (t, w) :=
      continuousAt_fst.prodMk hc
    exact ContinuousAt.comp (f := fun p : ℝ × ℂ => (p.1, φ i p.1 p.2)) (x := ((t, w) : ℝ × ℂ))
      (T.continuous i).continuousAt h2
  have h3 : T.fibrePush φ ∘ T i = fun p : ℝ × ℂ => T i (p.1, φ i p.1 p.2) :=
    funext fun p => T.fibrePush_apply hφ i p.1 p.2
  rw [ContinuousAt]
  refine Filter.Tendsto.mono_left ?_ ((T.isOpenMap i).nhds_le (t, w))
  rw [Filter.tendsto_map'_iff, h3, T.fibrePush_apply hφ]
  exact h1

/-- The fibrewise push of a tube by a continuous family that is periodic in the circle coordinate
and is the identity outside the discs of radius `R i` is continuous. -/
theorem continuous_fibrePush [T2Space M] (T : Tube L) {φ : Fin n → ℝ → ℂ → ℂ}
    (hφ : ∀ i t w, φ i (t + 2 * Real.pi) w = φ i t w)
    (hc : ∀ i, Continuous fun q : ℝ × ℂ => φ i q.1 q.2) {R : Fin n → ℝ}
    (hR : ∀ i t w, R i ≤ ‖w‖ → φ i t w = w) : Continuous (T.fibrePush φ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    exact T.continuousAt_fibrePush_apply hφ i t w (hc i).continuousAt
  · have hC : IsClosed (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i))) :=
      (isCompact_iUnion fun i => T.isCompact_image_closedBall i (R i)).isClosed
    have hxC : x ∈ (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i)))ᶜ := by
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨i, p, -, hp⟩
      exact h ⟨i, p, hp⟩
    have heq : ∀ y ∈ (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i)))ᶜ,
        y = T.fibrePush φ y := by
      intro y hy
      refine (T.fibrePush_of_notMem hφ hR fun hy' => hy ?_).symm
      obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hy'
      exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, ball_subset_closedBall hp⟩, rfl⟩
    exact continuousAt_id.congr (Filter.eventuallyEq_of_mem (hC.isOpen_compl.mem_nhds hxC) heq)

/-- The fibrewise push of a tube by a continuous family of bijections of the plane that is
periodic in the circle coordinate and is the identity outside the discs of radius `R i` is a
homeomorphism of the ambient manifold. -/
theorem exists_homeomorph_fibrePush [T2Space M] (T : Tube L) {φ : Fin n → ℝ → ℂ → ℂ}
    (hφ : ∀ i t w, φ i (t + 2 * Real.pi) w = φ i t w)
    (hc : ∀ i, Continuous fun q : ℝ × ℂ => φ i q.1 q.2)
    (hbij : ∀ i t, Function.Bijective (φ i t)) {R : Fin n → ℝ}
    (hR : ∀ i t w, R i ≤ ‖w‖ → φ i t w = w) :
    ∃ h : M ≃ₜ M, ∀ x, h x = T.fibrePush φ x := by
  -- the inverse family
  set φ' : Fin n → ℝ → ℂ → ℂ := fun i t => (Equiv.ofBijective _ (hbij i t)).symm with hφ'def
  have h1 : ∀ i t w, φ i t (φ' i t w) = w := fun i t w =>
    (Equiv.ofBijective _ (hbij i t)).apply_symm_apply w
  have h2 : ∀ i t w, φ' i t (φ i t w) = w := fun i t w =>
    (Equiv.ofBijective _ (hbij i t)).symm_apply_apply w
  have hφ' : ∀ i t w, φ' i (t + 2 * Real.pi) w = φ' i t w := by
    intro i t w
    apply (hbij i t).1
    rw [h1, ← hφ i t, h1]
  have hleft : ∀ x, T.fibrePush φ' (T.fibrePush φ x) = x := by
    intro x
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      rw [T.fibrePush_apply hφ, T.fibrePush_apply hφ', h2]
    · rw [T.fibrePush_of_forall_ne φ fun i p hp => h ⟨i, p, hp⟩,
        T.fibrePush_of_forall_ne φ' fun i p hp => h ⟨i, p, hp⟩]
  have hright : ∀ x, T.fibrePush φ (T.fibrePush φ' x) = x := by
    intro x
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      rw [T.fibrePush_apply hφ', T.fibrePush_apply hφ, h1]
    · rw [T.fibrePush_of_forall_ne φ' fun i p hp => h ⟨i, p, hp⟩,
        T.fibrePush_of_forall_ne φ fun i p hp => h ⟨i, p, hp⟩]
  have hcont : Continuous (T.fibrePush φ) := T.continuous_fibrePush hφ hc hR
  -- the push is a closed map: it is the identity off a compact set
  have hclosed : IsClosedMap (T.fibrePush φ) := by
    intro F hF
    set K : Set M := ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i)) with hK
    set K' : Set M := (⋃ i, T i '' (univ ×ˢ ball (0 : ℂ) (R i)))ᶜ with hK'
    have hKc : IsCompact K := isCompact_iUnion fun i => T.isCompact_image_closedBall i (R i)
    have hK'c : IsClosed K' :=
      (isOpen_iUnion fun i => T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
    have hcover : ∀ x, x ∈ K ∨ x ∈ K' := by
      intro x
      by_cases hx : x ∈ K'
      · exact Or.inr hx
      · refine Or.inl ?_
        rw [hK', mem_compl_iff, not_not] at hx
        obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, ball_subset_closedBall hp⟩, rfl⟩
    have himage : T.fibrePush φ '' F = T.fibrePush φ '' (F ∩ K) ∪ F ∩ K' := by
      ext y
      constructor
      · rintro ⟨x, hxF, rfl⟩
        rcases hcover x with hx | hx
        · exact Or.inl ⟨x, ⟨hxF, hx⟩, rfl⟩
        · rw [T.fibrePush_of_notMem hφ hR hx]
          exact Or.inr ⟨hxF, hx⟩
      · rintro (⟨x, ⟨hxF, -⟩, rfl⟩ | ⟨hyF, hyK'⟩)
        · exact ⟨x, hxF, rfl⟩
        · exact ⟨y, hyF, T.fibrePush_of_notMem hφ hR hyK'⟩
    rw [himage]
    exact (((hKc.inter_left hF).image hcont).isClosed).union (hF.inter hK'c)
  let e : M ≃ M := ⟨T.fibrePush φ, T.fibrePush φ', hleft, hright⟩
  exact ⟨e.toHomeomorphOfContinuousClosed hcont hclosed, fun x => rfl⟩

/-! ### Radial maps of the plane with a prescribed norm -/

/-- The radial map of the plane with norm profile `P`: a point `w` goes to the point of its ray
that has norm `P w`. -/
noncomputable def radialOf (P : ℂ → ℝ) (w : ℂ) : ℂ := (P w / ‖w‖) • w

/-- A radial map fixes the origin. -/
theorem radialOf_zero (P : ℂ → ℝ) : radialOf P 0 = 0 := by simp [radialOf]

/-- The norm of the image of `w` under the radial map with profile `P` is `|P w|`, if `w ≠ 0`. -/
theorem norm_radialOf_of_ne {P : ℂ → ℝ} {w : ℂ} (hw : w ≠ 0) : ‖radialOf P w‖ = |P w| := by
  have h : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [radialOf, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h, div_mul_cancel₀ _ h.ne']

/-- The norm of the image of `w` under the radial map with profile `P` is `P w`, if `P` is
non-negative and vanishes at the origin. -/
theorem norm_radialOf {P : ℂ → ℝ} (h0 : P 0 = 0) {w : ℂ} (hP : 0 ≤ P w) :
    ‖radialOf P w‖ = P w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [radialOf_zero, norm_zero, h0]
  · rw [norm_radialOf_of_ne hw, abs_of_nonneg hP]

/-- A profile that vanishes at the origin and increases strictly along the rays is positive away
from the origin. -/
theorem profile_pos {P : ℂ → ℝ} (h0 : P 0 = 0)
    (hmono : ∀ w, w ≠ 0 → StrictMonoOn (fun s : ℝ => P (s • w)) (Ici 0)) {w : ℂ} (hw : w ≠ 0) :
    0 < P w := by
  have h := hmono w hw (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  simpa [h0] using h

/-- The radial map whose profile is continuous, vanishes at the origin, increases strictly along
every ray and is the norm far from the origin is a bijection of the plane. -/
theorem bijective_radialOf {P : ℂ → ℝ} (hc : Continuous P) (h0 : P 0 = 0)
    (hmono : ∀ w, w ≠ 0 → StrictMonoOn (fun s : ℝ => P (s • w)) (Ici 0))
    {R : ℝ} (hR : ∀ w, R ≤ ‖w‖ → P w = ‖w‖) : Function.Bijective (radialOf P) := by
  have hpos : ∀ w, w ≠ 0 → 0 < P w := fun w hw => profile_pos h0 hmono hw
  have hne : ∀ w, w ≠ 0 → radialOf P w ≠ 0 := by
    intro w hw h
    have h1 := norm_radialOf h0 (hpos w hw).le
    rw [h, norm_zero] at h1
    exact (hpos w hw).ne h1
  constructor
  · intro w w' h
    rcases eq_or_ne w 0 with rfl | hw
    · by_contra hw'
      rw [radialOf_zero] at h
      exact hne w' (Ne.symm hw') h.symm
    · have hw' : w' ≠ 0 := by
        rintro rfl
        rw [radialOf_zero] at h
        exact hne w hw h
      have hn : P w = P w' := by
        rw [← norm_radialOf h0 (hpos w hw).le, ← norm_radialOf h0 (hpos w' hw').le, h]
      have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hnw' : 0 < ‖w'‖ := norm_pos_iff.2 hw'
      -- `w'` is a positive multiple of `w`
      have hmul : w' = (‖w'‖ / ‖w‖) • w := by
        have h3 : (P w / ‖w‖) • w = (P w / ‖w'‖) • w' := by
          have h4 := h
          rw [radialOf, radialOf, ← hn] at h4
          exact h4
        have h5 : w' = (‖w'‖ / P w) • (P w / ‖w'‖) • w' := by
          rw [smul_smul]
          have : ‖w'‖ / P w * (P w / ‖w'‖) = 1 := by
            field_simp [(hpos w hw).ne', hnw'.ne']
          rw [this, one_smul]
        calc w' = (‖w'‖ / P w) • (P w / ‖w'‖) • w' := h5
          _ = (‖w'‖ / P w) • (P w / ‖w‖) • w := by rw [h3]
          _ = (‖w'‖ / ‖w‖) • w := by
            rw [smul_smul]
            congr 1
            field_simp [(hpos w hw).ne', hnw.ne']
      have hlam : 0 < ‖w'‖ / ‖w‖ := div_pos hnw' hnw
      have h6 : P ((1 : ℝ) • w) = P ((‖w'‖ / ‖w‖) • w) := by rw [one_smul, ← hmul, hn]
      have h7 : (1 : ℝ) = ‖w'‖ / ‖w‖ :=
        (hmono w hw).injOn (mem_Ici.2 zero_le_one) (mem_Ici.2 hlam.le) h6
      rw [hmul, ← h7, one_smul]
  · intro v
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨0, radialOf_zero P⟩
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      set S : ℝ := max 1 (R / ‖v‖) with hS
      have hS1 : 1 ≤ S := le_max_left _ _
      have hS0 : 0 ≤ S := zero_le_one.trans hS1
      have hg : ContinuousOn (fun s : ℝ => P (s • v)) (Icc 0 S) :=
        (hc.comp (continuous_id.smul continuous_const)).continuousOn
      have hgS : P (S • v) = S * ‖v‖ := by
        have h1 : ‖S • v‖ = S * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hS0]
        rw [hR _ (by rw [h1]; exact (div_le_iff₀ hnv).1 (le_max_right _ _)), h1]
      have hmem : ‖v‖ ∈ Icc (P ((0 : ℝ) • v)) (P (S • v)) := by
        rw [zero_smul, h0, hgS]
        exact ⟨hnv.le, le_mul_of_one_le_left hnv.le hS1⟩
      obtain ⟨s, ⟨hs0, -⟩, hs⟩ := intermediate_value_Icc hS0 hg hmem
      have hs' : P (s • v) = ‖v‖ := hs
      have hsne : s ≠ 0 := by
        rintro rfl
        rw [zero_smul, h0] at hs'
        exact hnv.ne hs'
      have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsne)
      refine ⟨s • v, ?_⟩
      rw [radialOf, hs', norm_smul, Real.norm_eq_abs, abs_of_pos hspos, smul_smul]
      have : ‖v‖ / (s * ‖v‖) * s = 1 := by field_simp
      rw [this, one_smul]

/-- The radial maps with a jointly continuous family of profiles that vanish at the origin form a
jointly continuous family. -/
theorem continuous_radialOf {X : Type*} [TopologicalSpace X] {P : X → ℂ → ℝ}
    (hc : Continuous fun q : X × ℂ => P q.1 q.2) (h0 : ∀ x, P x 0 = 0) :
    Continuous fun q : X × ℂ => radialOf (P q.1) q.2 := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨x, w⟩
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt]
    show Filter.Tendsto _ _ (𝓝 (radialOf (P x) 0))
    rw [radialOf_zero]
    have hb : ∀ q : X × ℂ, ‖radialOf (P q.1) q.2‖ ≤ |P q.1 q.2| := by
      intro q
      rcases eq_or_ne q.2 0 with hq | hq
      · rw [hq, radialOf_zero, norm_zero]
        exact abs_nonneg _
      · exact (norm_radialOf_of_ne hq).le
    have hlim : Filter.Tendsto (fun q : X × ℂ => |P q.1 q.2|) (𝓝 (x, 0)) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun q : X × ℂ => |P q.1 q.2|) (𝓝 (x, 0)) (𝓝 |P x 0|) :=
        (continuous_abs.comp hc).continuousAt
      rwa [h0, abs_zero] at h1
    exact squeeze_zero_norm hb hlim
  · have h1 : ContinuousAt (fun q : X × ℂ => P q.1 q.2 / ‖q.2‖) (x, w) :=
      hc.continuousAt.div (continuous_norm.comp continuous_snd).continuousAt
        (norm_ne_zero_iff.2 hw)
    exact h1.smul continuousAt_snd

/-- **Radial homeomorphisms along a tube.**  Let `P i t` be profiles of the plane, jointly
continuous and periodic in the circle coordinate `t`, that vanish at the origin, increase
strictly along every ray, and are the norm outside the disc of radius `R i`.  Then there is a
homeomorphism of the ambient manifold that fixes the link pointwise and carries, in the `i`-th
solid torus, the set `P i ≤ r` onto the solid torus of radius `r`. -/
theorem exists_homeomorph_radialOf [T2Space M] (T : Tube L) {P : Fin n → ℝ → ℂ → ℝ}
    (hper : ∀ i t w, P i (t + 2 * Real.pi) w = P i t w)
    (hc : ∀ i, Continuous fun q : ℝ × ℂ => P i q.1 q.2)
    (h0 : ∀ i t, P i t 0 = 0)
    (hmono : ∀ i t w, w ≠ 0 → StrictMonoOn (fun s : ℝ => P i t (s • w)) (Ici 0))
    {R : Fin n → ℝ} (hR : ∀ i t w, R i ≤ ‖w‖ → P i t w = ‖w‖) :
    ∃ h : M ≃ₜ M, (∀ i t, h (T i (t, 0)) = T i (t, 0)) ∧
      ∀ i r, h '' (T i '' {q | P i q.1 q.2 ≤ r}) = T i '' (univ ×ˢ closedBall (0 : ℂ) r) := by
  have hnonneg : ∀ i t w, 0 ≤ P i t w := by
    intro i t w
    rcases eq_or_ne w 0 with rfl | hw
    · rw [h0]
    · exact (profile_pos (h0 i t) (hmono i t) hw).le
  have hφper : ∀ i t w, radialOf (P i (t + 2 * Real.pi)) w = radialOf (P i t) w := by
    intro i t w
    rw [radialOf, radialOf, hper]
  have hφc : ∀ i, Continuous fun q : ℝ × ℂ => radialOf (P i q.1) q.2 := fun i =>
    continuous_radialOf (hc i) (h0 i)
  have hφbij : ∀ i t, Function.Bijective (radialOf (P i t)) := fun i t =>
    bijective_radialOf ((hc i).comp (continuous_const.prodMk continuous_id)) (h0 i t)
      (hmono i t) (hR i t)
  have hφR : ∀ i t w, R i ≤ ‖w‖ → radialOf (P i t) w = w := by
    intro i t w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact radialOf_zero _
    · rw [radialOf, hR i t w hw, div_self (norm_ne_zero_iff.2 hw0), one_smul]
  obtain ⟨h, hh⟩ := T.exists_homeomorph_fibrePush hφper hφc hφbij hφR
  refine ⟨h, fun i t => ?_, fun i r => ?_⟩
  · rw [hh, T.fibrePush_apply hφper, radialOf_zero]
  · ext y
    constructor
    · rintro ⟨_, ⟨⟨t, w⟩, hq, rfl⟩, rfl⟩
      rw [hh, T.fibrePush_apply hφper]
      refine ⟨(t, radialOf (P i t) w), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
      rw [norm_radialOf (h0 i t) (hnonneg i t w)]
      exact hq
    · rintro ⟨⟨t, w'⟩, ⟨-, hw'⟩, rfl⟩
      obtain ⟨w, rfl⟩ := (hφbij i t).2 w'
      refine ⟨T i (t, w), ⟨(t, w), ?_, rfl⟩, ?_⟩
      · show P i t w ≤ r
        rw [← norm_radialOf (h0 i t) (hnonneg i t w)]
        exact mem_closedBall_zero_iff.1 hw'
      · rw [hh, T.fibrePush_apply hφper]

/-! ### Shrinking a tube -/

/-- The profile of the shrinking maps: multiplication by `c` on `[0, 1]`, the identity on
`[2, ∞)`. -/
noncomputable def shrinkProfile (c s : ℝ) : ℝ := min s (max (c * s) (2 * s - 2))

/-- The profile of a shrinking map is strictly increasing. -/
theorem strictMono_shrinkProfile {c : ℝ} (hc : 0 < c) : StrictMono (shrinkProfile c) := by
  intro x y hxy
  exact min_lt_min hxy (max_lt_max (mul_lt_mul_of_pos_left hxy hc)
      (sub_lt_sub_right (mul_lt_mul_of_pos_left hxy zero_lt_two) _))

/-- The profile of the shrinking map with factor `c ≤ 1` takes the value `c` at `1`. -/
theorem shrinkProfile_one {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : shrinkProfile c 1 = c := by
  rw [shrinkProfile, mul_one, show (2 : ℝ) * 1 - 2 = 0 by norm_num, max_eq_left hc0.le,
    min_eq_right hc1]

/-- The profile of a shrinking map is the identity on `[2, ∞)`. -/
theorem shrinkProfile_of_two_le {c s : ℝ} (hs : 2 ≤ s) : shrinkProfile c s = s :=
  min_eq_left (le_max_of_le_right
      (le_sub_iff_add_le.2 ((add_le_add le_rfl hs).trans_eq (two_mul _).symm)))

/-- **Shrinking a tube.**  For radii `0 < c i ≤ 1` there is a homeomorphism of the ambient
manifold that fixes the link pointwise and carries the `i`-th solid torus of a tube onto the
solid torus of radius `c i` inside it. -/
theorem exists_homeomorph_shrink [T2Space M] (T : Tube L) {c : Fin n → ℝ} (hc0 : ∀ i, 0 < c i)
    (hc1 : ∀ i, c i ≤ 1) :
    ∃ h : M ≃ₜ M, (∀ i t, h (T i (t, 0)) = T i (t, 0)) ∧
      ∀ i, h '' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
        T i '' (univ ×ˢ closedBall (0 : ℂ) (c i)) := by
  obtain ⟨h, hL, himage⟩ := T.exists_homeomorph_radialOf
    (P := fun i _ w => shrinkProfile (c i) ‖w‖) (R := fun _ => 2) (fun _ _ _ => rfl)
    (fun i => by
      unfold shrinkProfile
      exact (continuous_norm.comp continuous_snd).min
        ((continuous_const.mul (continuous_norm.comp continuous_snd)).max
          ((continuous_const.mul (continuous_norm.comp continuous_snd)).sub continuous_const)))
    (fun i _ => by simp [shrinkProfile])
    (fun i _ w hw => by
      intro s hs s' hs' hss'
      have h0 : (0 : ℝ) ≤ s := hs
      have h0' : (0 : ℝ) ≤ s' := hs'
      show shrinkProfile (c i) ‖s • w‖ < shrinkProfile (c i) ‖s' • w‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_nonneg h0']
      exact strictMono_shrinkProfile (hc0 i)
        (mul_lt_mul_of_pos_right hss' (norm_pos_iff.2 hw)))
    (fun i _ w hw => shrinkProfile_of_two_le hw)
  refine ⟨h, hL, fun i => ?_⟩
  rw [← himage i (c i)]
  congr 2
  ext q
  have hiff : shrinkProfile (c i) ‖q.2‖ ≤ c i ↔ ‖q.2‖ ≤ 1 := by
    have h1 := (strictMono_shrinkProfile (hc0 i)).le_iff_le (a := ‖q.2‖) (b := 1)
    rwa [shrinkProfile_one (hc0 i) (hc1 i)] at h1
  simp only [mem_prod, mem_univ, true_and, mem_closedBall_zero_iff]
  exact hiff.symm

/-! ### The disc coordinate of a tube -/

/-- Each parametrization of a tube is smooth as a map of the vector space `ℝ × ℂ`. -/
private theorem contMDiff_vectorSpace (T : Tube L) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
  have h := T.contMDiff i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

/-- The differential of each parametrization of a tube is bijective. -/
private theorem bijective_mfderiv (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) := by
  have h2 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) := by
    have h := T.mfderiv_injective i p
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  set A : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p with hA
  have hA1 : Function.Injective A := h2
  exact ⟨hA1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) hfin).1 hA1⟩

/-- The disc coordinate of a point of the `i`-th solid torus of a tube: `T i (t, w) ↦ w`, and
`0` off the image of `T i`. -/
noncomputable def fibreCoord (T : Tube L) (i : Fin n) (x : M) : ℂ :=
  @dite ℂ (∃ p : ℝ × ℂ, T i p = x) (Classical.propDecidable _) (fun h => h.choose.2) fun _ => 0

/-- The disc coordinate of the point `T i (t, w)` is `w`. -/
theorem fibreCoord_apply (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.fibreCoord i (T i (t, w)) = w := by
  have h : ∃ p : ℝ × ℂ, T i p = T i (t, w) := ⟨(t, w), rfl⟩
  rw [fibreCoord, dif_pos h]
  exact T.disc_eq_of_apply_eq h.choose_spec

/-- The disc coordinate of a tube is smooth on the image of the tube. -/
theorem contMDiffAt_fibreCoord (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (T.fibreCoord i) (T i p) :=
  Manifold.contMDiffAt_of_comp_eventuallyEq (f' := Prod.snd) (by simp) (T.contMDiff_vectorSpace i p)
    (T.bijective_mfderiv i p) contDiff_snd.contMDiff.contMDiffAt
    (Filter.Eventually.of_forall fun z => T.fibreCoord_apply i z.1 z.2)

/-! ### The transition between two tubes of a link -/

/-- The disc coordinate with respect to the tube `T` of the points of the `i`-th solid torus of
the tube `T'`, as a function of the coordinates of `T'`. -/
noncomputable def transition (T T' : Tube L) (i : Fin n) (q : ℝ × ℂ) : ℂ :=
  T.fibreCoord i (T' i q)

/-- The transition between two tubes vanishes on the core. -/
theorem transition_zero (T T' : Tube L) (i : Fin n) (t : ℝ) : transition T T' i (t, 0) = 0 := by
  rw [transition, T'.core, ← T.core i t, fibreCoord_apply]

/-- The transition between two tubes is periodic in the circle coordinate. -/
theorem transition_add_int_mul (T T' : Tube L) (i : Fin n) (t : ℝ) (k : ℤ) (w : ℂ) :
    transition T T' i (t + k * (2 * Real.pi), w) = transition T T' i (t, w) := by
  rw [transition, transition, T'.apply_add_int_mul]

/-- A point of the tube `T'` that lies in the image of `T i` is the point of `T i` whose disc
coordinate is given by the transition. -/
theorem exists_apply_transition {T T' : Tube L} {i : Fin n} {q : ℝ × ℂ}
    (hq : ∃ p : ℝ × ℂ, T i p = T' i q) : ∃ θ : ℝ, T i (θ, transition T T' i q) = T' i q := by
  obtain ⟨⟨θ, v⟩, hp⟩ := hq
  refine ⟨θ, ?_⟩
  rw [transition, ← hp, fibreCoord_apply]

/-- The transition between two tubes is smooth where it is defined. -/
theorem contDiffAt_transition {T T' : Tube L} {i : Fin n} {q : ℝ × ℂ}
    (hq : ∃ p : ℝ × ℂ, T i p = T' i q) : ContDiffAt ℝ ∞ (transition T T' i) q := by
  obtain ⟨p, hp⟩ := hq
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (T.fibreCoord i) (T' i q) :=
    hp ▸ T.contMDiffAt_fibreCoord i p
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ (T.fibreCoord i ∘ T' i) q :=
    h1.comp q (T'.contMDiff_vectorSpace i q)
  exact contMDiffAt_iff_contDiffAt.1 h2

/-- The velocity of a component of the link, through the differential of a tube at the core. -/
theorem mfderiv_apply_one_zero (T : Tube L) (i : Fin n) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((1 : ℝ), (0 : ℂ)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => L i s) t (1 : ℝ) := by
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) :=
    (T.contMDiff_vectorSpace i (t, 0)).mdifferentiableAt (by simp)
  have hι : HasFDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (ContinuousLinearMap.inl ℝ ℝ ℂ) t :=
    hasFDerivAt_prodMk_left t (0 : ℂ)
  have hι' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun s : ℝ => ((s, 0) : ℝ × ℂ)) t :=
    hι.differentiableAt.mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T i ∘ fun s : ℝ => ((s, 0) : ℝ × ℂ)) t =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun s : ℝ => ((s, 0) : ℝ × ℂ)) t) :=
    mfderiv_comp t hT hι'
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun s : ℝ => ((s, 0) : ℝ × ℂ)) t =
      ContinuousLinearMap.inl ℝ ℝ ℂ := by
    rw [mfderiv_eq_fderiv]
    exact hι.fderiv
  have h3 : ∀ f g : ℝ → M, f = g → (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t (1 : ℝ) := by
    rintro f g rfl
    rfl
  rw [← h3 (T i ∘ fun s : ℝ => ((s, 0) : ℝ × ℂ)) (fun s : ℝ => L i s)
    (funext fun s => T.core i s), h1, h2]
  rfl

/-- On the core, the derivative of the transition between two tubes in the direction of the
plane is injective. -/
theorem eq_zero_of_fderiv_transition_eq_zero (T T' : Tube L) (i : Fin n) (t : ℝ) (v : ℂ)
    (h : fderiv ℝ (transition T T' i) (t, 0) (0, v) = 0) : v = 0 := by
  have hx : T i (t, 0) = T' i (t, 0) := by rw [T.core, T'.core]
  have hW : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (T.fibreCoord i) (T i (t, 0)) :=
    (T.contMDiffAt_fibreCoord i (t, 0)).mdifferentiableAt (by simp)
  have hW' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (T.fibreCoord i) (T' i (t, 0)) := hx ▸ hW
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) :=
    (T.contMDiff_vectorSpace i (t, 0)).mdifferentiableAt (by simp)
  have hT' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (t, 0) :=
    (T'.contMDiff_vectorSpace i (t, 0)).mdifferentiableAt (by simp)
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (T.fibreCoord i ∘ T i) (t, 0) =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (T.fibreCoord i) (T i (t, 0))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0)) := mfderiv_comp (t, 0) hW hT
  have e2 : T.fibreCoord i ∘ T i = Prod.snd := funext fun p => T.fibreCoord_apply i p.1 p.2
  have e3 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (Prod.snd : ℝ × ℂ → ℂ) (t, 0) =
      ContinuousLinearMap.snd ℝ ℝ ℂ := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.snd ℝ ℝ ℂ).fderiv
  have e4 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (T.fibreCoord i ∘ T' i) (t, 0) =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (T.fibreCoord i) (T' i (t, 0))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (t, 0)) := mfderiv_comp (t, 0) hW' hT'
  have e5 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (T.fibreCoord i ∘ T' i) (t, 0) =
      fderiv ℝ (transition T T' i) (t, 0) := mfderiv_eq_fderiv
  -- the differentials as linear maps between the model spaces
  have hB : ∀ x y : M, x = y → ∀ ξ : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (T.fibreCoord i) x ξ : ℂ) =
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (T.fibreCoord i) y ξ := by
    rintro x y rfl ξ
    rfl
  set A : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) with hA
  set A' : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (t, 0) with hA'
  set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (T.fibreCoord i) (T i (t, 0)) with hBdef
  set B' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (T.fibreCoord i) (T' i (t, 0)) with hB'def
  have hBB' : ∀ ξ, B ξ = B' ξ := hB _ _ hx
  have hBA : ∀ p : ℝ × ℂ, B (A p) = p.2 := by
    intro p
    rw [e2, e3] at e1
    exact (congrArg (fun φ : ℝ × ℂ →L[ℝ] ℂ => φ p) e1).symm
  have hBA' : B' (A' ((0 : ℝ), v)) = 0 := by
    rw [e5] at e4
    exact ((congrArg (fun φ : ℝ × ℂ →L[ℝ] ℂ => φ ((0 : ℝ), v)) e4).symm).trans h
  have hvel : A ((1 : ℝ), (0 : ℂ)) = A' ((1 : ℝ), (0 : ℂ)) :=
    (T.mfderiv_apply_one_zero i t).trans (T'.mfderiv_apply_one_zero i t).symm
  obtain ⟨⟨a, v'⟩, hav⟩ : ∃ p : ℝ × ℂ, A p = A' ((0 : ℝ), v) :=
    (T.bijective_mfderiv i (t, 0)).2 (A' ((0 : ℝ), v))
  have hv' : v' = 0 := by
    have h1 : B (A (a, v')) = v' := hBA (a, v')
    have h2 : B (A (a, v')) = 0 := by
      rw [hav]
      exact (hBB' _).trans hBA'
    exact h1.symm.trans h2
  subst hv'
  have h6 : ((a, (0 : ℂ)) : ℝ × ℂ) = a • ((1 : ℝ), (0 : ℂ)) := by
    ext <;> simp
  have h7 : A' (a, (0 : ℂ)) = A' ((0 : ℝ), v) := by
    calc A' (a, (0 : ℂ)) = a • A' ((1 : ℝ), (0 : ℂ)) := by rw [h6, map_smul]
      _ = a • A ((1 : ℝ), (0 : ℂ)) := by rw [hvel]
      _ = A (a, (0 : ℂ)) := by rw [h6, map_smul]
      _ = A' ((0 : ℝ), v) := hav
  have h8 : ((a, (0 : ℂ)) : ℝ × ℂ) = ((0 : ℝ), v) := (T'.bijective_mfderiv i (t, 0)).1 h7
  exact (congrArg Prod.snd h8).symm

/-! ### Comparing two tubes of a link -/

/-- **The transition between two tubes near the core.**  On a small disc, uniformly in the circle
coordinate, the points of the tube `T'` lie in the image of `T`, and the norm of their disc
coordinate with respect to `T` is comparable with their own disc coordinate and increases
strictly along the rays. -/
theorem exists_transition_estimates (T T' : Tube L) (i : Fin n) :
    ∃ s₁ μ K : ℝ, 0 < s₁ ∧ 0 < μ ∧ 0 < K ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ s₁ → ∃ p : ℝ × ℂ, T i p = T' i (t, w)) ∧
      (∀ (t : ℝ) (w : ℂ), w ≠ 0 →
        StrictMonoOn (fun s : ℝ => ‖transition T T' i (t, s • w)‖)
          {s | 0 ≤ s ∧ s * ‖w‖ ≤ s₁}) ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ s₁ → ‖transition T T' i (t, w)‖ ≤ K * ‖w‖) ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ s₁ → μ * ‖w‖ ≤ ‖transition T T' i (t, w)‖) := by
  have hV : IsOpen {q : ℝ × ℂ | ∃ p : ℝ × ℂ, T i p = T' i q} :=
    (T.isOpenMap i).isOpen_range.preimage (T'.continuous i)
  obtain ⟨s₁, μ, K, hs₁, hμ, hK, h1, h2, h3, h4⟩ :=
    exists_radial_estimates (ψ := transition T T' i)
      (V := {q | ∃ p : ℝ × ℂ, T i p = T' i q}) (I := Icc 0 (2 * Real.pi)) isCompact_Icc hV
      (fun t _ => ⟨(t, 0), by rw [T.core, T'.core]⟩)
      (fun q hq => (contDiffAt_transition hq).of_le (by exact_mod_cast le_top))
      (fun t _ => transition_zero T T' i t)
      (fun t _ v h => eq_zero_of_fderiv_transition_eq_zero T T' i t v h)
  refine ⟨s₁, μ, K, hs₁, hμ, hK, fun t w hw => ?_, fun t w hw => ?_, fun t w hw => ?_,
    fun t w hw => ?_⟩
  · obtain ⟨t₀, ht₀, k, rfl⟩ := exists_mem_Icc_add_int_mul t
    obtain ⟨p, hp⟩ := h1 t₀ ht₀ w hw
    exact ⟨p, by rw [T'.apply_add_int_mul]; exact hp⟩
  · obtain ⟨t₀, ht₀, k, rfl⟩ := exists_mem_Icc_add_int_mul t
    have h := h2 t₀ ht₀ w hw
    have e : (fun s : ℝ => ‖transition T T' i (t₀ + k * (2 * Real.pi), s • w)‖) =
        fun s : ℝ => ‖transition T T' i (t₀, s • w)‖ :=
      funext fun s => by rw [transition_add_int_mul]
    rw [e]
    exact h
  · obtain ⟨t₀, ht₀, k, rfl⟩ := exists_mem_Icc_add_int_mul t
    rw [transition_add_int_mul]
    exact h3 t₀ ht₀ w hw
  · obtain ⟨t₀, ht₀, k, rfl⟩ := exists_mem_Icc_add_int_mul t
    rw [transition_add_int_mul]
    exact h4 t₀ ht₀ w hw

/-- A small solid torus of the tube `T` is, in the coordinates of the tube `T'`, the set where
the transition is small. -/
theorem image_transition_le [T2Space M] (T T' : Tube L) (i : Fin n) {s₁ μ a : ℝ} (hs₁ : 0 < s₁)
    (hμ : 0 < μ) (hV : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ s₁ → ∃ p : ℝ × ℂ, T i p = T' i (t, w))
    (hge : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ s₁ → μ * ‖w‖ ≤ ‖transition T T' i (t, w)‖)
    (ha : a < μ * s₁) :
    T' i '' {q | ‖q.2‖ ≤ s₁ ∧ ‖transition T T' i q‖ ≤ a} =
      T i '' (univ ×ˢ closedBall (0 : ℂ) a) := by
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨hw, hq⟩, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_apply_transition (hV t w hw)
    exact ⟨(θ, transition T T' i (t, w)), ⟨mem_univ _, mem_closedBall_zero_iff.2 hq⟩, hθ⟩
  · rintro ⟨⟨τ, v⟩, ⟨-, hv⟩, rfl⟩
    have hva : ‖v‖ ≤ a := mem_closedBall_zero_iff.1 hv
    have ha0 : 0 ≤ a := (norm_nonneg v).trans hva
    set U₁ : Set ℂ := {z | T i (τ, z) ∈ T' i '' (univ ×ˢ ball (0 : ℂ) s₁)} with hU₁
    set U₂ : Set ℂ := {z | T i (τ, z) ∉ T' i '' (univ ×ˢ closedBall (0 : ℂ) s₁)} with hU₂
    have hcont : Continuous fun z : ℂ => T i (τ, z) :=
      (T.continuous i).comp (continuous_const.prodMk continuous_id)
    have hU₁o : IsOpen U₁ := (T'.isOpenMap i _ (isOpen_univ.prod isOpen_ball)).preimage hcont
    have hU₂o : IsOpen U₂ :=
      ((T'.isCompact_image_closedBall i s₁).isClosed.isOpen_compl).preimage hcont
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      rintro z ⟨q, ⟨-, hq⟩, hqz⟩ hz2
      exact hz2 ⟨q, ⟨mem_univ _, ball_subset_closedBall hq⟩, hqz⟩
    have hcover : closedBall (0 : ℂ) a ⊆ U₁ ∪ U₂ := by
      intro z hz
      by_cases h : T i (τ, z) ∈ T' i '' (univ ×ˢ closedBall (0 : ℂ) s₁)
      · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, hq⟩ := h
        have hw' : ‖w‖ ≤ s₁ := mem_closedBall_zero_iff.1 hw
        have hz' : transition T T' i (t, w) = z := by rw [transition, hq, fibreCoord_apply]
        have h1 := hge t w hw'
        rw [hz'] at h1
        have h2 : μ * ‖w‖ < μ * s₁ := lt_of_le_of_lt (h1.trans (mem_closedBall_zero_iff.1 hz)) ha
        exact Or.inl ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left h2 hμ.le)⟩,
          hq⟩
      · exact Or.inr h
    have hne : (closedBall (0 : ℂ) a ∩ U₁).Nonempty :=
      ⟨0, mem_closedBall_self ha0, ⟨(τ, 0), ⟨mem_univ _, mem_ball_self hs₁⟩,
        by rw [T'.core, T.core]⟩⟩
    have hpre : IsPreconnected (closedBall (0 : ℂ) a) := (convex_closedBall 0 a).isPreconnected
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, hq⟩ :=
      hpre.subset_left_of_subset_union hU₁o hU₂o hdisj hcover hne hv
    refine ⟨(t, w), ⟨(mem_ball_zero_iff.1 hw).le, ?_⟩, hq⟩
    show ‖transition T T' i (t, w)‖ ≤ a
    rw [transition, hq, fibreCoord_apply]
    exact hva

/-- **A small solid torus of one tube is carried onto a round solid torus of the other.**  For
two tubes `T` and `T'` of a link there are radii `a i` and `r i` in `(0, 1]` and a homeomorphism
of the ambient manifold that fixes the link pointwise and carries the solid torus of radius
`a i` of `T` onto the solid torus of radius `r i` of `T'`, for each component. -/
theorem exists_homeomorph_compare [T2Space M] (T T' : Tube L) :
    ∃ (h : M ≃ₜ M) (a r : Fin n → ℝ), (∀ i, 0 < a i ∧ a i ≤ 1) ∧ (∀ i, 0 < r i ∧ r i ≤ 1) ∧
      (∀ i t, h (T' i (t, 0)) = T' i (t, 0)) ∧
      ∀ i, h '' (T i '' (univ ×ˢ closedBall (0 : ℂ) (a i))) =
        T' i '' (univ ×ˢ closedBall (0 : ℂ) (r i)) := by
  choose s₁ μ K hs₁ hμ hK hV hmono hle hge using exists_transition_estimates T T'
  -- the constants of the comparison profile
  set K' : Fin n → ℝ := fun i => max (K i) 1 with hK'def
  have hK'1 : ∀ i, 1 ≤ K' i := fun i => le_max_right _ _
  have hK'0 : ∀ i, 0 < K' i := fun i => zero_lt_one.trans_le (hK'1 i)
  have hKK' : ∀ i, K i ≤ K' i := fun i => le_max_left _ _
  set c'' : Fin n → ℝ := fun i => μ i * s₁ i / K' i with hc''def
  set c' : Fin n → ℝ := fun i => c'' i / 2 with hc'def
  have hc''0 : ∀ i, 0 < c'' i := fun i => div_pos (mul_pos (hμ i) (hs₁ i)) (hK'0 i)
  have hc : ∀ i, c' i < c'' i := fun i => half_lt_self (hc''0 i)
  have hμK : ∀ i, μ i ≤ K i := by
    intro i
    have hn : ‖(s₁ i : ℂ)‖ = s₁ i := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs₁ i)]
    have h1 := hge i 0 (s₁ i : ℂ) hn.le
    have h2 := hle i 0 (s₁ i : ℂ) hn.le
    rw [hn] at h1 h2
    exact le_of_mul_le_mul_right (h1.trans h2) (hs₁ i)
  have hcs : ∀ i, c'' i ≤ s₁ i := by
    intro i
    show μ i * s₁ i / K' i ≤ s₁ i
    rw [div_le_iff₀ (hK'0 i)]
    nlinarith [hμK i, hKK' i, hs₁ i]
  set r : Fin n → ℝ := fun i => min (c' i) (1 / K' i) with hrdef
  have hr0 : ∀ i, 0 < r i := fun i =>
    lt_min (half_pos (hc''0 i)) (one_div_pos.2 (hK'0 i))
  have hrc : ∀ i, r i ≤ c' i := fun i => min_le_left _ _
  have hrK : ∀ i, K' i * r i ≤ 1 := by
    intro i
    have h1 : r i ≤ 1 / K' i := min_le_right _ _
    calc K' i * r i ≤ K' i * (1 / K' i) := mul_le_mul_of_nonneg_left h1 (hK'0 i).le
      _ = 1 := mul_one_div_cancel (hK'0 i).ne'
  have hr1 : ∀ i, r i ≤ 1 := by
    intro i
    nlinarith [hrK i, hK'1 i, hr0 i]
  have hrμ : ∀ i, K' i * r i < μ i * s₁ i := by
    intro i
    have h1 : K' i * r i ≤ K' i * c' i := mul_le_mul_of_nonneg_left (hrc i) (hK'0 i).le
    have h2 : K' i * c' i = μ i * s₁ i / 2 := by
      show K' i * (μ i * s₁ i / K' i / 2) = μ i * s₁ i / 2
      have hne : K' i ≠ 0 := (hK'0 i).ne'
      field_simp
    have h3 : 0 < μ i * s₁ i := mul_pos (hμ i) (hs₁ i)
    exact h1.trans_lt (h2.trans_lt (half_lt_self h3))
  have hle' : ∀ i t (z : ℂ), ‖z‖ ≤ s₁ i → ‖transition T T' i (t, z)‖ ≤ K' i * ‖z‖ :=
    fun i t z hz =>
      (hle i t z hz).trans (mul_le_mul_of_nonneg_right (hKK' i) (norm_nonneg z))
  have hsph : ∀ i t (z : ℂ), ‖z‖ = s₁ i → c'' i ≤ ‖transition T T' i (t, z)‖ / K' i := by
    intro i t z hz
    have h1 := hge i t z hz.le
    rw [hz] at h1
    exact div_le_div_of_nonneg_right h1 (hK'0 i).le
  have hcontψ : ∀ i, ContinuousOn (transition T T' i) {q | ‖q.2‖ ≤ s₁ i} := fun i q hq =>
    (contDiffAt_transition (hV i q.1 q.2 hq)).continuousAt.continuousWithinAt
  obtain ⟨h, hL, himage⟩ := T'.exists_homeomorph_radialOf
    (P := fun i => compareProfile (transition T T' i) (s₁ i) (K' i) (c' i) (c'' i)) (R := s₁)
    (fun i t w => by
      have h1 := transition_add_int_mul T T' i t 1 w
      simp only [Int.cast_one, one_mul] at h1
      simp only [compareProfile, h1])
    (fun i => continuous_compareProfile (hc i) (hcontψ i) (hsph i))
    (fun i t => compareProfile_zero (hs₁ i) (transition_zero T T' i t))
    (fun i t w hw => strictMonoOn_compareProfile (hs₁ i) (hK'0 i) (hc i) hw (hmono i t w hw)
      (hle' i t) (hsph i t))
    (fun i t w hw => compareProfile_of_ge (hc i) (hsph i t w) hw)
  refine ⟨h, fun i => K' i * r i, r, fun i => ⟨mul_pos (hK'0 i) (hr0 i), hrK i⟩,
    fun i => ⟨hr0 i, hr1 i⟩, hL, fun i => ?_⟩
  rw [← himage i (r i), ← image_transition_le T T' i (hs₁ i) (hμ i) (hV i) (hge i) (hrμ i)]
  congr 2
  ext q
  exact (compareProfile_le_iff (hK'0 i) (hc i) (hcs i) (hle' i q.1 q.2) (hrc i)).symm

/-- **Uniqueness of tubes, for the solid tori.**  For two tubes of a link in a Hausdorff
3-manifold there is a homeomorphism of the manifold that fixes the link pointwise and carries
each solid torus of the first tube onto the corresponding solid torus of the second. -/
theorem exists_homeomorph_solidTorus [T2Space M] (T T' : Tube L) :
    ∃ h : M ≃ₜ M, (∀ i t, h (L i t) = L i t) ∧
      ∀ i, h '' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
        T' i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
  obtain ⟨hB, a, r, ha, hr, hBL, hBimage⟩ := exists_homeomorph_compare T T'
  obtain ⟨hA, hAL, hAimage⟩ :=
    T.exists_homeomorph_shrink (c := a) (fun i => (ha i).1) fun i => (ha i).2
  obtain ⟨hC, hCL, hCimage⟩ :=
    T'.exists_homeomorph_shrink (c := r) (fun i => (hr i).1) fun i => (hr i).2
  refine ⟨(hA.trans hB).trans hC.symm, fun i t => ?_, fun i => ?_⟩
  · show hC.symm (hB (hA (L i t))) = L i t
    rw [← T.core i t, hAL, T.core i t, ← T'.core i t, hBL, hC.symm_apply_eq, hCL]
  · have h1 : ⇑((hA.trans hB).trans hC.symm) = hC.symm ∘ hB ∘ hA := rfl
    rw [h1, image_comp, image_comp, hAimage, hBimage, ← hCimage, ← image_comp,
      hC.symm_comp_self, image_id]

/-- The open tubular neighbourhood is the closed one without the boundary tori. -/
theorem openTube_eq_diff (T : Tube L) : T.openTube = T.closedTube \ ⋃ i, T.boundaryTorus i := by
  ext x
  rw [T.closedTube_eq]
  constructor
  · intro hx
    refine ⟨Or.inl hx, fun hx' => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    exact T.boundaryTorus_subset_exterior i hi hx
  · rintro ⟨hx | hx, hx'⟩
    · exact hx
    · exact absurd hx hx'

/-- **Uniqueness of tubes.**  For two tubular neighbourhoods of a link in a Hausdorff 3-manifold
there is a homeomorphism of the manifold that fixes the link pointwise and carries the closed
and the open neighbourhood, the exterior and each boundary torus of the first tube onto those of
the second. -/
theorem exists_homeomorph_image_eq [T2Space M] (T T' : Tube L) :
    ∃ h : M ≃ₜ M, (∀ x ∈ L.carrier, h x = x) ∧ h '' T.closedTube = T'.closedTube ∧
      h '' T.openTube = T'.openTube ∧ h '' T.exterior = T'.exterior ∧
      ∀ i, h '' T.boundaryTorus i = T'.boundaryTorus i := by
  obtain ⟨h, hL, hsolid⟩ := exists_homeomorph_solidTorus T T'
  have hclosed : h '' T.closedTube = T'.closedTube := by
    simp only [closedTube, image_iUnion, hsolid]
  have hfront : h '' (⋃ i, T.boundaryTorus i) = ⋃ i, T'.boundaryTorus i := by
    rw [← T.frontier_closedTube, ← T'.frontier_closedTube, ← hclosed, h.image_frontier]
  -- a homeomorphism that matches the solid tori and the unions of the boundary tori matches
  -- the boundary tori one by one
  have hsub : ∀ (S S' : Tube L) (g : M ≃ₜ M),
      (∀ i, g '' (S i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
        S' i '' (univ ×ˢ closedBall (0 : ℂ) 1)) →
      g '' (⋃ i, S.boundaryTorus i) = ⋃ i, S'.boundaryTorus i →
      ∀ i, g '' S.boundaryTorus i ⊆ S'.boundaryTorus i := by
    rintro S S' g hg hg' i _ ⟨x, hx, rfl⟩
    have h1 : g x ∈ ⋃ j, S'.boundaryTorus j := by
      rw [← hg']
      exact mem_image_of_mem g (mem_iUnion.2 ⟨i, hx⟩)
    have h2 : g x ∈ S' i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
      rw [← hg i]
      refine mem_image_of_mem g ?_
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
      exact ⟨q, ⟨mem_univ _, sphere_subset_closedBall hq⟩, rfl⟩
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, hq⟩ := mem_iUnion.1 h1
    obtain ⟨⟨t', w'⟩, -, hq'⟩ := h2
    obtain ⟨rfl, -, -⟩ := S'.injective (hq.trans hq'.symm)
    exact ⟨(t, w), ⟨mem_univ _, hw⟩, hq⟩
  have hbd : ∀ i, h '' T.boundaryTorus i = T'.boundaryTorus i := by
    intro i
    refine Subset.antisymm (hsub T T' h hsolid hfront i) fun y hy => ?_
    have hsi : ∀ S : Set M, h.symm '' (h '' S) = S := fun S => by
      rw [← image_comp, h.symm_comp_self, image_id]
    have h1 := hsub T' T h.symm (fun j => by rw [← hsolid j, hsi])
      (by rw [← hfront, hsi]) i
    exact ⟨h.symm y, h1 (mem_image_of_mem _ hy), h.apply_symm_apply y⟩
  have hopen : h '' T.openTube = T'.openTube := by
    rw [T.openTube_eq_diff, T'.openTube_eq_diff, image_sdiff h.injective, hclosed, hfront]
  refine ⟨h, fun x hx => ?_, hclosed, hopen, ?_, hbd⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact hL i t
  · rw [exterior, exterior, image_compl_eq h.bijective, hopen]

/-- **The exterior of a link does not depend on the tube.**  The exteriors of a link in a
Hausdorff 3-manifold with respect to two tubes are homeomorphic. -/
theorem nonempty_homeomorph_exterior [T2Space M] (T T' : Tube L) :
    Nonempty (T.exterior ≃ₜ T'.exterior) := by
  obtain ⟨h, -, -, -, hext, -⟩ := exists_homeomorph_image_eq T T'
  exact ⟨(h.image T.exterior).trans (Homeomorph.setCongr hext)⟩

end Knot.Tube
