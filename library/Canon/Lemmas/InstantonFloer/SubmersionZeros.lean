/-
Smooth functions that vanish on the zeros of a submersion.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Functions that vanish on the zeros of a submersion

Near a zero of a submersion `g` between spaces of finite dimension, a smooth function `E` that
vanishes on the zeros of `g` is at most a multiple of `g`, and its changes are bounded by those of
`g` and by the product of the size of `g` and the distance.

## Main results

* `exists_norm_sub_le_of_zeros`: these two estimates.
-/

open Filter Metric Set
open scoped Topology

/-- A function of two variables that is zero when the first one is zero changes at most as much as
the first variable and as the product of its size and the change of the second one. -/
theorem exists_norm_sub_le_of_eventually_zero {G K F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : G × K → F} {k₀ : K} (hh : ContDiffAt ℝ 2 h (0, k₀))
    (h0 : ∀ᶠ k in 𝓝 k₀, h (0, k) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball (0 : G) r, ∀ z' ∈ ball (0 : G) r,
      ∀ k ∈ ball k₀ r, ∀ k' ∈ ball k₀ r,
        ‖h (z, k) - h (z', k')‖ ≤ C * (‖z - z'‖ + ‖z'‖ * ‖k - k'‖) := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ h) (0, k₀) := hh.fderiv_right (by norm_num)
  obtain ⟨L, t, ht, hL⟩ := hD.exists_lipschitzOnWith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ q in 𝓝 ((0 : G), k₀), ‖fderiv ℝ h q‖ ≤ M :=
    ⟨‖fderiv ℝ h (0, k₀)‖ + 1, hD.continuousAt.norm.eventually_le_const (lt_add_one _)⟩
  have hdiff : ∀ᶠ q in 𝓝 ((0 : G), k₀), DifferentiableAt ℝ h q :=
    (hh.eventually (by norm_num)).mono fun q hq => hq.differentiableAt (by norm_num)
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1
    ((hM.and hdiff).and (eventually_mem_set.2 ht))
  obtain ⟨r', hr', hrs'⟩ := Metric.eventually_nhds_iff_ball.1 h0
  have hball (z : G) (hz : z ∈ ball (0 : G) (min r r')) (k : K) (hk : k ∈ ball k₀ (min r r')) :
      (z, k) ∈ ball ((0 : G), k₀) r := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) hz, ball_subset_ball (min_le_left _ _) hk⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hrs _ (mem_ball_self hr)).1.1
  refine ⟨max M L, le_max_of_le_left hM0, min r r', lt_min hr hr',
    fun z hz z' hz' k hk k' hk' => ?_⟩
  have h1 : ‖h (z, k) - h (z', k)‖ ≤ M * ‖z - z'‖ := by
    have := (convex_ball ((0 : G), k₀) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun q hq => (hrs q hq).1.2) (fun q hq => (hrs q hq).1.1) (hball z' hz' k hk)
      (hball z hz k hk)
    simpa [Prod.norm_def] using this
  have h2 : ‖h (z', k) - h (z', k')‖ ≤ L * ‖z'‖ * ‖k - k'‖ := by
    refine (convex_ball k₀ (min r r')).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun k => h (z', k))
      (f' := fun k => (fderiv ℝ h (z', k)).comp (ContinuousLinearMap.inr ℝ G K))
      (fun q hq => ?_) (fun q hq => ?_) hk' hk
    · exact ((hrs _ (hball z' hz' q hq)).1.2.hasFDerivAt.comp q
        (hasFDerivAt_prodMk_right z' q)).hasFDerivWithinAt
    · have h3 : (fderiv ℝ h (0, q)).comp (ContinuousLinearMap.inr ℝ G K) = 0 := by
        have h4 : HasFDerivAt (fun k => h (0, k))
            ((fderiv ℝ h (0, q)).comp (ContinuousLinearMap.inr ℝ G K)) q :=
          (hrs _ (hball 0 (mem_ball_self (lt_min hr hr')) q hq)).1.2.hasFDerivAt.comp q
            (hasFDerivAt_prodMk_right 0 q)
        refine h4.unique ((hasFDerivAt_const (0 : F) q).congr_of_eventuallyEq ?_)
        filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (min_le_right r r') hq)] with k hk
        exact hrs' k hk
      have h5 : ‖fderiv ℝ h (z', q) - fderiv ℝ h (0, q)‖ ≤ L * ‖z'‖ := by
        have := hL.norm_sub_le (hrs _ (hball z' hz' q hq)).2
          (hrs _ (hball 0 (mem_ball_self (lt_min hr hr')) q hq)).2
        simpa [Prod.norm_def] using this
      calc ‖(fderiv ℝ h (z', q)).comp (ContinuousLinearMap.inr ℝ G K)‖
          = ‖(fderiv ℝ h (z', q) - fderiv ℝ h (0, q)).comp (ContinuousLinearMap.inr ℝ G K)‖ := by
            rw [ContinuousLinearMap.sub_comp, h3, sub_zero]
        _ ≤ ‖fderiv ℝ h (z', q) - fderiv ℝ h (0, q)‖ * ‖ContinuousLinearMap.inr ℝ G K‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ h (z', q) - fderiv ℝ h (0, q)‖ * 1 := by
            gcongr
            exact ContinuousLinearMap.norm_inr_le_one ℝ G K
        _ ≤ L * ‖z'‖ := by rwa [mul_one]
  calc ‖h (z, k) - h (z', k')‖ ≤ ‖h (z, k) - h (z', k)‖ + ‖h (z', k) - h (z', k')‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M * ‖z - z'‖ + L * ‖z'‖ * ‖k - k'‖ := add_le_add h1 h2
    _ ≤ max M L * ‖z - z'‖ + max M L * ‖z'‖ * ‖k - k'‖ := by
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = max M L * (‖z - z'‖ + ‖z'‖ * ‖k - k'‖) := by ring

/-- **Functions that vanish on the zeros of a submersion** `g`: near a zero of `g` they change at
most as much as `g` and as the product of the distance and the size of `g`. -/
theorem exists_norm_sub_le_of_zeros {P G F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : P → G} {E : P → F} {p₀ : P}
    (hg : ContDiffAt ℝ 2 g p₀) (hE : ContDiffAt ℝ 2 E p₀)
    (hs : Function.Surjective (fderiv ℝ g p₀)) (h0 : g p₀ = 0)
    (h : ∀ᶠ p in 𝓝 p₀, g p = 0 → E p = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ O in (𝓝 p₀).smallSets, ∀ p ∈ O, ∀ p' ∈ O,
      ‖E p‖ ≤ C * ‖g p‖ ∧ ‖E p - E p'‖ ≤ C * (‖g p - g p'‖ + ‖g p'‖ * ‖p - p'‖) := by
  set D := fderiv ℝ g p₀ with hD
  have hgD : HasFDerivAt g D p₀ := (hg.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨π', hπ'⟩ := (LinearMap.ker (D : P →ₗ[ℝ] G)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let π : P →L[ℝ] LinearMap.ker (D : P →ₗ[ℝ] G) := LinearMap.toContinuousLinearMap π'
  have hπ (v : LinearMap.ker (D : P →ₗ[ℝ] G)) : π v = v := LinearMap.congr_fun hπ' v
  have hinj : Function.Injective (D.prod π) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : D v = 0 := congrArg Prod.fst hv
    have h2 : π v = 0 := congrArg Prod.snd hv
    have h3 := hπ ⟨v, h1⟩
    exact congrArg Subtype.val (h3.symm.trans h2)
  have hsurj : Function.Surjective (D.prod π) := by
    rintro ⟨z, k⟩
    obtain ⟨v, hv⟩ := hs z
    refine ⟨v + ((k - π v : LinearMap.ker (D : P →ₗ[ℝ] G)) : P), Prod.ext ?_ ?_⟩
    · show D (v + _) = z
      rw [map_add, hv]
      exact add_eq_left.2 (k - π v).2
    · show π (v + _) = k
      rw [map_add, hπ, add_sub_cancel]
  let e : P ≃L[ℝ] G × LinearMap.ker (D : P →ₗ[ℝ] G) :=
    (LinearEquiv.ofBijective (D.prod π : P →ₗ[ℝ] _) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hΦ : ContDiffAt ℝ 2 (fun p => (g p, π p)) p₀ := hg.prodMk π.contDiff.contDiffAt
  have hΦ' : HasFDerivAt (fun p => (g p, π p)) (e : P →L[ℝ] _) p₀ := by
    have h1 := hgD.prodMk π.hasFDerivAt (x := p₀)
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have hΨ := hΦ.to_localInverse hΦ' two_ne_zero
  have hinv := (hΦ.hasStrictFDerivAt' hΦ' two_ne_zero).eventually_left_inverse
  have hinv' := (hΦ.hasStrictFDerivAt' hΦ' two_ne_zero).eventually_right_inverse
  change ∀ᶠ p in 𝓝 p₀, hΦ.localInverse hΦ' two_ne_zero (g p, π p) = p at hinv
  change ∀ᶠ q in 𝓝 (g p₀, π p₀), (g (hΦ.localInverse hΦ' two_ne_zero q),
    π (hΦ.localInverse hΦ' two_ne_zero q)) = q at hinv'
  have happ : hΦ.localInverse hΦ' two_ne_zero (g p₀, π p₀) = p₀ := hinv.self_of_nhds
  generalize hΦ.localInverse hΦ' two_ne_zero = Ψ at hΨ hinv hinv' happ
  rw [h0] at hΨ hinv' happ
  have hΨc : Tendsto Ψ (𝓝 (0, π p₀)) (𝓝 p₀) := by
    simpa only [ContinuousAt, happ] using hΨ.continuousAt
  have hzero : ∀ᶠ k in 𝓝 (π p₀), (E ∘ Ψ) (0, k) = 0 := by
    have h1 : Tendsto (fun k => ((0 : G), k)) (𝓝 (π p₀)) (𝓝 (0, π p₀)) :=
      (Continuous.prodMk_right (0 : G)).continuousAt
    filter_upwards [h1.eventually (hΨc.eventually h), h1.eventually hinv'] with k hk hk'
    exact hk (congrArg Prod.fst hk')
  obtain ⟨C, hC, r, hr, hCr⟩ := exists_norm_sub_le_of_eventually_zero
    (ContDiffAt.comp (0, π p₀) (by rwa [happ]) hΨ) hzero
  have hnear : ∀ᶠ p in 𝓝 p₀, g p ∈ ball (0 : G) r ∧ π p ∈ ball (π p₀) r ∧
      (E ∘ Ψ) (0, π p) = 0 := by
    refine (hg.continuousAt.eventually ?_).and (π.continuous.continuousAt.eventually
      ((eventually_mem_set.2 (ball_mem_nhds _ hr)).and hzero))
    exact h0 ▸ ball_mem_nhds _ hr
  refine ⟨C * max 1 ‖π‖, by positivity, ?_⟩
  rw [eventually_smallSets]
  refine ⟨_, hinv.and hnear, fun O hO p hp p' hp' => ?_⟩
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hO hp
  obtain ⟨hp1', hp2', hp3', -⟩ := hO hp'
  constructor
  · have h1 := hCr _ hp2 0 (mem_ball_self hr) _ hp3 _ hp3
    rw [hp4, sub_zero, sub_zero, norm_zero, zero_mul, add_zero, Function.comp_apply, hp1] at h1
    refine h1.trans ?_
    gcongr
    exact le_mul_of_one_le_right hC (le_max_left _ _)
  · have h1 := hCr _ hp2 _ hp2' _ hp3 _ hp3'
    rw [Function.comp_apply, Function.comp_apply, hp1, hp1'] at h1
    refine h1.trans ?_
    rw [mul_assoc, mul_add (max 1 ‖π‖)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
    · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    · calc ‖g p'‖ * ‖π p - π p'‖ ≤ ‖g p'‖ * (‖π‖ * ‖p - p'‖) := by
            gcongr
            exact map_sub π p p' ▸ π.le_opNorm _
        _ ≤ ‖g p'‖ * (max 1 ‖π‖ * ‖p - p'‖) := by
            gcongr
            exact le_max_right _ _
        _ = max 1 ‖π‖ * (‖g p'‖ * ‖p - p'‖) := by ring
