/-
Maps that carry a round sphere to itself and cross it positively.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.DiscTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Inverses near a round sphere

A smooth map `K` of `ℝ⁴` that maps the sphere of radius `a` injectively into itself, with
bijective derivatives there and with the norm increasing along the radii, maps it onto itself and
has near it a smooth inverse that keeps the two sides.

## Main results

* `FloerLinks.Ball.exists_inverse_near_sphere`: that inverse.
-/

open Set Function Metric Module Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- A point is as far from the sphere of radius `a` as its norm from `a`. -/
theorem exists_mem_sphere_dist_le {a : ℝ} (ha : 0 < a) (x : E₄) :
    ∃ y ∈ sphere (0 : E₄) a, dist x y ≤ |‖x‖ - a| := by
  by_cases hx : x = 0
  · refine ⟨a • EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
    · simp [norm_smul, abs_of_pos ha]
    · simp [hx, norm_smul, abs_of_pos ha]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨(a / ‖x‖) • x, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
  · rw [dist_eq_norm, show x - (a / ‖x‖) • x = (1 - a / ‖x‖) • x by module, norm_smul,
      Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul,
      div_mul_cancel₀ _ hn.ne', one_mul]

/-- An open set around the sphere of radius `a` contains a closed round shell around it. -/
theorem exists_shell_subset {a : ℝ} (ha : 0 < a) {O : Set E₄} (hO : IsOpen O)
    (hS : sphere (0 : E₄) a ⊆ O) :
    ∃ η > 0, η < a ∧ ∀ x : E₄, |‖x‖ - a| ≤ η → x ∈ O := by
  obtain ⟨η, hη, hηO⟩ := (isCompact_sphere (0 : E₄) a).exists_cthickening_subset_open hO hS
  refine ⟨min η (a / 2), lt_min hη (by linarith), (min_le_right _ _).trans_lt (by linarith),
    fun x hx => hηO ?_⟩
  obtain ⟨y, hy, hxy⟩ := exists_mem_sphere_dist_le ha x
  exact mem_cthickening_of_dist_le _ y _ _ hy (hxy.trans (hx.trans (min_le_left _ _)))

/-- Along a radius the squared norm of a differentiable map changes at twice the inner product of
its value with its derivative. -/
theorem hasDerivAt_norm_sq_radius {K : E₄ → E₄} {u : E₄} {r : ℝ}
    (hK : DifferentiableAt ℝ K (r • u)) :
    HasDerivAt (fun s : ℝ => ‖K (s • u)‖ ^ 2) (2 * ⟪K (r • u), fderiv ℝ K (r • u) u⟫) r := by
  have h1 : HasDerivAt (fun s : ℝ => s • u) u r := by
    simpa using (hasDerivAt_id r).smul_const u
  exact ((hK.hasFDerivAt.comp_hasDerivAt r h1)).norm_sq

/-- **Inverse near a round sphere.** -/
theorem exists_inverse_near_sphere {a : ℝ} (ha : 0 < a) {K : E₄ → E₄} (hK : ContDiff ℝ ∞ K)
    (hnorm : MapsTo K (sphere (0 : E₄) a) (sphere 0 a)) (hinj : InjOn K (sphere (0 : E₄) a))
    (hbij : ∀ x ∈ sphere (0 : E₄) a, Bijective (fderiv ℝ K x))
    (hrad : ∀ x ∈ sphere (0 : E₄) a, 0 < ⟪K x, fderiv ℝ K x x⟫) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : ℝ) (V : Set E₄) (T : E₄ → E₄), 0 < η ∧ IsOpen V ∧ sphere (0 : E₄) a ⊆ V ∧
      ContDiffOn ℝ ∞ T V ∧
      (∀ x ∈ V, K (T x) = x ∧ T x ≠ 0 ∧ |‖T x‖ - a| < δ ∧ (a ≤ ‖x‖ ↔ a ≤ ‖T x‖) ∧
        (‖x‖ = a ↔ ‖T x‖ = a)) ∧
      ∀ y : E₄, |‖y‖ - a| < η → K y ∈ V ∧ T (K y) = y := by
  have hev : ∀ x ∈ sphere (0 : E₄) a, ∃ u ∈ 𝓝 x, InjOn K u := fun x hx => by
    obtain ⟨Φ, hxΦ, hΦf⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hK.contMDiff)
      (by rw [mfderiv_eq_fderiv]; exact hbij x hx)
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.toPartialEquiv.injOn.congr hΦf.symm⟩
  obtain ⟨U₀, hU₀, hSU₀, hU₀inj⟩ := hinj.exists_isOpen_superset (isCompact_sphere 0 a)
    (fun x _ => hK.continuous.continuousAt) hev
  have hDc : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  obtain ⟨η₀, hη₀, hη₀a, hη₀O⟩ := exists_shell_subset ha
    ((hU₀.inter (isOpen_ne.preimage (ContinuousLinearMap.continuous_det.comp hDc))).inter
      (isOpen_lt continuous_const (hK.continuous.inner (𝕜 := ℝ) (hDc.clm_apply continuous_id))))
    (fun x hx => ⟨⟨hSU₀ hx, det_ne_zero_of_bijective (hbij x hx)⟩, hrad x hx⟩)
  set η := min η₀ δ with hηdef
  have hη : 0 < η := lt_min hη₀ hδ
  set U : Set E₄ := {y | |‖y‖ - a| < η} with hUdef
  have hU : IsOpen U := isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const
  have hUin : ∀ y ∈ U, y ∈ U₀ ∧ Bijective (fderiv ℝ K y) ∧ 0 < ⟪K y, fderiv ℝ K y y⟫ ∧
      y ≠ 0 := fun y hy => by
    have hy' : |‖y‖ - a| < η₀ := hy.trans_le (min_le_left _ _)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hη₀O y hy'.le
    refine ⟨h1, ((fderiv ℝ K y : E₄ →ₗ[ℝ] E₄).equivOfDetNeZero h2).bijective, h3, ?_⟩
    rintro rfl
    rw [norm_zero, zero_sub, abs_neg, abs_of_pos ha] at hy'
    exact hy'.not_gt hη₀a
  have hUinj : InjOn K U := hU₀inj.mono fun y hy => (hUin y hy).1
  -- the two sides
  have hside : ∀ y ∈ U, (a ≤ ‖K y‖ ↔ a ≤ ‖y‖) ∧ (‖K y‖ = a ↔ ‖y‖ = a) := fun y hy => by
    have hy0 := (hUin y hy).2.2.2
    set u := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hy0
    let h : ℝ → ℝ := fun s => ‖K (s • u)‖ ^ 2
    have hmem : ∀ s ∈ Ioo (a - η) (a + η), 0 < s ∧ s • u ∈ U := fun s hs => by
      have hs0 : 0 < s := by
        have h1 : η ≤ η₀ := min_le_left _ _
        linarith [hs.1]
      refine ⟨hs0, ?_⟩
      show |‖s • u‖ - a| < η
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hs0.le, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hmono : StrictMonoOn h (Ioo (a - η) (a + η)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (Continuous.continuousOn
        ((hK.continuous.comp (continuous_id.smul continuous_const)).norm.pow 2)) fun s hs => ?_
      rw [interior_Ioo] at hs
      obtain ⟨hs0, hsU⟩ := hmem s hs
      rw [(hasDerivAt_norm_sq_radius (hK.differentiable (by simp) _)).deriv]
      have h3 := (hUin _ hsU).2.2.1
      rw [map_smul, inner_smul_right] at h3
      exact mul_pos two_pos ((mul_pos_iff_of_pos_left hs0).1 h3)
    have hay : a ∈ Ioo (a - η) (a + η) := ⟨by linarith, by linarith⟩
    have hny : ‖y‖ ∈ Ioo (a - η) (a + η) := by
      have hy' := abs_lt.1 (show |‖y‖ - a| < η from hy)
      exact ⟨by linarith, by linarith⟩
    have hey : ‖y‖ • u = y := smul_inv_smul₀ (norm_ne_zero_iff.2 hy0) y
    have hea : ‖K (a • u)‖ = a := mem_sphere_zero_iff_norm.1
      (hnorm (by simp [norm_smul, hu, abs_of_pos ha]))
    have hhy : h ‖y‖ = ‖K y‖ ^ 2 := congrArg (fun z => ‖K z‖ ^ 2) hey
    have hha : h a = a ^ 2 := congrArg (· ^ 2) hea
    constructor
    · rw [← hmono.le_iff_le hay hny, hhy, hha]
      exact (pow_le_pow_iff_left₀ ha.le (norm_nonneg _) two_ne_zero).symm
    · rw [← hmono.injOn.eq_iff hny hay, hhy, hha]
      exact (sq_eq_sq₀ (norm_nonneg _) ha.le).symm
  -- the smooth inverse
  set V := K '' U with hVdef
  set T := invFunOn K U
  have hT : ∀ y ∈ U, T (K y) = y := fun y hy => hUinj.leftInvOn_invFunOn hy
  have hloc : ∀ y ∈ U, ∃ Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) E₄ E₄ ∞,
      y ∈ Φ.source ∧ EqOn K Φ Φ.source := fun y hy =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hK.contMDiff)
      (by rw [mfderiv_eq_fderiv]; exact (hUin y hy).2.1)
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨Φ, hyΦ, hΦ⟩ := hloc y hy
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hU.inter Φ.open_source) inter_subset_right).mem_nhds
        ⟨y, ⟨hy, hyΦ⟩, (hΦ hyΦ).symm⟩) ?_
    rintro _ ⟨z, ⟨hzU, hzΦ⟩, rfl⟩
    exact ⟨z, hzU, hΦ hzΦ⟩
  have hTs : ContDiffOn ℝ ∞ T V := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ := hloc y hy
    have hmem : K y ∈ Φ.target := hΦ hyΦ ▸ Φ.map_source hyΦ
    have hev : ∀ᶠ x in 𝓝 (K y), T x = Φ.invFun x := by
      have hc : ContinuousAt Φ.invFun (K y) :=
        (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hmem)).continuousAt
      have hyU : Φ.invFun (K y) = y := by rw [hΦ hyΦ]; exact Φ.left_inv hyΦ
      filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds (hyU.symm ▸ hy)),
        Φ.open_target.mem_nhds hmem] with x hxU hxT
      conv_lhs => rw [← Φ.right_inv hxT, ← hΦ (Φ.map_target hxT)]
      exact hT _ hxU
    exact ((contMDiffAt_iff_contDiffAt.1 (Φ.symm.contMDiffOn.contMDiffAt
      (Φ.open_target.mem_nhds hmem))).congr_of_eventuallyEq hev).contDiffWithinAt
  -- onto the sphere
  have hSU : sphere (0 : E₄) a ⊆ U := fun y hy => by
    show |‖y‖ - a| < η
    rw [mem_sphere_zero_iff_norm.1 hy, sub_self, abs_zero]
    exact hη
  have honto : sphere (0 : E₄) a ⊆ V := by
    intro x hx
    by_contra hxV
    have hpre : IsPreconnected (sphere (0 : E₄) a) :=
      isPreconnected_sphere (by rw [← Module.finrank_eq_rank']; simp) 0 a
    have hS0 : a • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ sphere (0 : E₄) a := by
      simp [norm_smul, abs_of_pos ha]
    obtain ⟨z, hzS, ⟨y, hy, rfl⟩, hzK⟩ := hpre V (K '' sphere 0 a)ᶜ hVo
      ((isCompact_sphere 0 a).image hK.continuous).isClosed.isOpen_compl
      (fun z _ => (em (z ∈ K '' sphere 0 a)).imp (fun h => image_mono hSU h) id)
      ⟨_, hnorm hS0, image_mono hSU ⟨_, hS0, rfl⟩⟩
      ⟨x, hx, fun h => hxV (image_mono hSU h)⟩
    exact hzK ⟨y, mem_sphere_zero_iff_norm.2
      ((hside y hy).2.1 (mem_sphere_zero_iff_norm.1 hzS)), rfl⟩
  refine ⟨η, V, T, hη, hVo, honto, hTs, ?_, fun y hy => ⟨⟨y, hy, rfl⟩, hT y hy⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [hT y hy]
  exact ⟨rfl, (hUin y hy).2.2.2, (show |‖y‖ - a| < η from hy).trans_le (min_le_right _ _),
    (hside y hy).1, (hside y hy).2⟩

end FloerLinks.Ball

end
