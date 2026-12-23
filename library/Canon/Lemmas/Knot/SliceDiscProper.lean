/-
A knot is slice exactly when it is the boundary of a smooth disc properly embedded in the ball.
-/
import Canon.Lemmas.Knot.SliceDiscParam
import Canon.Lemmas.Knot.SliceDiscSurface
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Perturbation

/-!
# Slice knots and properly embedded discs

A disc is properly embedded in the four-ball when it meets the sphere in its boundary circle.  Such
a disc may be tangent to the sphere along parts of this circle.  Pulling its interior towards the
centre of the ball makes it leave the ball transversally, so its boundary is a slice knot.

## Main result

* `Knot.isSlice_iff_exists_properDisc`: the knots which bound such discs are the slice knots.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {d : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- A disc inside the ball whose boundary circle is the knot meets the sphere in the knot. -/
theorem SliceDisc.image_inter_sphere (hin : ∀ z, ‖z‖ < 1 → ‖d z‖ < 1)
    (hK : ∀ θ : ℝ, d (Complex.exp (θ * Complex.I)) = K 0 θ) :
    d '' closedBall 0 1 ⊆ closedBall 0 1 ∧ d '' closedBall 0 1 ∩ sphere 0 1 = d '' sphere 0 1 ∧
      d '' sphere 0 1 = Subtype.val '' K.carrier := by
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖d z‖ = 1 := fun z hz => by
    obtain ⟨θ, rfl⟩ := Complex.norm_eq_one_iff z |>.1 hz
    rw [hK]
    exact mem_sphere_zero_iff_norm.1 (K 0 θ).2
  refine ⟨?_, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    exacts [mem_closedBall_zero_iff.2 (hin z h).le, mem_closedBall_zero_iff.2 (hbd z h).le]
  · rintro _ ⟨⟨z, hz, rfl⟩, hx⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    exacts [absurd (mem_sphere_zero_iff_norm.1 hx) (hin z h).ne,
      mem_image_of_mem d (mem_sphere_zero_iff_norm.2 h)]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_image_of_mem d (sphere_subset_closedBall hz),
      mem_sphere_zero_iff_norm.2 (hbd z (mem_sphere_zero_iff_norm.1 hz))⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := Complex.norm_eq_one_iff z |>.1 (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨K 0 θ, mem_iUnion.2 ⟨0, θ, rfl⟩, (hK θ).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hy
    obtain rfl := Subsingleton.elim i 0
    exact ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ), hK θ⟩

/-- A disc in the ball which meets the sphere in its boundary circle is inside the ball off this
circle. -/
theorem SliceDisc.norm_lt_one (hi : InjOn d (closedBall 0 1))
    (hB : d '' closedBall 0 1 ⊆ closedBall 0 1)
    (hS : d '' closedBall 0 1 ∩ sphere 0 1 = d '' sphere 0 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖d z‖ < 1 := by
  have hzB : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  refine (mem_closedBall_zero_iff.1 (hB (mem_image_of_mem d hzB))).lt_of_ne fun h => ?_
  obtain ⟨w, hw, e⟩ := hS.subset ⟨mem_image_of_mem d hzB, mem_sphere_zero_iff_norm.2 h⟩
  rw [hi (sphere_subset_closedBall hw) hzB e] at hw
  exact hz.ne (mem_sphere_zero_iff_norm.1 hw)

/-- **Slice knots.**  A knot `K` of the three-sphere is slice if and only if it is the boundary of a
smooth disc `D` which is properly embedded in the ball: `D ∩ S³ = ∂D = K`. -/
theorem isSlice_iff_exists_properDisc :
    IsSlice K ↔ ∃ d : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ d ∧ InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z)) ∧
      d '' closedBall 0 1 ⊆ closedBall 0 1 ∧
      d '' closedBall 0 1 ∩ sphere 0 1 = d '' sphere 0 1 ∧
      d '' sphere 0 1 = Subtype.val '' K.carrier := by
  constructor
  · intro hK
    obtain ⟨d, hd, hdi, hdd, hdin, hdK, -⟩ := hK.exists_disc
    exact ⟨d, hd, hdi, hdd, SliceDisc.image_inter_sphere hdin hdK⟩
  rintro ⟨d, hd, hdi, hdd, hdB, hdS, hdK⟩
  have hin : ∀ z, ‖z‖ < 1 → ‖d z‖ < 1 := fun z => SliceDisc.norm_lt_one hdi hdB hdS
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖d z‖ = 1 := fun z hz =>
    mem_sphere_zero_iff_norm.1 (hdS.superset
      (mem_image_of_mem d (mem_sphere_zero_iff_norm.2 hz))).2
  have hrad : ∀ z, ‖z‖ = 1 → 0 ≤ ⟪d z, fderiv ℝ d z z⟫_ℝ := fun z hz =>
    SliceDisc.inner_fderiv_self_nonneg (hd.differentiable (by simp) z)
      (fun w hw => mem_closedBall_zero_iff.1 (hdB (mem_image_of_mem d hw))) hz (hbd z hz)
  -- bounds for the disc and its differential
  obtain ⟨c, hc, hcd⟩ := Skein.MullerSmoothing.exists_pos_mul_norm_sub_le
    (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall 0 1)
    (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) (by simp [interior_closedBall]))
    (hd.contDiffOn.of_le (by simp)) hdi fun p hp => by
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
        (by simp [interior_closedBall]) p hp) (hd.differentiable (by simp) p)]
      exact hdd p hp
  have hc' : ∃ c' > 0, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : ℂ, c' * ‖v‖ ≤ ‖fderiv ℝ d z v‖ := by
    obtain ⟨p, hp, hmin⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_sphere (0 : ℂ) 1)).exists_isMinOn
      (f := fun p : ℂ × ℂ => ‖fderiv ℝ d p.1 p.2‖) ⟨(0, 1), by simp⟩
      (((hd.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
        continuous_snd).norm.continuousOn
    refine ⟨‖fderiv ℝ d p.1 p.2‖, norm_pos_iff.2 fun h => ?_, fun z hz v => ?_⟩
    · have := hdd p.1 hp.1 (h.trans (map_zero _).symm)
      simpa [this] using hp.2
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
        have h := hmin (show (z, (‖v‖⁻¹ : ℝ) • v) ∈ closedBall (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 from
          ⟨hz, by simp [hv']⟩)
        have h' : ‖fderiv ℝ d p.1 p.2‖ ≤ ‖fderiv ℝ d z ((‖v‖⁻¹ : ℝ) • v)‖ := h
        rwa [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul,
          le_div_iff₀ (norm_pos_iff.2 hv)] at h'
  obtain ⟨c', hc', hcd'⟩ := hc'
  -- the pull towards the centre
  set g : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => (1 - ‖z‖ ^ 2) • d z with hgdef
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub (contDiff_norm_sq ℝ)).smul hd
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  obtain ⟨ε, hε, hεc, hεc', hε1⟩ : ∃ ε > 0, ε * M < c ∧ ε * M < c' ∧ ε < 1 := by
    have h : min (min c c' / (M + 1)) (1 / 2) * (M + 1) ≤ min c c' :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (div_mul_cancel₀ _ (by positivity)).le
    have h0 : 0 < min (min c c' / (M + 1)) (1 / 2) := by positivity
    exact ⟨_, h0, by linarith [min_le_left c c'], by linarith [min_le_right c c'],
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have hgL : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, ‖g z - g w‖ ≤ M * ‖z - w‖ :=
    fun z hz w hw => (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hg.differentiable (by simp) x) hM hw hz
  have hDd : ∀ z, HasFDerivAt (fun z => d z - ε • g z) (fderiv ℝ d z - ε • fderiv ℝ g z) z :=
    fun z => (hd.differentiable (by simp) z).hasFDerivAt.sub
      ((hg.differentiable (by simp) z).hasFDerivAt.const_smul ε)
  have hDbd : ∀ z, ‖z‖ = 1 → d z - ε • g z = d z := fun z hz => by simp [g, hz]
  refine isSlice_of_image_sphere (D := fun z => d z - ε • g z) isOpen_univ (subset_univ _)
    (hd.sub (hg.const_smul ε)).contDiffOn ?_ ?_ ?_ ?_ ?_
  · intro z hz w hw e
    have h1 : d z - d w = ε • (g z - g w) := by
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.1 e
    have h2 := hcd z hz w hw
    rw [h1, norm_smul, Real.norm_of_nonneg hε.le] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (hgL z hz w hw) hε.le)
    by_contra hne
    have h4 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  · intro z hz
    rw [(hDd z).fderiv, injective_iff_map_eq_zero]
    intro v hv
    have h1 : fderiv ℝ d z v = ε • fderiv ℝ g z v := sub_eq_zero.1 hv
    have h2 := hcd' z hz v
    rw [h1, norm_smul, Real.norm_of_nonneg hε.le] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left
      (((fderiv ℝ g z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg v)))
      hε.le)
    by_contra hne
    have h4 : 0 < ‖v‖ := norm_pos_iff.2 hne
    nlinarith
  · intro z hz
    have h1 : d z - ε • g z = (1 - ε * (1 - ‖z‖ ^ 2)) • d z := by
      simp only [g]
      rw [smul_smul, sub_smul (1 : ℝ), one_smul]
    have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
    show ‖d z - ε • g z‖ < 1
    rw [h1, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)).trans_lt (hin z hz) <;>
      nlinarith [sq_nonneg ‖z‖]
  · rw [← hdK]
    exact image_congr fun z hz => hDbd z (mem_sphere_zero_iff_norm.1 hz)
  · intro z hz
    have h1 : fderiv ℝ g z z = -(2 : ℝ) • d z := by
      have h := (((hasFDerivAt_id z).norm_sq.const_sub 1).smul
        (hd.differentiable (by simp) z).hasFDerivAt).fderiv
      refine (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A z) h).trans ?_
      simp [hz]
    have h2 : ‖d z‖ ^ 2 = 1 := by rw [hbd z hz, one_pow]
    rw [(hDd z).fderiv]
    show 0 < ⟪d z - ε • g z, fderiv ℝ d z z - ε • fderiv ℝ g z z⟫_ℝ
    rw [h1, hDbd z hz, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, h2]
    linarith [hrad z hz]

end Knot
