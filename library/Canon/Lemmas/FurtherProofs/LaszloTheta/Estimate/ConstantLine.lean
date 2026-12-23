/-
Functions with invariant norm and as many zeros as poles.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Degree

/-!
# Functions with invariant norm of degree zero

A meromorphic vector function on the upper half-plane whose norm is invariant under a marking and
which has as many zeros as poles stays on one line.  Otherwise, near some point `x₀`, the function
would exceed its component along its value at `x₀` by a larger factor on one circle than on a
smaller one.  Its tensor powers have multiples with few poles, all at `x₀`; for these the maximum
principle on the disc bounds the component on the small circle by that on the large one, and so the
norm on the small circle would be less than that on the large one, against the maximum principle
off the small disc.

## Main results

* `LaszloTheta.mul_eq_mul_of_degree_eq_zero`: such a function stays on one line.
-/

noncomputable section

open Set Filter Finsupp Function Metric
open scoped InnerProductSpace Manifold MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops

namespace LaszloTheta

variable {κ : Type*} [Fintype κ] {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → X}

/-- **A section of degree zero stays on one line.** -/
theorem mul_eq_mul_of_degree_eq_zero [CompactSpace X] [ConnectedSpace X] (hP : IsUniformisation h P)
    {ω : ℂ → EuclideanSpace ℂ κ} (hω : MeromorphicOn ω upperHalfPlaneSet)
    (hinv : ∀ y (z : ℍ), ‖ω (h y • z : ℍ)‖ = ‖ω z‖)
    (h0 : ∀ z : ℍ, meromorphicOrderAt ω z ≠ ⊤) {D : X →₀ ℤ}
    (hD : ∀ z : ℍ, (D (P z) : WithTop ℤ) ≤ meromorphicOrderAt ω z) (hdeg : D.degree = 0)
    {z x₀ : ℍ} (hz : AnalyticAt ℂ ω z) (hx₀ : AnalyticAt ℂ ω x₀) (hDx₀ : D (P x₀) = 0) (i j : κ) :
    ω z i * ω x₀ j = ω z j * ω x₀ i := by
  by_contra hne
  have hPx := (hP.mdifferentiableAt x₀).continuousAt
  set v₀ := ω x₀ with hv₀
  have hv₀0 : v₀ ≠ 0 := fun h => hne (by simp [h])
  -- near `x₀` the values are not multiples of `v₀`
  have hq : ∀ᶠ w in 𝓝[≠] (x₀ : ℂ), ω w i * v₀ j - ω w j * v₀ i ≠ 0 := by
    let L : EuclideanSpace ℂ κ →L[ℂ] ℂ :=
      v₀ j • EuclideanSpace.proj i - v₀ i • EuclideanSpace.proj j
    have hL : ∀ w, L (ω w) = ω w i * v₀ j - ω w j * v₀ i := fun w => by simp [L, mul_comm]
    have hm : MeromorphicOn (fun w => L (ω w)) upperHalfPlaneSet := fun w hw =>
      meromorphicAt_clm L (hω w hw)
    have h1 : meromorphicOrderAt (fun w => L (ω w)) z ≠ ⊤ := by
      rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z z.im_pos)]
      refine (ContinuousAt.eventually_ne (g := fun w => L (ω w))
        (L.continuous.continuousAt.comp hz.continuousAt) ?_).filter_mono nhdsWithin_le_nhds
      rwa [hL, sub_ne_zero]
    have h2 := hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos x₀.im_pos h1
    simpa only [hL] using (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm x₀ x₀.im_pos)).1 h2
  -- a disc on which all is well
  obtain ⟨U, hU, hinj⟩ := hP.injOn x₀
  have hgood : ∀ᶠ w in 𝓝 (x₀ : ℂ), (0 < w.im ∧ w ∈ U) ∧ AnalyticAt ℂ ω w ∧ D (P w) = 0 ∧
      ⟪v₀, ω w⟫_ℂ ≠ 0 ∧ (w ≠ x₀ → ω w i * v₀ j - ω w j * v₀ i ≠ 0) := by
    have h1 : ∀ᶠ w in 𝓝 (x₀ : ℂ), D (P w) = 0 := by
      filter_upwards [hPx.eventually_mem (D.support.finite_toSet.isClosed.isOpen_compl.mem_nhds
        (by simpa using hDx₀))] with w hw
      simpa using hw
    have h2 : ∀ᶠ w in 𝓝 (x₀ : ℂ), ⟪v₀, ω w⟫_ℂ ≠ 0 :=
      (continuousAt_const.inner hx₀.continuousAt).eventually_ne (inner_self_ne_zero.2 hv₀0)
    exact ((isOpen_upperHalfPlaneSet.eventually_mem x₀.im_pos).and hU).and
      (hx₀.eventually_analyticAt.and (h1.and (h2.and (eventually_nhdsWithin_iff.1 hq))))
  obtain ⟨R, hR, hRg⟩ := nhds_basis_closedBall.eventually_iff.1 hgood
  -- the ratio of the component along `v₀` to the whole
  let r : ℂ → ℝ := fun w => ‖⟪v₀, ω w⟫_ℂ‖ / (‖v₀‖ * ‖ω w‖)
  have hω0 : ∀ w ∈ closedBall (x₀ : ℂ) R, ω w ≠ 0 := fun w hw h => (hRg hw).2.2.2.1 (by simp [h])
  have hM : ∀ w ∈ closedBall (x₀ : ℂ) R, 0 < ‖v₀‖ * ‖ω w‖ := fun w hw =>
    mul_pos (norm_pos_iff.2 hv₀0) (norm_pos_iff.2 (hω0 w hw))
  have hr : ∀ w ∈ closedBall (x₀ : ℂ) R, ContinuousAt r w := fun w hw =>
    (continuousAt_const.inner (hRg hw).2.1.continuousAt).norm.div
      (continuousAt_const.mul (hRg hw).2.1.continuousAt.norm) (hM w hw).ne'
  have hrx : r x₀ = 1 := (div_eq_one_iff_eq (hM _ (mem_closedBall_self hR.le)).ne').2
    ((norm_inner_eq_norm_iff hv₀0 hv₀0).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩)
  have hr1 : ∀ w ∈ closedBall (x₀ : ℂ) R, w ≠ x₀ → r w < 1 := fun w hw hwx => by
    rw [div_lt_one (hM w hw)]
    refine lt_of_le_of_ne (norm_inner_le_norm _ _) fun heq => ?_
    obtain ⟨a, -, ha⟩ := (norm_inner_eq_norm_iff hv₀0 (hω0 w hw)).1 heq
    refine (hRg hw).2.2.2.2 hwx ?_
    simp [ha]
    ring
  obtain ⟨w₁, hw₁, hmax⟩ := (isCompact_sphere (x₀ : ℂ) R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hR.le) fun w hw =>
      (hr w (sphere_subset_closedBall hw)).continuousWithinAt
  set ρ := r w₁
  have hρ : ρ < 1 := hr1 w₁ (sphere_subset_closedBall hw₁) (ne_of_mem_sphere hw₁ hR.ne')
  obtain ⟨ρ', hρρ', hρ'⟩ := exists_between hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ'0 : 0 < ρ' := hρ0.trans_lt hρρ'
  obtain ⟨δ, hδ, hδR⟩ := nhds_basis_closedBall.eventually_iff.1
    (((hr x₀ (mem_closedBall_self hR.le)).eventually (lt_mem_nhds (hrx.symm ▸ hρ'))).and
      (ball_mem_nhds (x₀ : ℂ) hR))
  -- a section of a tensor power with few poles, all at `x₀`
  obtain ⟨c, hX⟩ : ∃ c, StableMappingClass.Moduli.HasSharpSeries X c :=
    ⟨_, StableMappingClass.Moduli.hasSharpSeries⟩
  set n := c.toNat
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := (δ / R) ^ n) (y := ρ / ρ') (by positivity)
    ((div_lt_one hρ'0).2 hρρ')
  obtain ⟨f, hT, hTinv, hTz⟩ := exists_smul_tensorPower hP hX hω hinv h0 hD m
    (E := m • D + single (P x₀) (n : ℤ)) (by
      rw [map_add, map_nsmul, degree_single, hdeg, smul_zero, zero_add]
      exact Int.self_le_toNat c)
  set T := fun z => f (P z) • tensorPower m (ω z)
  set S := toMeromorphicNFOn T upperHalfPlaneSet
  have hTa : ∀ w ∈ closedBall (x₀ : ℂ) R, w ≠ x₀ →
      AnalyticAt ℂ T w ∧ S w = T w ∧ AnalyticAt ℂ S w := fun w hw hwx => by
    have h1 : P x₀ ≠ P w := fun h => hwx (hinj (hRg hw).1.2 (mem_of_mem_nhds hU) h.symm)
    have h2 : AnalyticAt ℂ T w := by
      refine ((hTz ⟨w, (hRg hw).1.1⟩).2.2 ?_).smul (analyticAt_tensorPower m (hRg hw).2.1)
      simp [h1, (hRg hw).2.2.1]
    have h3 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hT (hRg hw).1.1
    rw [toMeromorphicNFAt_eq_self.2 h2.meromorphicNFAt] at h3
    exact ⟨h2, h3.eq_of_nhds, h2.congr h3.symm⟩
  have hinner : ∀ w, ‖⟪tensorPower m v₀, T w⟫_ℂ‖ = ‖f (P w)‖ * ‖⟪v₀, ω w⟫_ℂ‖ ^ m := fun w => by
    rw [inner_smul_right, inner_tensorPower, norm_mul, norm_pow]
  have hnorm : ∀ w, ‖v₀‖ ^ m * ‖T w‖ = ‖f (P w)‖ * (‖v₀‖ * ‖ω w‖) ^ m := fun w => by
    rw [norm_smul, norm_tensorPower]
    ring
  -- the component along the tensor power of `v₀`, holomorphic on the disc once corrected at `x₀`
  obtain ⟨u, hu, hTu⟩ := (le_meromorphicOrderAt_iff (n := -n) (hT x₀ x₀.im_pos)).1 (by
    refine le_trans (le_of_eq ?_) (hTz x₀).2.1
    simp [hDx₀])
  let V : ℂ → ℂ := update (fun w => (w - x₀) ^ n * ⟪tensorPower m v₀, S w⟫_ℂ) x₀
    ⟪tensorPower m v₀, u x₀⟫_ℂ
  have hV : ∀ w ≠ (x₀ : ℂ), V w = (w - x₀) ^ n * ⟪tensorPower m v₀, S w⟫_ℂ := fun w hw =>
    update_of_ne hw _ _
  have hVd : DiffContOnCl ℂ V (ball x₀ R) := by
    refine DifferentiableOn.diffContOnCl fun w hw => DifferentiableAt.differentiableWithinAt ?_
    rw [closure_ball _ hR.ne'] at hw
    by_cases hwx : w = x₀
    · have h1 : V =ᶠ[𝓝 (x₀ : ℂ)] fun w => innerSL ℂ (tensorPower m v₀) (u w) := by
        refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (by simp [V])
        filter_upwards [hTu, hT.toMeromorphicNFOn_eq_self_on_nhdsNE x₀.im_pos, self_mem_nhdsWithin]
          with w hw hw' hwx
        rw [hV w hwx, show S w = T w from hw', hw, inner_smul_right, zpow_neg, zpow_natCast,
          mul_inv_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.2 hwx))]
        rfl
      rw [hwx]
      exact ((innerSL ℂ (tensorPower m v₀)).differentiableAt.comp _
        hu.differentiableAt).congr_of_eventuallyEq h1
    · exact (((differentiableAt_id.sub_const _).pow n).mul
        ((innerSL ℂ (tensorPower m v₀)).differentiableAt.comp w
          (hTa w hw hwx).2.2.differentiableAt)).congr_of_eventuallyEq
            ((eventually_ne_nhds hwx).mono hV)
  -- comparison of the two circles
  obtain ⟨w₂, hw₂, hmax₂⟩ := (isCompact_sphere (x₀ : ℂ) R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hR.le) (f := fun w => ‖S w‖) fun w hw =>
      (hTa w (sphere_subset_closedBall hw)
        (ne_of_mem_sphere hw hR.ne')).2.2.continuousAt.norm.continuousWithinAt
  set μ := ‖S w₂‖
  have hV₂ : ∀ w ∈ closedBall (x₀ : ℂ) R, ‖V w‖ ≤ R ^ n * (ρ ^ m * (‖v₀‖ ^ m * μ)) := by
    intro w hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hVd (fun w hw => ?_)
      ((closure_ball (x₀ : ℂ) hR.ne').symm ▸ hw)
    rw [frontier_ball _ hR.ne'] at hw
    have hwc := sphere_subset_closedBall hw
    have hwx := ne_of_mem_sphere hw hR.ne'
    rw [hV w hwx, norm_mul, norm_pow, mem_sphere_iff_norm.1 hw, (hTa w hwc hwx).2.1, hinner]
    have h1 : ‖⟪v₀, ω w⟫_ℂ‖ ≤ ρ * (‖v₀‖ * ‖ω w‖) := (div_le_iff₀ (hM w hwc)).1 (hmax hw)
    have h2 : ‖T w‖ ≤ μ := (hTa w hwc hwx).2.1 ▸ hmax₂ hw
    gcongr R ^ n * ?_
    calc ‖f (P w)‖ * ‖⟪v₀, ω w⟫_ℂ‖ ^ m ≤ ‖f (P w)‖ * (ρ * (‖v₀‖ * ‖ω w‖)) ^ m := by gcongr
      _ = ρ ^ m * (‖v₀‖ ^ m * ‖T w‖) := by rw [hnorm, mul_pow ρ]; ring
      _ ≤ ρ ^ m * (‖v₀‖ ^ m * μ) := by gcongr
  have hδ₂ : ∀ w ∈ sphere (x₀ : ℂ) δ, δ ^ n * (ρ' ^ m * ‖S w‖) ≤ R ^ n * (ρ ^ m * μ) := by
    intro w hw
    have hwδ := hδR (sphere_subset_closedBall hw)
    have hwc := ball_subset_closedBall hwδ.2
    have hwx := ne_of_mem_sphere hw hδ.ne'
    have h1 : ρ' * (‖v₀‖ * ‖ω w‖) ≤ ‖⟪v₀, ω w⟫_ℂ‖ := (le_div_iff₀ (hM w hwc)).1 hwδ.1.le
    have h2 := hV₂ w hwc
    rw [hV w hwx, norm_mul, norm_pow, mem_sphere_iff_norm.1 hw, (hTa w hwc hwx).2.1, hinner] at h2
    rw [(hTa w hwc hwx).2.1]
    refine le_of_mul_le_mul_left ?_ (pow_pos (norm_pos_iff.2 hv₀0) m)
    calc ‖v₀‖ ^ m * (δ ^ n * (ρ' ^ m * ‖T w‖))
      _ = δ ^ n * (‖f (P w)‖ * (ρ' * (‖v₀‖ * ‖ω w‖)) ^ m) := by
          rw [mul_pow ρ', mul_left_comm ‖f (P w)‖, ← hnorm]; ring
      _ ≤ δ ^ n * (‖f (P w)‖ * ‖⟪v₀, ω w⟫_ℂ‖ ^ m) := by gcongr
      _ ≤ _ := h2
      _ = _ := by ring
  have hlt : R ^ n * ρ ^ m < δ ^ n * ρ' ^ m := by
    rwa [div_pow ρ ρ', div_pow δ R, div_lt_div_iff₀ (by positivity) (by positivity),
      mul_comm (ρ ^ m)] at hm
  have hμ : 0 < μ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun hμ0 => (hTz x₀).1 (meromorphicOrderAt_eq_top_iff.2 ?_)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (x₀ : ℂ) hR)] with w hwx hw
    have h1 := hV₂ w hw
    rw [← hμ0, mul_zero, mul_zero, mul_zero, hV w hwx, norm_mul, (hTa w hw hwx).2.1, hinner] at h1
    have h2 : ‖f (P w)‖ = 0 := by
      by_contra hf
      have h3 := norm_ne_zero_iff.2 (hRg hw).2.2.2.1
      have h4 := norm_ne_zero_iff.2 (pow_ne_zero n (sub_ne_zero.2 hwx))
      exact absurd h1 (not_le.2 (by positivity))
    simp [T, norm_eq_zero.1 h2]
  have hδ₃ : ∀ w ∈ sphere (x₀ : ℂ) δ, ‖S w‖ < μ := by
    intro w hw
    by_contra! hle
    have h1 : δ ^ n * (ρ' ^ m * μ) ≤ R ^ n * (ρ ^ m * μ) := le_trans (by gcongr) (hδ₂ w hw)
    rw [← mul_assoc, ← mul_assoc] at h1
    exact absurd (le_of_mul_le_mul_right h1 hμ) (not_le.2 hlt)
  -- the maximum principle off the small disc
  have hδR' : closedBall (x₀ : ℂ) δ ⊆ closedBall (x₀ : ℂ) R := fun w hw =>
    ball_subset_closedBall (hδR hw).2
  have hopen : IsOpen (P '' ball (x₀ : ℂ) δ) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨w, hw, rfl⟩
    exact hP.image_mem_nhds (z := ⟨w, (hRg (hδR' (ball_subset_closedBall hw))).1.1⟩)
      (isOpen_ball.mem_nhds hw)
  have hout : ∀ w ∈ closedBall (x₀ : ℂ) R, w ∉ ball (x₀ : ℂ) δ → P w ∉ P '' ball (x₀ : ℂ) δ := by
    rintro w hw hwδ ⟨v, hv, hvw⟩
    exact hwδ (hinj (hRg (hδR' (ball_subset_closedBall hv))).1.2 (hRg hw).1.2 hvw ▸ hv)
  have hw₂c := sphere_subset_closedBall hw₂
  have hw₂n : w₂ ∉ ball (x₀ : ℂ) δ := fun h => by
    have h1 := (hδR (ball_subset_closedBall h)).2
    rw [mem_sphere.1 hw₂] at h1
    exact lt_irrefl _ h1
  have hord : ∀ z : ℍ, P z ∉ P '' ball (x₀ : ℂ) δ → 0 ≤ meromorphicOrderAt T z := fun z hz => by
    have h1 : P x₀ ≠ P z := fun h => hz (h ▸ mem_image_of_mem P (mem_ball_self hδ))
    refine le_trans (le_of_eq ?_) (hTz z).2.1
    simp [h1]
  rcases eventually_eq_or_exists_frontier hP hT hTinv hopen (z₀ := ⟨w₂, (hRg hw₂c).1.1⟩) hord
    (hout w₂ hw₂c hw₂n) with ⟨a, ha⟩ | ⟨x, hx, hxz⟩
  · have h1 : ∀ w ∈ closedBall (x₀ : ℂ) R, w ≠ x₀ → S w = a := fun w hw hwx => by
      obtain ⟨h1, h2, -⟩ := hTa w hw hwx
      rw [h2]
      exact tendsto_nhds_unique (h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' ((ha ⟨w, (hRg hw).1.1⟩).mono fun v hv => hv.symm))
    obtain ⟨w₃, hw₃⟩ := (NormedSpace.sphere_nonempty (x := (x₀ : ℂ))).2 hδ.le
    have h2 := hδ₃ w₃ hw₃
    rw [h1 w₃ (hδR' (sphere_subset_closedBall hw₃)) (ne_of_mem_sphere hw₃ hδ.ne'),
      ← h1 w₂ hw₂c (ne_of_mem_sphere hw₂ hR.ne')] at h2
    exact lt_irrefl _ h2
  · have hcl : closure (P '' ball (x₀ : ℂ) δ) ⊆ P '' closedBall (x₀ : ℂ) δ :=
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn fun w hw =>
          (hP.mdifferentiableAt
            ⟨w, (hRg (hδR' hw)).1.1⟩).continuousAt.continuousWithinAt).isClosed
    obtain ⟨w, hw, rfl⟩ := hcl hx.1
    have h1 : w ∈ sphere (x₀ : ℂ) δ := by
      rw [← closedBall_sdiff_ball]
      refine ⟨hw, fun hb => hx.2 ?_⟩
      rw [hopen.interior_eq]
      exact mem_image_of_mem P hb
    exact absurd (hxz ⟨w, (hRg (hδR' hw)).1.1⟩ rfl) (not_le.2 (hδ₃ w h1))

end LaszloTheta
