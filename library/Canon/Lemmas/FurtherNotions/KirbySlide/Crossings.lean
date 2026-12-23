/-
The crossings of a tube with the spheres in the 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.RadialStrip

/-!
# The crossings of a tube with the spheres in the 1-handles

In an interval of parameters in which all parallels of a tube cross a sphere radially, the distance
from the centre of the foot has no critical point along the parallels.  So every parallel crosses
the sphere exactly once.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.hasDerivAt_radius`: the distance has no critical point.
* `FurtherNotions.RelativeHandlebody.Region.IsRadialZone.exists_mem_pages`,
  `FurtherNotions.RelativeHandlebody.Region.IsRadialZone.eq_of_mem_pages`: the crossings.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

open KirbySlide

variable {R : Region} {φ φ' : AttachingMap} {c σ σ' r s x s₁ s₂ s₁' s₂' : ℝ}
  {T : ℝ × ℝ × ℝ → R.Front}

/-- A point in the ball of a foot lies in the collar, and its distance from the centre is the
radius of the point of the front boundary. -/
theorem radius_eq_norm {x₀ y : R.Front} (hφ : φ ∈ R.feet) {v : Space} (hv : ‖v‖ < 2)
    (h : φ false v ∈ R.trace {y}) : v ∈ R.collar φ ∧ R.tube x₀ φ v = y ∧ R.radius y = ‖v‖ := by
  obtain ⟨h1, h2⟩ := (mem_trace_singleton_iff (x₀ := x₀)).1 h
  have h3 : 1 / 2 < ‖v‖ := by
    by_contra! h3
    exact h1.2 (mem_iUnion₂.2 ⟨φ, hφ, mem_iUnion.2 ⟨false, v, mem_closedBall_zero_iff.2 h3, rfl⟩⟩)
  have h4 : v ∈ R.collar φ := ⟨⟨h3, hv⟩, h1⟩
  exact ⟨h4, h2, by rw [← h2, radius_tube hφ h4]⟩

/-- If a tube is a cone over a rectangle near a parameter, then the distance from the centre of the
foot has no critical point there. -/
theorem hasDerivAt_radius (hφ : φ ∈ R.feet) (hT : IsTube (𝓡 3) T) (hr : r < 1) (hx : |x| ≤ r)
    {a κ : ℝ} {ρ : ℝ × ℝ → ℝ} (h : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), ContDiffAt ℝ ∞ ρ q ∧ 0 < ρ q ∧
      ∀ y, |y| ≤ r → ‖ρ q • (!₂[a + κ * y, -q.2, σ] : Space)‖ < 2 ∧
        φ false (ρ q • !₂[a + κ * y, -q.2, σ]) ∈ R.trace {T (q.1, y, q.2)}) :
    fderiv ℝ ρ (s, 0) (1, 0) ≠ 0 ∧ ∃ b ≠ 0,
      HasDerivAt (fun s => R.radius (T (s, x, 0))) (fderiv ℝ ρ (s, 0) (1, 0) * b) s := by
  let x₀ : R.Front := T (s, x, 0)
  set w : Space := !₂[a + κ * x, 0, σ]
  have hl : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto s
  have h1 : ∀ᶠ s' in 𝓝 s, 0 < ρ (s', 0) ∧ ρ (s', 0) • w ∈ R.collar φ ∧
      R.tube x₀ φ (ρ (s', 0) • w) = T (s', x, 0) ∧
        R.radius (T (s', x, 0)) = ‖ρ (s', 0) • w‖ := by
    filter_upwards [hl.eventually h] with s' hs'
    obtain ⟨h2, h3⟩ := hs'.2.2 x hx
    rw [neg_zero] at h2 h3
    exact ⟨hs'.2.1, radius_eq_norm hφ h2 h3⟩
  obtain ⟨-, hw, hwT, -⟩ := h1.self_of_nhds
  have h2 : HasDerivAt (fun s : ℝ => ρ (s, 0)) (fderiv ℝ ρ (s, 0) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) s
      (h.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
  refine ⟨fun h0 => ?_, ‖w‖, fun h => ne_zero_of_mem_shell hw.1 (by
    rw [norm_eq_zero.1 h, smul_zero]), (h2.mul_const _).congr_of_eventuallyEq
      (h1.mono fun s' hs' => ?_)⟩
  · let L : R.Front → Space := invFunOn (R.tube x₀ φ) (R.collar φ)
    have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (L ∘ T) (s, x, 0) := by
      refine (hT.isLocalDiffeomorphAt (s, x, 0) (hx.trans_lt hr) (by simp)).comp (𝓡 3) Space ?_
      rw [← hwT]
      exact Manifold.isLocalDiffeomorphAt_invFunOn (isOpen_collar hφ) (injOn_tube hφ) hw
        (isLocalDiffeomorphAt_tube hφ hw)
    have hi : Injective (fderiv ℝ (L ∘ T) (s, x, 0)) := by
      have h3 := (hL.mfderivToContinuousLinearEquiv (by simp)).injective
      rw [← ContinuousLinearEquiv.coe_coe, hL.mfderivToContinuousLinearEquiv_coe (by simp),
        mfderiv_eq_fderiv] at h3
      exact h3
    have h3 : HasDerivAt (fun s : ℝ => L (T (s, x, 0))) (fderiv ℝ (L ∘ T) (s, x, 0) (1, 0, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x, (0 : ℝ))) s
        (hL.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (x, (0 : ℝ))))
    have h4 : (fun s : ℝ => L (T (s, x, 0))) =ᶠ[𝓝 s] fun s => ρ (s, 0) • w := by
      filter_upwards [h1] with s' hs'
      rw [← hs'.2.2.1]
      exact (injOn_tube hφ).leftInvOn_invFunOn hs'.2.1
    have h5 := h3.unique ((h2.smul_const w).congr_of_eventuallyEq h4)
    rw [h0, zero_smul] at h5
    exact one_ne_zero (congrArg Prod.fst (hi (h5.trans (map_zero _).symm)))
  · show R.radius (T (s', x, 0)) = _
    rw [hs'.2.2.2, norm_smul, Real.norm_of_nonneg hs'.1.le]

namespace IsRadialZone

/-- In a zone the radius has no critical point along the parallels. -/
theorem exists_hasDerivAt (h : R.IsRadialZone φ c σ r T s₁ s₂) (hφ : φ ∈ R.feet)
    (hT : IsTube (𝓡 3) T) (hr : r < 1) (hs : s ∈ Icc s₁ s₂) (hx : |x| ≤ r) :
    ∃ u ≠ 0, HasDerivAt (fun s => R.radius (T (s, x, 0))) u s := by
  obtain ⟨a, κ, ρ, -, -, hev, -⟩ := h
  obtain ⟨h1, b, h2, h3⟩ := hasDerivAt_radius hφ hT hr hx
    (nhds_le_nhdsSet (mk_mem_prod hs (mem_singleton (0 : ℝ))) hev)
  exact ⟨_, mul_ne_zero h1 h2, h3⟩

/-- Every parallel crosses the sphere in a zone. -/
theorem exists_mem_pages (h : R.IsRadialZone φ c σ r T s₁ s₂) (hφ : φ ∈ R.feet)
    (hs : s₁ ≤ s₂) (hx : |x| ≤ r) : ∃ s ∈ Ioo s₁ s₂, T (s, x, 0) ∈ R.pages {c} := by
  obtain ⟨a, κ, ρ, -, -, hev, hsides⟩ := h
  have hev : ∀ s ∈ Icc s₁ s₂, _ := fun s hs =>
    (hev.self_of_nhdsSet (s, 0) (mk_mem_prod hs (mem_singleton (0 : ℝ))))
  set w : Space := !₂[a + κ * x, 0, σ]
  have hw : ∀ s ∈ Icc s₁ s₂, ‖ρ (s, 0) • w‖ < 2 ∧ φ false (ρ (s, 0) • w) ∈ R.trace {T (s, x, 0)} :=
    fun s hs => by
      have h2 := (hev s hs).2.2 x hx
      rwa [neg_zero] at h2
  have hc : ContinuousOn (fun s : ℝ => ‖ρ (s, 0) • w‖) (Icc s₁ s₂) := fun s hs =>
    ((ContinuousAt.comp (f := fun s : ℝ => (s, (0 : ℝ))) (hev s hs).1.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt).smul
        continuousAt_const).norm.continuousWithinAt
  obtain ⟨s, hs', e⟩ : c ∈ (fun s : ℝ => ‖ρ (s, 0) • w‖) '' Ioo s₁ s₂ := by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := mul_neg_iff.1 (hsides x hx)
    · exact intermediate_value_Ioo' hs hc ⟨sub_neg.1 h2, sub_pos.1 h1⟩
    · exact intermediate_value_Ioo hs hc ⟨sub_neg.1 h1, sub_pos.1 h2⟩
  obtain ⟨h1, h2⟩ := hw s (Ioo_subset_Icc_self hs')
  obtain ⟨h3, h4, -⟩ := radius_eq_norm (x₀ := T (s, x, 0)) hφ h1 h2
  refine ⟨s, hs', ?_⟩
  rw [← h4, ← show ‖ρ (s, 0) • w‖ = c from e]
  exact tube_mem_pages hφ h3

/-- A parallel crosses the sphere only once in two zones with a common parameter. -/
theorem eq_of_mem_pages (h : R.IsRadialZone φ c σ r T s₁ s₂) (hφ : φ ∈ R.feet)
    (h' : R.IsRadialZone φ' c σ' r T s₁' s₂') (hφ' : φ' ∈ R.feet) (hT : IsTube (𝓡 3) T)
    (hr : r < 1) (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hs : s ∈ Icc s₁ s₂) (hs' : s ∈ Icc s₁' s₂')
    (hx : |x| ≤ r) {y y' : ℝ} (hy : y ∈ Icc s₁ s₂) (hy' : y' ∈ Icc s₁' s₂')
    (hyc : T (y, x, 0) ∈ R.pages {c}) (hyc' : T (y', x, 0) ∈ R.pages {c}) : y = y' := by
  have key : ∀ z ∈ uIcc y y', ∃ u ≠ 0, HasDerivAt (fun s => R.radius (T (s, x, 0))) u z :=
    fun z hz => by
      obtain hz | hz := (uIcc_subset_uIcc_union_uIcc (b := s)) hz
      · exact h.exists_hasDerivAt hφ hT hr (uIcc_subset_Icc hy hs hz) hx
      · exact h'.exists_hasDerivAt hφ' hT hr (uIcc_subset_Icc hs' hy' hz) hx
  have e : R.radius (T (y, x, 0)) = R.radius (T (y', x, 0)) := by
    rw [radius_eq hc hyc, radius_eq hc hyc']
  by_contra hne
  have hcont : ContinuousOn (fun s => R.radius (T (s, x, 0))) (uIcc y y') := fun z hz =>
    (key z hz).choose_spec.2.continuousAt.continuousWithinAt
  obtain ⟨z, hz, hd⟩ : ∃ z ∈ uIcc y y', deriv (fun s => R.radius (T (s, x, 0))) z = 0 := by
    obtain hlt | hlt := lt_or_gt_of_ne hne
    · rw [uIcc_of_le hlt.le] at hcont ⊢
      obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero hlt hcont e
      exact ⟨z, Ioo_subset_Icc_self hz, hd⟩
    · rw [uIcc_of_ge hlt.le] at hcont ⊢
      obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero hlt hcont e.symm
      exact ⟨z, Ioo_subset_Icc_self hz, hd⟩
  obtain ⟨u, hu, hu'⟩ := key z hz
  exact hu (hu'.deriv.symm.trans hd)

end IsRadialZone

end FurtherNotions.RelativeHandlebody.Region

end
