/-
Radial maps of space with a prescribed profile.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Defs

/-!
# Radial maps

An increasing bounded positive profile is, away from the centre, the profile of a radial
embedding of space into a ball which is linear near the centre.

## Main results

* `HandleCalculus.Calculus.exists_radialMap`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The profile `h` continued linearly with the slope `m` to the centre. -/
private def blend (m : ℝ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  m * r + Real.smoothTransition ((r - 1 / 8) / (1 / 4)) * (h r - m * r)

/-- Below the radius `1/8` the continued profile is linear. -/
private theorem blend_of_le {m : ℝ} {h : ℝ → ℝ} {r : ℝ} (hr : r ≤ 1 / 8) :
    blend m h r = m * r := by
  rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Beyond the radius `3/8` the continued profile is the given one. -/
private theorem blend_of_ge {m : ℝ} {h : ℝ → ℝ} {r : ℝ} (hr : 3 / 8 ≤ r) :
    blend m h r = h r := by
  rw [blend, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- **Radial maps.** A smooth profile with positive derivative and values in `[m, M]`, `0 < m`,
is beyond the radius `3/8` the profile of a radial embedding of space into the ball of radius
`M`. -/
theorem exists_radialMap {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ r, 0 < deriv h r) {m M : ℝ}
    (hm : 0 < m) (hlo : ∀ r, m ≤ h r) (hhi : ∀ r, h r ≤ M) :
    ∃ F : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F ∧ Injective F ∧
      range F ⊆ closedBall 0 M ∧
      (∀ (v : E3) (r : ℝ), ‖v‖ = 1 → 3 / 8 ≤ r → F (r • v) = h r • v) ∧
      ∀ r, 3 / 8 ≤ r → F '' closedBall 0 r = closedBall 0 (h r) := by
  set G := blend m h with hG
  set β : ℝ → ℝ := fun r => Real.smoothTransition ((r - 1 / 8) / (1 / 4)) with hβ
  have hβs : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hGs : ContDiff ℝ ∞ G :=
    (contDiff_const.mul contDiff_id).add (hβs.mul (hh.sub (contDiff_const.mul contDiff_id)))
  have hGd : ∀ r, 0 < deriv G r := fun r => by
    have hb := (hβs.differentiable (by simp) r).hasDerivAt
    have hh' := (hh.differentiable (by simp) r).hasDerivAt
    have h1 : HasDerivAt G (m + (deriv β r * (h r - m * r) + β r * (deriv h r - m))) r := by
      have hl : HasDerivAt (fun r => m * r) m r := by simpa using (hasDerivAt_id r).const_mul m
      exact hl.add (hb.mul (hh'.sub hl))
    rw [h1.deriv]
    have hmono : Monotone β := fun x y hxy =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
    have h0 : 0 ≤ β r := Real.smoothTransition.nonneg _
    have h1 : β r ≤ 1 := Real.smoothTransition.le_one _
    have hz : 0 ≤ deriv β r * (h r - m * r) := by
      rcases le_or_gt r (3 / 8) with hr | hr
      · exact mul_nonneg hmono.deriv_nonneg
          (by linarith [hlo r, mul_le_mul_of_nonneg_left hr hm.le])
      · have hev : β =ᶠ[𝓝 r] fun _ => 1 := eventually_of_mem (Ioi_mem_nhds hr) fun z hz =>
          Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hz])
        rw [hev.deriv_eq]
        simp
    have hc : 0 < (1 - β r) * m + β r * deriv h r := by
      rcases h0.eq_or_lt with hb0 | hb0
      · rw [← hb0]; simpa using hm
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hm.le) (mul_pos hb0 (hd r))
    linarith
  have hGm : StrictMono G := strictMono_of_deriv_pos hGd
  have hG0 : G 0 = 0 := by rw [hG, blend_of_le (by norm_num)]; simp
  have hGpos : ∀ {r}, 0 < r → 0 < G r := fun hr => hG0 ▸ hGm hr
  set a : ℝ → ℝ := fun s => G (√s) / √s
  set F : E3 → E3 := fun u => a (‖u‖ ^ 2) • u with hF
  have hFu : ∀ u, F u = (G ‖u‖ / ‖u‖) • u := fun u => by
    simp only [hF, a, Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ∀ u, ‖F u‖ = G ‖u‖ := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [hFu, hG0]
    · rw [hFu, norm_smul, Real.norm_of_nonneg (div_nonneg (hGpos (norm_pos_iff.2 hu)).le
        (norm_nonneg _)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
  have hray : ∀ (v : E3) (r : ℝ), ‖v‖ = 1 → 0 ≤ r → F (r • v) = G r • v := fun v r hv hr => by
    rw [hFu, norm_smul, hv, mul_one, Real.norm_of_nonneg hr, smul_smul]
    rcases hr.eq_or_lt with rfl | hr'
    · simp [hG0]
    · rw [div_mul_cancel₀ _ hr'.ne']
  have hzero : ∀ u, ‖u‖ < 1 / 8 → F u = m • u := fun u hu => by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [hFu]
    · rw [hFu, hG, blend_of_le hu.le, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hu0)]
  have hsmooth : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun u => by
    rcases lt_or_ge ‖u‖ (1 / 8) with hu | hu
    · exact ((contDiff_const_smul m).contDiffAt).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hu) hzero)
    · have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
      have hn := contDiffAt_norm ℝ (n := ∞) hu0
      refine (((hGs.contDiffAt.comp u hn).div hn (norm_ne_zero_iff.2 hu0)).smul
        contDiffAt_id).congr_of_eventuallyEq (Eventually.of_forall hFu)
  have hinjd : ∀ u, Injective (fderiv ℝ F u) := fun u => by
    rcases lt_or_ge ‖u‖ (1 / 8) with hu | hu
    · have hev : F =ᶠ[𝓝 u] fun w => m • w :=
        eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hu) hzero
      rw [hev.fderiv_eq, show fderiv ℝ (fun w : E3 => m • w) u = m • ContinuousLinearMap.id ℝ E3 from
        ((hasFDerivAt_id u).const_smul m).fderiv]
      exact fun x y hxy => smul_right_injective E3 hm.ne' hxy
    have hr : 0 < ‖u‖ := by linarith
    have hs : 0 < ‖u‖ ^ 2 := by positivity
    have hsr : √(‖u‖ ^ 2) = ‖u‖ := Real.sqrt_sq hr.le
    set k := (deriv G ‖u‖ * (1 / (2 * ‖u‖)) * ‖u‖ - G ‖u‖ * (1 / (2 * ‖u‖))) / ‖u‖ ^ 2
    have ha : HasDerivAt a k (‖u‖ ^ 2) := by
      have hq := Real.hasDerivAt_sqrt hs.ne'
      have hg : HasDerivAt G (deriv G ‖u‖) (√(‖u‖ ^ 2)) := by
        rw [hsr]
        exact (hGs.differentiable (by simp) _).hasDerivAt
      have := (hg.comp _ hq).div hq (by rw [hsr]; exact hr.ne')
      simp only [comp_apply, hsr] at this
      exact this
    have hd' : HasFDerivAt F (a (‖u‖ ^ 2) • ContinuousLinearMap.id ℝ _ +
        (k • (2 • innerSL ℝ u)).smulRight u) u :=
      (ha.comp_hasFDerivAt (f := fun x : E3 => ‖x‖ ^ 2) u
        (hasStrictFDerivAt_norm_sq u).hasFDerivAt).smul (hasFDerivAt_id u)
    rw [hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hv
    have h1 := congrArg (⟪u, ·⟫) hv
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at h1
    have h2 : ⟪u, v⟫ = 0 := by
      have h3 : ⟪u, v⟫ * deriv G ‖u‖ = 0 := by
        rw [← h1]
        simp only [a, hsr, k]
        field_simp
        ring
      exact (mul_eq_zero.1 h3).resolve_right (hGd _).ne'
    rw [h2] at hv
    have ha0 : a (‖u‖ ^ 2) ≠ 0 := by
      simp only [a, hsr]
      exact (div_pos (hGpos hr) hr).ne'
    simpa [ha0] using hv
  refine ⟨F, fun u => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun z => hsmooth.contMDiff z) ?_, fun x y hxy => ?_, ?_,
    fun v r hv hr => by rw [hray v r hv (by linarith), hG, blend_of_ge hr], fun r hr => ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact ⟨hinjd u, LinearMap.surjective_of_injective
      (f := (fderiv ℝ F u : E3 →L[ℝ] E3).toLinearMap) (hinjd u)⟩
  · have hn : ‖x‖ = ‖y‖ := hGm.injective (by rw [← hnorm, ← hnorm, hxy])
    rcases eq_or_ne x 0 with rfl | hx
    · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
    · rw [hFu, hFu, ← hn] at hxy
      exact smul_right_injective E3
        (div_pos (hGpos (norm_pos_iff.2 hx)) (norm_pos_iff.2 hx)).ne' hxy
  · rintro _ ⟨u, rfl⟩
    rw [mem_closedBall_zero_iff, hnorm]
    calc G ‖u‖ ≤ G (max ‖u‖ (3 / 8)) := hGm.monotone (le_max_left _ _)
      _ ≤ M := by rw [hG, blend_of_ge (le_max_right _ _)]; exact hhi _
  · have hGr : G r = h r := by rw [hG, blend_of_ge hr]
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_closedBall_zero_iff, hnorm, ← hGr]
      exact hGm.monotone (mem_closedBall_zero_iff.1 hu)
    · rw [mem_closedBall_zero_iff, ← hGr] at hw
      obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ r by linarith)
        hGs.continuous.continuousOn (show ‖w‖ ∈ Icc (G 0) (G r) from ⟨hG0.le.trans (norm_nonneg w), hw⟩)
      rcases eq_or_ne w 0 with rfl | hw0
      · exact ⟨0, mem_closedBall_self (by linarith), by simp [hFu]⟩
      refine ⟨s • (‖w‖⁻¹ • w), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0), mul_one, Real.norm_of_nonneg hs.1]
        exact hs.2
      · rw [hray _ _ (by rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]) hs.1, hse, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]

end HandleCalculus.Calculus

end
