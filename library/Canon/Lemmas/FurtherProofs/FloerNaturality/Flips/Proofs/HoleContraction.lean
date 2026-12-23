/-
The part of a based surface below a low level of its height contracts to the minimum.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.ThinCores
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Lens

/-!
# The hole of a lens

A lens has no faces over the part of the surface near the minimum of the height. There is no other
critical point below the level `-1 / 4`, so the flow down a pseudo-gradient, run for an infinite
time, contracts this part to the minimum.

## Main results

* `FurtherProofs.FloerNaturality.IsLensHeight.exists_contraction`: the contraction.
-/

noncomputable section

open Set Filter Canon FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality.IsLensHeight

variable {F : BasedSurface} {e : F → ℝ} {m : F}

/-- The minimum is the only critical point up to the level of the basepoint. -/
theorem eq_of_isCriticalPoint (he : IsLensHeight F e m) {p : F}
    (hp : IsCriticalPoint (𝓡 2) e p) (h : e p ≤ 0) : p = m :=
  by_contra fun hpm => (he.critical p hp hpm).1.not_ge h

/-- The height is least at the minimum. -/
theorem apply_le (he : IsLensHeight F e m) (x : F) : e m ≤ e x := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    he.isMorseFunction.1.continuous.continuousOn
  have hpm := he.eq_of_isCriticalPoint (isCriticalPoint_of_isLocalExtr he.isMorseFunction.1
    BoundarylessManifold.isInteriorPoint (Or.inl (hp.isLocalMin univ_mem)))
    ((hp (mem_univ m)).trans (by linarith [he.apply_lt]))
  exact hpm ▸ hp (mem_univ x)

/-- Going down a pseudo-gradient for a long time leads from the points below the level `-1 / 4` to
points near the minimum. -/
theorem exists_forall_flow_mem (he : IsLensHeight F e m) {X : F → EuclideanSpace ℝ (Fin 2)}
    (hX : IsPseudoGradient e X) {φ : ℝ → F → F} (hφ : IsFlowOf φ X) {U : Set F} (hU : U ∈ 𝓝 m) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ x, e x ≤ -1 / 4 → φ (-t) x ∈ U := by
  have hes := he.isMorseFunction.1
  have hcut : IsFlowCut X fun x => e x + 1 / 4 := by
    have hs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x => e x + 1 / 4 := hes.add contMDiff_const
    refine ⟨hs, fun x hx => ?_⟩
    have hd := (hφ.hasDerivAt_comp (hes.mdifferentiable (by simp)) x 0).add_const (1 / 4)
    rw [hφ.map_zero] at hd
    rw [hφ.differential_eq_of_hasDerivAt hs hd]
    refine hX.pos x fun hc => ?_
    have h1 := he.eq_of_isCriticalPoint hc (by linarith)
    linarith [he.apply_lt, h1 ▸ hx]
  obtain ⟨V, hVU, hV, hmV⟩ := mem_nhds_iff.1 hU
  obtain ⟨T, hT, h⟩ := exists_forall_mem_of_lowSpine hcut hφ hV fun x hx => by
    by_cases hc : IsCriticalPoint (𝓡 2) e x
    · have h0 := hx 0
      rw [hφ.map_zero] at h0
      exact he.eq_of_isCriticalPoint hc (by linarith) ▸ hmV
    obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop_of_strictMono hφ.continuous hφ.map_add
      hes.continuous he.isMorseFunction.finite_setOf_isCriticalPoint
      (fun _ hp => hX.flow_eq_self hφ hp) (fun _ hy => hX.strictMono_height hφ hes hy) x
    have h1 := (hes.continuous.tendsto p).comp hlim
    have h2 := he.eq_of_isCriticalPoint hp
      (le_of_tendsto' h1 fun t => show e (φ t x) ≤ 0 by linarith [hx t])
    have h3 := (hX.monotone_height hφ hes x).ge_of_tendsto h1 1
    have h4 := hX.strictMono_height hφ hes hc (zero_lt_one' ℝ)
    simp only [hφ.map_zero] at h4
    linarith [h2 ▸ h3, he.apply_le x]
  refine ⟨T, hT, fun t ht x hx => hVU (h t ht _ ?_)⟩
  rw [hφ.apply_neg]
  linarith

/-- **The hole is contracted** to the minimum of the height. -/
theorem exists_contraction (he : IsLensHeight F e m) : ∃ h : C(ℝ × F, F), (∀ x, h (0, x) = x) ∧
    (∀ x, e x ≤ -1 / 2 → h (1, x) = m) ∧ (∀ t x, -1 / 4 ≤ e x → h (t, x) = x) ∧
      ∀ t x, e x ≤ -1 / 2 → e (h (t, x)) ≤ -1 / 2 := by
  have hes := he.isMorseFunction.1
  have hec := hes.continuous
  obtain ⟨X, hX⟩ := he.isMorseFunction.exists_isPseudoGradient
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  let u : ℝ × F → ℝ := fun z => max 0 (min 1 z.1) * max 0 (min 1 (-4 * e z.2 - 1))
  have hu : Continuous u := by fun_prop
  have hu0 : ∀ z, 0 ≤ u z := fun z => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hu1 : ∀ z, u z ≤ 1 := fun z => mul_le_one₀ (max_le zero_le_one (min_le_left _ _))
    (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
  have hout : ∀ z, -1 / 4 ≤ e z.2 → u z = 0 := fun z hz => by
    simp only [u]
    rw [max_eq_left (min_le_of_right_le (show -4 * e z.2 - 1 ≤ 0 by linarith)), mul_zero]
  classical
  refine ⟨⟨fun z => if u z = 1 then m else φ (-(u z / (1 - u z))) z.2,
    continuous_iff_continuousAt.2 fun z => ?_⟩, fun x => ?_, fun x hx => ?_, fun t x hx => ?_,
    fun t x hx => ?_⟩
  · by_cases hz : u z = 1
    · have hez : e z.2 < -1 / 4 := not_le.1 fun h => one_ne_zero (hz.symm.trans (hout z h))
      rw [ContinuousAt, if_pos hz]
      refine fun U hU => mem_map.2 ?_
      obtain ⟨T, hT, h⟩ := he.exists_forall_flow_mem hX hφ hU
      filter_upwards [(hu.tendsto z).eventually
        (lt_mem_nhds (hz.symm ▸ (div_lt_one (by linarith)).2 (lt_add_one T) : T / (T + 1) < u z)),
        ((hec.comp continuous_snd).tendsto z).eventually (gt_mem_nhds hez)] with y hy hye
      show (if u y = 1 then m else φ (-(u y / (1 - u y))) y.2) ∈ U
      split_ifs with hy1
      · exact mem_of_mem_nhds hU
      · refine h _ ?_ _ hye.le
        rw [div_lt_iff₀ (by linarith)] at hy
        rw [le_div_iff₀ (sub_pos.2 ((hu1 y).lt_of_ne hy1))]
        linarith
    · have h1 : ContinuousAt (fun z => φ (-(u z / (1 - u z))) z.2) z :=
        hφ.continuous.continuousAt.comp (ContinuousAt.prodMk (hu.continuousAt.div
          (continuousAt_const.sub hu.continuousAt) (sub_ne_zero.2 (Ne.symm hz))).neg
            continuousAt_snd)
      refine h1.congr ?_
      filter_upwards [(hu.tendsto z).eventually_ne hz] with y hy
      rw [if_neg hy]
  · simp [show u (0, x) = 0 by simp [u], hφ.map_zero]
  · refine if_pos (show max 0 (min 1 (1 : ℝ)) * max 0 (min 1 (-4 * e x - 1)) = 1 from ?_)
    rw [min_eq_left (show 1 ≤ -4 * e x - 1 by linarith)]
    simp
  · simp [hout (t, x) hx, hφ.map_zero]
  · show e (if u (t, x) = 1 then m else φ (-(u (t, x) / (1 - u (t, x)))) x) ≤ -1 / 2
    split_ifs
    · exact (he.apply_le x).trans hx
    · have h := hX.monotone_height hφ hes x
        (neg_nonpos.2 (div_nonneg (hu0 (t, x)) (sub_nonneg.2 (hu1 (t, x)))))
      simp only [hφ.map_zero] at h
      exact h.trans hx

end FurtherProofs.FloerNaturality.IsLensHeight

end
