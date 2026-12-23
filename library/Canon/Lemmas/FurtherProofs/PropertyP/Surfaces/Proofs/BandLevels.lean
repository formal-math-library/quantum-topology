/-
The values and levels of the map across a band.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Levels

/-!
# The levels of the map across a band

The map across an annular band is one exactly off the middle of the band, a connected set if the
core does not separate, and is regular elsewhere.  It has degree one along a closed curve that
crosses the core once.

## Main results

* `FurtherProofs.PropertyP.phase_eq_one_iff`
* `FurtherProofs.PropertyP.isClosedCurve_core`
* `FurtherProofs.PropertyP.mfderiv_dualMap_ne_zero`
* `FurtherProofs.PropertyP.isConnected_dualMap_eq_one`
* `FurtherProofs.PropertyP.exists_dualMap_hasDegree_one`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand SimpleClosedCurve)
open Canon.IsAnnularBand (dualMap)
open Canon.Band (phase step)

/-- The phase across a band is one exactly off the middle of the band. -/
theorem phase_eq_one_iff {s : ℝ} : phase s = 1 ↔ 1 / 2 ≤ |s| := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hs)
    have h3 : 0 < step s := Real.smoothTransition.pos_of_pos (by linarith)
    have h4 : step s < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith)
    rw [phase, ← Circle.exp_zero, Circle.exp_eq_exp] at h
    obtain ⟨m, hm⟩ := h
    have h5 : step s = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)
    rw [h5] at h3 h4
    norm_cast at h3 h4
    omega
  · intro h
    rcases le_abs.1 h with h | h
    · rw [phase, step, Real.smoothTransition.one_of_one_le (by linarith), mul_one,
        Circle.exp_two_pi]
    · rw [phase, step, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero,
        Circle.exp_zero]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {e : ℝ × ℝ → S}

/-- The core of a band, run once in one of the two directions, is the level `-1` of the map across
the band. -/
theorem isClosedCurve_core (he : IsAnnularBand (𝓡 2) e) {k : ℤ} (hk : k * k = 1) :
    IsClosedCurve {s | (dualMap e s : ℂ) = -1} (fun t => e (k * t, 0)) ∧
      InjOn (fun t : ℝ => e (k * t, 0)) (Ico 0 1) ∧
      range (fun t : ℝ => e (k * t, 0)) = {s | (dualMap e s : ℂ) = -1} := by
  have hk' : (k : ℝ) * k = 1 := mod_cast hk
  have hlevel : ∀ s, (dualMap e s : ℂ) = -1 ↔ ∃ t, e (t, 0) = s := fun s => by
    rw [← he.dualMap_eq_exp_pi_iff, ← Circle.coe_inj, Circle.coe_exp, Complex.exp_pi_mul_I]
  refine ⟨⟨he.contMDiff.continuous.comp (by fun_prop), fun t => ?_, fun t => (hlevel _).2 ⟨_, rfl⟩⟩,
    fun s hs t ht hst => ?_, Subset.antisymm (range_subset_iff.2 fun t => (hlevel _).2 ⟨_, rfl⟩)
      fun s hs => ?_⟩
  · rw [← he.apply_add_int (k * t) 0 k, mul_add, mul_one]
  · obtain ⟨-, m, hm⟩ := he.injective_mod _ _ hst
    have h1 : t = s + (k * m : ℤ) := by
      push_cast
      linear_combination k * hm + (s - t) * hk'
    have h2 : k * m = 0 := by
      have h3 : (-1 : ℝ) < (k * m : ℤ) := by linarith [hs.2, ht.1]
      have h4 : ((k * m : ℤ) : ℝ) < 1 := by linarith [hs.1, ht.2]
      norm_cast at h3 h4
      omega
    rw [h1, h2, Int.cast_zero, add_zero]
  · obtain ⟨t, rfl⟩ := (hlevel s).1 hs
    exact ⟨k * t, congrArg e (Prod.ext (by simp [← mul_assoc, hk']) rfl)⟩

/-- The map across a band is regular where it is not one. -/
theorem mfderiv_dualMap_ne_zero [IsManifold (𝓡 2) ∞ S] [T2Space S] (he : IsAnnularBand (𝓡 2) e)
    {x : S} (hx : dualMap e x ≠ 1) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (dualMap e x : ℂ)) x ≠ 0 := by
  have hxe : x ∈ range e := by
    by_contra h
    exact hx (extend_apply' _ _ _ h)
  obtain ⟨⟨t, s⟩, rfl⟩ := hxe
  rw [he.dualMap_apply, Ne, phase_eq_one_iff, not_le] at hx
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have hd := Real.deriv_smoothTransition_pos (t := s + 1 / 2) (by linarith) (by linarith)
  have hd' := (Real.smoothTransition.contDiff (n := 1).differentiable one_ne_zero _).hasDerivAt
    (x := s + 1 / 2)
  intro h0
  have h3 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (dualMap e x : ℂ)) (e (t, s)) 0 := by
    rw [← h0]
    exact (he.contMDiff_dualMap.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := (h3.comp (t, s) (he.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have h5 : (fun x => (dualMap e x : ℂ)) ∘ e = fun q => (phase q.2 : ℂ) :=
    funext fun q => congrArg ((↑) : Circle → ℂ) (he.dualMap_apply q)
  rw [h5, ContinuousLinearMap.zero_comp] at h4
  have h6 : HasDerivAt (fun u : ℝ => (phase u : ℂ)) 0 s :=
    h4.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  have h7 := (((hd'.comp_add_const s (1 / 2)).const_mul (2 * Real.pi)).ofReal_comp.mul_const
    Complex.I).cexp
  have h8 := h6.unique (h7.congr_of_eventuallyEq (f₁ := fun u => (phase u : ℂ))
    (.of_forall fun u => Circle.coe_exp _))
  exact hd.ne' (by simpa [Real.pi_ne_zero] using h8)

/-- The height on the same side of the core, but not in the middle of the band. -/
private def outer (s : ℝ) : ℝ := if 0 < s then max s (1 / 2) else min s (-(1 / 2))

private theorem half_le_abs_outer (s : ℝ) : 1 / 2 ≤ |outer s| := by
  unfold outer
  split_ifs
  · exact (le_max_right _ _).trans (le_abs_self _)
  · exact (le_neg.1 (min_le_right _ _)).trans (neg_le_abs _)

private theorem outer_of_half_le_abs {s : ℝ} (h : 1 / 2 ≤ |s|) : outer s = s := by
  unfold outer
  split_ifs with h0
  · rw [abs_of_pos h0] at h
    exact max_eq_left h
  · rw [abs_of_nonpos (not_lt.1 h0)] at h
    exact min_eq_left (le_neg.1 h)

private theorem continuousAt_outer {s : ℝ} (h : s ≠ 0) : ContinuousAt outer s := by
  rcases lt_or_gt_of_ne h with h | h
  · refine ContinuousAt.congr (f := fun s => min s (-(1 / 2))) (by fun_prop) ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    exact (if_neg (not_lt.2 (le_of_lt ht))).symm
  · refine ContinuousAt.congr (f := fun s => max s (1 / 2)) (by fun_prop) ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact (if_pos ht).symm

/-- **The map across a band is one on a connected set if the core does not separate.** -/
theorem isConnected_dualMap_eq_one [T2Space S] (he : IsAnnularBand (𝓡 2) e)
    (hc : IsConnected (he.parallel 0).rangeᶜ) : IsConnected {x | dualMap e x = 1} := by
  let R : S → S := extend e (fun q => e (q.1, outer q.2)) id
  have hR : ∀ q, R (e q) = e (q.1, outer q.2) :=
    (he.factorsThrough (g := fun q => e (q.1, outer q.2)) fun x s m => he.apply_add_int _ _ _)
      |>.extend_apply _
  have hR1 : ∀ x, dualMap e x = 1 → R x = x := fun x hx => by
    by_cases hxe : x ∈ range e
    · obtain ⟨q, rfl⟩ := hxe
      rw [he.dualMap_apply, phase_eq_one_iff] at hx
      rw [hR, outer_of_half_le_abs hx]
    · exact extend_apply' _ _ _ hxe
  have hR2 : ∀ x, dualMap e (R x) = 1 := fun x => by
    by_cases hxe : x ∈ range e
    · obtain ⟨q, rfl⟩ := hxe
      rw [hR, he.dualMap_apply, phase_eq_one_iff]
      exact half_le_abs_outer _
    · rw [show R x = x from extend_apply' _ _ _ hxe]
      exact extend_apply' _ _ _ hxe
  have hRc : ContinuousOn R (he.parallel 0).rangeᶜ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxe : x ∈ range e
    · obtain ⟨q, rfl⟩ := hxe
      have hq : q.2 ≠ 0 := fun h => hx ⟨q.1, congrArg e (Prod.ext rfl h.symm)⟩
      have h1 : ContinuousAt (R ∘ e) q := by
        rw [show R ∘ e = fun q => e (q.1, outer q.2) from funext hR]
        exact he.contMDiff.continuous.continuousAt.comp
          (continuousAt_fst.prodMk ((continuousAt_outer hq).comp continuousAt_snd))
      exact (tendsto_map'_iff.2 h1).mono_left
        (he.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.nhds_le q)
    · have hK : IsClosed (e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :=
        ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
      refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hxe ⟨q, hq⟩] with y hy
      exact (hR1 y (he.dualMap_eq_one hy)).symm
  convert hc.image R hRc using 1
  refine Subset.antisymm (fun x hx => ⟨x, ?_, hR1 x hx⟩) ?_
  · rintro ⟨t, rfl⟩
    have h : dualMap e (e (t, 0)) = 1 := hx
    rw [he.dualMap_apply, phase_eq_one_iff] at h
    norm_num at h
  · rintro _ ⟨x, -, rfl⟩
    exact hR2 x

/-- **The map across a band has degree one along a closed curve in every simple closed curve that
crosses the core once.** -/
theorem exists_dualMap_hasDegree_one [T2Space S] [IsManifold (𝓡 2) ∞ S] (he : IsAnnularBand (𝓡 2) e)
    (d : SimpleClosedCurve (𝓡 2) S) (htr : (he.parallel 0).IsTransverse d)
    (h1 : ((he.parallel 0).range ∩ d.range).ncard = 1) :
    ∃ c, IsClosedCurve d.range c ∧ HasDegree (fun x => (dualMap e x : ℂ)) c 1 := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  have hc : Continuous d := d.contMDiff_toFun.continuous
  obtain ⟨k, rfl | rfl, hd⟩ := exists_hasDegree_dualMap he htr hp
  · exact ⟨d, ⟨hc, d.periodic, fun t => ⟨t, rfl⟩⟩, hd⟩
  · refine ⟨fun t => d (-t), ⟨hc.comp continuous_neg, fun t => ?_, fun t => ⟨-t, rfl⟩⟩, ?_⟩
    · rw [← d.periodic (-(t + 1))]
      congr 1
      ring
    · exact hd.comp continuous_neg (k := -1) fun t => by
        push_cast
        ring

end FurtherProofs.PropertyP
