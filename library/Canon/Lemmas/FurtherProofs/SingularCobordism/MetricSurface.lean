/-
The surface of an orbifold metric.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.CoverFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.Frame

/-!
# The surface of an orbifold metric

An orbifold metric on `ℝ × S³` determines the surface along which it has the cone angle `π`: near
the surface the lengths of the vectors which are normal to it are not bounded.

## Main result

* `SingularInstanton.IsOrbifoldMetricAlong.subset`
-/

open scoped ContDiff Quaternion Topology
open Filter SingularInstanton

namespace FurtherProofs.Orbifold

/-- **The surface of an orbifold metric** is determined by the metric. -/
theorem _root_.SingularInstanton.IsOrbifoldMetricAlong.subset {S S' : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    (h : IsOrbifoldMetricAlong S G) (h' : IsOrbifoldMetricAlong S' G)
    (hS : ∀ p ∈ S, ‖p.2‖ = 1) : S ⊆ S' := by
  rintro ⟨t, x⟩ hp
  by_contra hp'
  have hx : ‖x‖ = 1 := hS _ hp
  obtain ⟨U, ζ, Q, hU, hζ, hQ, hQs, h1, h2⟩ := h.2 t x hx
  set r : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ] := fun q => (q.1, ‖q.2‖⁻¹ • q.2)
  set F : ℝ × ℍ[ℝ] → ℂ := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero)
  have hrp : r (t, x) = (t, x) := Prod.ext rfl (by simp [r, hx])
  have hr : Tendsto r (𝓝 (t, x)) (𝓝 (t, x)) := by
    have h3 : ContinuousAt r (t, x) := continuousAt_fst.prodMk
      ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hx0)).smul continuousAt_snd)
    rwa [ContinuousAt, hrp] at h3
  have hrU : ∀ᶠ q in 𝓝 (t, x), q.2 ≠ 0 ∧ r q ∈ U :=
    (continuousAt_snd.eventually_ne hx0).and (hr.eventually (hζ.1.mem_nhds hU))
  have hF : ∀ᶠ q in 𝓝 (t, x), ContDiffAt ℝ ∞ F q :=
    hrU.eventually_nhds.mono fun q hq => hζ.2.1.contDiffAt hq
  have hF0 : F (t, x) = 0 := (congrArg (fun q : ℝ × ℍ[ℝ] => ζ q.1 q.2) hrp).trans
    ((hζ.2.2.1 t x hx hU).2 hp)
  -- the derivative of the equation
  let V (c : Fin 4 → ℝ) (q : ℝ × ℍ[ℝ]) : ℝ × ℍ[ℝ] :=
    (c 0, ∑ a : Fin 3, c a.succ • (q.2 * imUnit a))
  have hd (c : Fin 4 → ℝ) {q : ℝ × ℍ[ℝ]} (hq : ‖q.2‖ = 1) (hq' : ContDiffAt ℝ ∞ F q) :
      fderiv ℝ F q (V c q) = surfaceDeriv ζ q c :=
    fderiv_radial hq (hq'.differentiableAt (by simp)) c
  obtain ⟨c, hc⟩ := hζ.2.2.2 _ ⟨hp, hU⟩ 2
  -- points near the surface where the equation is positive
  set l : Filter (ℝ × ℍ[ℝ]) := 𝓝 (t, x) ⊓ comap F (map (fun s : ℝ => (s : ℂ) ^ 2) (𝓝[>] 0))
  have hl : l.NeBot := by
    have h3 : map F (𝓝 (t, x)) = 𝓝 0 := by
      rw [← hF0]
      refine (hF.self_of_nhds.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
        (LinearMap.range_eq_top.2 fun z => ?_)
      obtain ⟨c, hc⟩ := hζ.2.2.2 _ ⟨hp, hU⟩ z
      exact ⟨V c (t, x), (hd c hx hF.self_of_nhds).trans hc⟩
    have h4 : Tendsto (fun s : ℝ => (s : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    rw [← map_neBot_iff F, Filter.push_pull, h3, inf_eq_right.2 h4]
    infer_instance
  set w : ℝ × ℍ[ℝ] → ℝ := fun q => √(F q).re
  have hw : ∀ᶠ q in l, 0 < w q ∧ (w q : ℂ) ^ 2 = F q := by
    have h3 : ∀ᶠ z in map (fun s : ℝ => (s : ℂ) ^ 2) (𝓝[>] 0), ∃ s : ℝ, 0 < s ∧ (s : ℂ) ^ 2 = z :=
      eventually_map.2 (eventually_mem_nhdsWithin.mono fun s hs => ⟨s, hs, rfl⟩)
    filter_upwards [(h3.comap F).filter_mono inf_le_right] with q ⟨s, hs, hq⟩
    have h4 : w q = s := by
      simp only [w, ← hq]
      norm_cast
      exact Real.sqrt_sq hs.le
    exact h4 ▸ ⟨hs, hq⟩
  -- the length of a vector is a value of `Q`
  have h3 : ∀ᶠ q in l, w q ^ 2 * ∑ μ, ∑ ν, G (r q).1 (r q).2 μ ν * c μ * c ν =
      Q (((r q).1, (r q).2, (w q : ℂ)), (w q * c 0, w q • ∑ a : Fin 3, c a.succ •
        ((r q).2 * imUnit a), fderiv ℝ F (r q) (V c (r q)) / 2)) := by
    filter_upwards [hw, (hrU.and (hr.eventually hF)).filter_mono inf_le_left] with q h3 h4
    have h5 : ‖(r q).2‖ = 1 := norm_smul_inv_norm h4.1.1
    have h6 : (w q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h3.1.ne'
    rw [h1 _ _ _ ⟨h5, h4.1.2, h3.2⟩ h6 c, ← hQs, hd c h5 h4.2]
    refine congrArg (fun ξ => Q (_, ξ)) (Prod.ext rfl (Prod.ext rfl ?_))
    change w q • (surfaceDeriv ζ (r q) c / (2 * w q)) = surfaceDeriv ζ (r q) c / 2
    rw [Complex.real_smul]
    field_simp
  have hwc : ContinuousAt w (t, x) :=
    (Complex.continuous_re.continuousAt.comp hF.self_of_nhds.continuousAt).sqrt
  have hw0 : w (t, x) = 0 := by simp [w, hF0]
  -- the entries of the metric are bounded, so that the limit is zero
  have h4 : Tendsto (fun q => w q ^ 2 * ∑ μ, ∑ ν, G (r q).1 (r q).2 μ ν * c μ * c ν) l (𝓝 0) := by
    obtain ⟨D, hD⟩ := h'.exists_isStructureOf
    have h4 : ContinuousAt (fun q => w q ^ 2 * ∑ μ, ∑ ν, G (r q).1 (r q).2 μ ν * c μ * c ν)
        (t, x) := by
      refine (hwc.pow 2).mul (tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ => ?_)
      refine (((h'.isSmoothOver (P := ∅) μ ν).continuousOn.continuousAt
        ((isOpen_sliceComplement hD.isClosed_preimage isClosed_empty).mem_nhds ?_)).mul_const
          _).mul_const _
      simpa [hx] using ⟨hx, hp', Set.notMem_empty _⟩
    rw [ContinuousAt, hw0, zero_pow two_ne_zero, zero_mul] at h4
    exact h4.mono_left inf_le_left
  have h5 := h2 t x 0 ⟨hx, hU, by simp [(hζ.2.2.1 t x hx hU).2 hp]⟩ 0 1 (by simp [surfaceDeriv])
    (.inr one_ne_zero)
  refine h5.ne' (tendsto_nhds_unique (f := fun q => Q (((r q).1, (r q).2, (w q : ℂ)), (w q * c 0,
    w q • ∑ a : Fin 3, c a.succ • ((r q).2 * imUnit a), fderiv ℝ F (r q) (V c (r q)) / 2))) ?_
      (h4.congr' h3))
  have hV : Continuous (V c) := by fun_prop
  have hd' : Tendsto (fun q => fderiv ℝ F (r q) (V c (r q)) / 2) (𝓝 (t, x)) (𝓝 1) := by
    have h6 : ContinuousAt (fun q => fderiv ℝ F q (V c q) / 2) (t, x) :=
      ((hF.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        hV.continuousAt).div_const 2
    rw [ContinuousAt, hd c hx hF.self_of_nhds, hc, div_self two_ne_zero] at h6
    exact h6.comp hr
  have hw' : Tendsto w (𝓝 (t, x)) (𝓝 0) := hw0 ▸ hwc
  have hu : Tendsto (fun q => ∑ a : Fin 3, c a.succ • ((r q).2 * imUnit a)) (𝓝 (t, x))
      (𝓝 (V c (t, x)).2) := ((continuous_snd.comp hV).tendsto _).comp hr
  refine ((hQ.continuous.tendsto' ((t, x, 0), liftVector x 0 1) _ rfl).comp ?_).mono_left
    inf_le_left
  refine .prodMk_nhds (.prodMk_nhds hr.fst_nhds (.prodMk_nhds hr.snd_nhds ?_)) ?_
  · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).comp hw'
  · have h6 : liftVector x 0 1 = (0 * c 0, (0 : ℝ) • (V c (t, x)).2, 1) := by simp [liftVector]
    rw [h6]
    exact .prodMk_nhds (hw'.mul_const _) (.prodMk_nhds (hw'.smul hu) hd')

end FurtherProofs.Orbifold
