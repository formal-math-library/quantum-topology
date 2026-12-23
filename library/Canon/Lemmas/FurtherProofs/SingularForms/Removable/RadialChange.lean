/-
Changes of frames with radial potentials.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.Removable.RadialFrame

/-!
# Changes of radial frames

Two frames of a connection whose potentials vanish in the directions of the rays and are bounded
differ by a constant on convex sets which contain the rays to the origin, if they differ by smooth
functions.

## Main results

* `FurtherProofs.InstantonKnot.exists_isFrameChange_of_hasSmoothChange`: the change of potentials.
* `FurtherProofs.InstantonKnot.exists_forall_eq_mul_of_radial`: constant changes.
-/

open Set Metric Filter Topology Manifold
open scoped ContDiff Quaternion Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α B B' : E → E →L[ℝ] ℍ[ℝ]}
  {D U : Set E} {r s : E → automorphisms} {C : ℝ}

/-- **Smooth changes of frames** with continuous potentials are changes between these potentials,
also at the points at which the connection is not given. -/
theorem exists_isFrameChange_of_hasSmoothChange (hU : IsOpen U) (hDo : IsOpen D) (hD : Dense D)
    (hB : ContinuousOn B U) (hB' : ContinuousOn B' U)
    (hr : ∀ z ∈ U, z ∈ D → IsFrameChange (I := 𝓘(ℝ, E)) z (B z) (α z) r)
    (hs : ∀ z ∈ U, z ∈ D → IsFrameChange (I := 𝓘(ℝ, E)) z (B' z) (α z) s)
    (h : ∀ z ∈ U, HasSmoothChange 𝓘(ℝ, E) D r s z) : ∃ g : E → automorphisms, ∀ z ∈ U,
      IsFrameChange (I := 𝓘(ℝ, E)) z (B' z : E →L[ℝ] ℍ[ℝ]) (B z) g ∧ (z ∈ D → s z = r z * g z) := by
  choose! G hG using h
  have h1 (z) (hz : z ∈ U) : (fun w => G w w) =ᶠ[𝓝 z] G z := by
    filter_upwards [(hG z hz).eventually_nhds, hU.mem_nhds hz] with w hw hwU
    refine Subtype.ext (LinearIsometryEquiv.ext fun q => ?_)
    refine tendsto_nhds_unique_of_frequently_eq ((hG w hwU).self_of_nhds.1 q).continuousAt
      (hw.self_of_nhds.1 q).continuousAt (((mem_closure_iff_frequently.1 (hD w)).and_eventually
        ((hG w hwU).and hw)).mono ?_)
    rintro y ⟨hy, h1, h2⟩
    rw [mul_left_cancel ((h1.2 hy).symm.trans (h2.2 hy))]
  refine ⟨fun w => G w w, fun z hz => ⟨IsFrameChange.congr (isFrameChange_iff.2
    ⟨fun q => ((hG z hz).self_of_nhds.1 q).contDiffAt, fun q v => ?_⟩) (h1 z hz),
      (hG z hz).self_of_nhds.2⟩⟩
  have h2 (q : ℍ[ℝ]) : ContDiffAt ℝ ∞ (fun w => (G z w).1 q) z :=
    ((hG z hz).self_of_nhds.1 q).contDiffAt
  have h3 : ContinuousAt (fun w => (G z w).1 ⁅B' w v, q⁆ - ⁅B w v, (G z w).1 q⁆) z := by
    have h4 {b : E → E →L[ℝ] ℍ[ℝ]} (hb : ContinuousOn b U) : ContinuousAt (fun w => b w v) z :=
      (hb.continuousAt (hU.mem_nhds hz)).clm_apply continuousAt_const
    have h5 : ContinuousAt (fun w => toClm (G z w)) z :=
      (contMDiffAt_toClm (hG z hz).self_of_nhds.1).continuousAt
    have h6 := (h2 q).continuousAt
    exact (h5.clm_apply (((h4 hB').mul continuousAt_const).sub
      (continuousAt_const.mul (h4 hB')))).sub (((h4 hB).mul h6).sub (h6.mul (h4 hB)))
  refine tendsto_nhds_unique_of_frequently_eq (((h2 q).continuousAt_fderiv (by simp)).clm_apply
    continuousAt_const) h3 (((mem_closure_iff_frequently.1 (hD z)).and_eventually
      ((hG z hz).eventually_nhds.and (hU.mem_nhds hz))).mono ?_)
  rintro w ⟨hw, h4, hwU⟩
  refine (isFrameChange_iff.1 (((hr w hwU hw).inv.mul (hs w hwU hw)).congr ?_)).2 q v
  filter_upwards [h4, hDo.mem_nhds hw] with y hy hyD
  rw [hy.2 hyD, inv_mul_cancel_left]

/-- **Changes between radial potentials** are constant near the centre. -/
theorem exists_forall_eq_mul_of_radial (hU : IsOpen U) (hUc : Convex ℝ U)
    (hUr : ∀ z ∈ U, ∀ t ∈ Ioc (0 : ℝ) 1, t • z ∈ U) (hDo : IsOpen D) (hD : Dense D)
    (hB : ContinuousOn B U) (hB' : ContinuousOn B' U)
    (hB0 : ∀ z ∈ U, B z z = 0 ∧ ‖B z‖ ≤ C) (hB0' : ∀ z ∈ U, B' z z = 0 ∧ ‖B' z‖ ≤ C)
    (hr : ∀ z ∈ U, z ∈ D → IsFrameChange (I := 𝓘(ℝ, E)) z (B z) (α z) r)
    (hs : ∀ z ∈ U, z ∈ D → IsFrameChange (I := 𝓘(ℝ, E)) z (B' z) (α z) s)
    (h : ∀ z ∈ U, HasSmoothChange 𝓘(ℝ, E) D r s z) : ∃ g, ∀ z ∈ U, z ∈ D → s z = r z * g := by
  obtain ⟨g, hg⟩ := exists_isFrameChange_of_hasSmoothChange hU hDo hD hB hB' hr hs h
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨1, fun z hz => hz.elim⟩
  refine ⟨g z₀, fun z hz hzD => ?_⟩
  rw [(hg z hz).2 hzD]
  congr 1
  refine Subtype.ext (LinearIsometryEquiv.ext fun q => ?_)
  have hd (z) (hz : z ∈ U) : HasFDerivAt (fun w => (g w).1 q) (fderiv ℝ (fun w => (g w).1 q) z) z :=
    (((isFrameChange_iff.1 (hg z hz).1).1 q).differentiableAt (by simp)).hasFDerivAt
  have hd' (z) (hz : z ∈ U) (v : E) : fderiv ℝ (fun w => (g w).1 q) z v =
      (g z).1 ⁅B' z v, q⁆ - ⁅B z v, (g z).1 q⁆ := (isFrameChange_iff.1 (hg z hz).1).2 q v
  -- the change is constant on rays
  have hray (z) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : (g (t • z)).1 q = (g z).1 q := by
    have h1 (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) : HasDerivWithinAt (fun τ : ℝ => (g (τ • z)).1 q) 0
        (Ioc 0 1) τ := by
      have h2 := hUr z hz τ hτ
      have h3 {b : E →L[ℝ] ℍ[ℝ]} (hb : b (τ • z) = 0) : b z = 0 :=
        (smul_eq_zero.1 ((b.map_smul τ z).symm.trans hb)).resolve_left hτ.1.ne'
      have h4 : HasDerivAt (fun τ : ℝ => (g (τ • z)).1 q)
          (fderiv ℝ (fun w => (g w).1 q) (τ • z) ((1 : ℝ) • z)) τ :=
        (hd _ h2).comp_hasDerivAt (f := fun τ : ℝ => τ • z) τ ((hasDerivAt_id' τ).smul_const z)
      rw [one_smul, hd' _ h2, h3 (hB0 _ h2).1, h3 (hB0' _ h2).1] at h4
      simpa only [Ring.lie_def, zero_mul, mul_zero, sub_self, map_zero] using h4.hasDerivWithinAt
    have h2 := (convex_Ioc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1
      (by simp) (right_mem_Ioc.2 one_pos) ht
    simpa [sub_eq_zero] using h2
  have h0 (z) (hz : z ∈ U) : fderiv ℝ (fun w => (g w).1 q) z = 0 := by
    refine ContinuousLinearMap.ext fun v => norm_le_zero_iff.1 ?_
    have h1 (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
        ‖fderiv ℝ (fun w => (g w).1 q) z v‖ ≤ t * (4 * C * ‖v‖ * ‖q‖) := by
      have h2 := hUr z hz t ht
      have h3 : (fun w => (g w).1 q) =ᶠ[𝓝 z] fun w => (g (t • w)).1 q :=
        eventually_of_mem (hU.mem_nhds hz) fun w hw => (hray w hw t ht).symm
      have h4 : HasFDerivAt (fun w => (g (t • w)).1 q) ((fderiv ℝ (fun w => (g w).1 q)
          (t • z)).comp (t • ContinuousLinearMap.id ℝ E)) z :=
        (hd _ h2).comp z ((hasFDerivAt_id z).const_smul t)
      have h5 {b : E →L[ℝ] ℍ[ℝ]} (hb : ‖b‖ ≤ C) (p : ℍ[ℝ]) : ‖⁅b v, p⁆‖ ≤ 2 * (C * ‖v‖ * ‖p‖) := by
        have h6 : ‖b v‖ * ‖p‖ ≤ C * ‖v‖ * ‖p‖ := by
          gcongr
          exact b.le_of_opNorm_le hb v
        rw [Ring.lie_def]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, mul_comm ‖p‖]
        linarith
      rw [h3.fderiv_eq, h4.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, norm_smul, Real.norm_of_nonneg ht.1.le, hd' _ h2]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ht.1.le
      have h7 := h5 (hB0 _ h2).2 ((g (t • z)).1 q)
      have h8 := h5 (hB0' _ h2).2 q
      rw [(g (t • z)).1.norm_map] at h7 ⊢
      linarith
    have h2 : Tendsto (fun t : ℝ => t * (4 * C * ‖v‖ * ‖q‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const
        (4 * C * ‖v‖ * ‖q‖)
    exact ge_of_tendsto h2 (eventually_of_mem (Ioc_mem_nhdsGT one_pos) h1)
  exact hU.is_const_of_fderiv_eq_zero hUc.isPreconnected (fun z hz =>
    (hd z hz).differentiableAt.differentiableWithinAt) h0 hz hz₀

end FurtherProofs.InstantonKnot
