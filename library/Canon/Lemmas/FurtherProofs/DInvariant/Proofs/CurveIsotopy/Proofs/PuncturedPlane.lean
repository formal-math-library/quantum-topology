import Canon.Bridge.Proofs.Heegaard.Stable.Move
import Canon.Bridge.Proofs.Heegaard.Tunnel.SaddleParam
import Canon.Bridge.Proofs.Kuperberg.NodeOrientation
import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.EssentialLoop
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.SingularDisc

/-!
# Curves in a punctured plane

A simple closed curve in a punctured plane of a surface which is not null-homotopic in the surface
is isotopic there to the unit circle.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_circle`
-/

noncomputable section

open Set Function Filter Metric Topology Surface Canon Canon.PlaneCurves

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.CurveIsotopy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {θ : ℂ → F}

/-- A curve in a plane of a surface has no velocity where the curve of the plane has none. -/
theorem mfderiv_comp_plane_eq_zero {c : ℝ → ℂ} {t : ℝ}
    (hθ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ θ (c t)) (hc : ContDiffAt ℝ ∞ c t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (θ ∘ c) t (1 : ℝ) = 0 ↔ deriv c t = 0 := by
  rw [mfderiv_comp t (hθ.contMDiffAt.mdifferentiableAt (by simp))
    (hc.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact ContinuousLinearEquiv.map_eq_zero_iff (hθ.mfderivToContinuousLinearEquiv (by simp))

/-- A smooth loop of the punctured plane is a simple closed curve of the surface. -/
theorem exists_curve_of_isLoop (hθ : ∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ θ z)
    (hi : InjOn θ {0}ᶜ) {c : ℝ → ℂ} (hc : IsLoop c) (h0 : ∀ t, c t ≠ 0) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.toFun = θ ∘ c :=
  ⟨⟨θ ∘ c, fun t => (hθ _ (h0 t)).contMDiffAt.comp t hc.contDiff.contMDiff.contMDiffAt,
    fun t => congrArg θ (hc.periodic t), fun s t h => hc.inj s t (hi (h0 s) (h0 t) h),
    fun t h => hc.deriv_ne t
      ((mfderiv_comp_plane_eq_zero (hθ _ (h0 t)) hc.contDiff.contDiffAt).1 h)⟩, rfl⟩

/-- A simple closed curve in a punctured plane of the surface is a smooth loop of the plane. -/
theorem exists_isLoop_of_curve (hθ : ∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ θ z)
    (hi : InjOn θ {0}ᶜ) (γ : SimpleClosedCurve (𝓡 2) F) (hγ : ∀ t, γ t ∈ θ '' {0}ᶜ) :
    ∃ c : ℝ → ℂ, IsLoop c ∧ (∀ t, c t ≠ 0) ∧ ∀ t, θ (c t) = γ t := by
  let Φ := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (I := 𝓘(ℝ, ℂ)) (J := 𝓡 2) (n := ∞)
    (f := θ) (U := {0}ᶜ) (fun v => hθ v v.2) hi isOpen_compl_singleton
  set c : ℝ → ℂ := fun t => Φ.invFun (γ t) with hcdef
  have h0 : ∀ t, c t ≠ 0 := fun t => Φ.map_target (hγ t)
  have hc : ∀ t, θ (c t) = γ t := fun t => Φ.right_inv (hγ t)
  have hcd : ContDiff ℝ ∞ c := contMDiff_iff_contDiff.1 fun t =>
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (hγ t))).comp t (γ.contMDiff_toFun t)
  refine ⟨c, ⟨hcd, fun t => hi (h0 _) (h0 _) (by rw [hc, hc]; exact γ.periodic t),
    fun s t h => γ.injective_mod s t (by rw [← hc, ← hc, h]), fun t h => γ.immersion t ?_⟩, h0, hc⟩
  rw [show γ.toFun = θ ∘ c from funext fun t => (hc t).symm]
  exact (mfderiv_comp_plane_eq_zero (hθ _ (h0 t)) hcd.contDiffAt).2 h

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- In a punctured plane of a surface a simple closed curve that is not null-homotopic in the
surface is isotopic to the unit circle. -/
theorem exists_isotopy_circle (o : ManifoldOrientation (𝓡 2) F)
    (hθ : ∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ θ z) (hi : InjOn θ {0}ᶜ) {U : Set F}
    (hU : IsOpen U) (hθU : θ '' {0}ᶜ ⊆ U) {γ : SimpleClosedCurve (𝓡 2) F}
    (hγ : ∀ t, γ t ∈ θ '' {0}ᶜ) (hn : ∀ z, ¬ LoopHomotopic γ.toFun fun _ => z) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' (θ '' sphere 0 1) = γ.range := by
  obtain ⟨c, hc, h0, hθc⟩ := exists_isLoop_of_curve hθ hi γ hγ
  -- the loop lies in an annulus
  have hcc := hc.contDiff.continuous
  have hK : IsCompact (range c) := hc.periodic.compact_of_continuous one_ne_zero hcc
  obtain ⟨_, ⟨tm, rfl⟩, hmin⟩ := hK.exists_isMinOn (range_nonempty c) continuous_norm.continuousOn
  obtain ⟨_, ⟨tM, rfl⟩, hmax⟩ := hK.exists_isMaxOn (range_nonempty c) continuous_norm.continuousOn
  have hpos : 0 < ‖c tm‖ := norm_pos_iff.2 (h0 tm)
  obtain ⟨a, ha, ha1, hac⟩ : ∃ a > 0, a < 1 ∧ a < ‖c tm‖ :=
    ⟨min 1 ‖c tm‖ / 2, by positivity, by linarith [min_le_left 1 ‖c tm‖],
      by linarith [min_le_right 1 ‖c tm‖]⟩
  obtain ⟨b, hb1, hbc⟩ : ∃ b > 1, ‖c tM‖ < b :=
    ⟨‖c tM‖ + 1 + 1, by linarith [norm_nonneg (c tM)], lt_add_of_lt_of_nonneg
        (lt_add_of_pos_right _ zero_lt_one) zero_le_one⟩
  obtain ⟨T, ⟨K, -, hKs, hfix⟩, hT⟩ := hc.exists_motion_annulus ha ha1 hb1
    (fun t => ⟨hac.trans_le (hmin ⟨t, rfl⟩), (hmax ⟨t, rfl⟩ : ‖c t‖ ≤ ‖c tM‖).trans_lt hbc⟩) (by
      rintro ⟨f, hf, hf0, hfc⟩
      refine hn _ (loopHomotopic_const_of_singularDisc (f := θ ∘ f) (fun z hz =>
        (hθ _ (hf0 z hz)).contMDiffAt.continuousAt.comp_continuousWithinAt (hf z hz)) fun t => ?_)
      rw [comp_apply, hfc, hθc])
  have hT0 : ∀ u, ∀ z ≠ 0, T.toFun u z ≠ 0 := fun u z hz h => by
    have h00 : T.toFun u 0 = 0 := hfix u 0 fun h => by
      have := (hKs h).1
      rw [norm_zero] at this
      exact ha.not_ge this.le
    exact hz (LeftInverse.injective (T.left_inv u) (h.trans h00.symm))
  have hcirc : ∀ t, circleMap 0 1 (2 * π * t) ≠ 0 := fun t => circleMap_ne_center one_ne_zero
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      fun q : ℝ × ℝ => θ (T.toFun q.1 (circleMap 0 1 (2 * π * q.2))) := fun q =>
    (hθ _ (hT0 q.1 _ (hcirc q.2))).contMDiffAt.comp q (ContDiffAt.contMDiffAt (by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => T.toFun p.1 p.2 := by
        rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact T.contMDiff_toFun
      exact (h1.comp (contDiff_fst.prodMk (isLoop_circle.contDiff.comp contDiff_snd))).contDiffAt))
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_of_family o hsmooth (fun u _ => by
    let D : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := ⟨⟨T.toFun u, T.invFun u, T.left_inv u, T.right_inv u⟩,
      T.contMDiff_toFun_apply u, T.contMDiff_invFun_apply u⟩
    obtain ⟨δ, hδ⟩ := exists_curve_of_isLoop (θ := θ ∘ D) (fun z hz =>
      (D.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := F) (hθ _ (hT0 u z hz)))
      (fun z hz w hw h => D.injective (hi (hT0 u z hz) (hT0 u w hw) h)) isLoop_circle hcirc
    exact ⟨δ, congrFun hδ⟩) (fun u t => by
      simp only [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, periodic_circleMap 0 1 _]) hU
    fun u _ t => hθU ⟨_, hT0 u _ (hcirc t), rfl⟩
  have hsphere : sphere (0 : ℂ) 1 = range fun t : ℝ => circleMap 0 1 (2 * π * t) := by
    have hs : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
    rw [← abs_one (α := ℝ), ← range_circleMap, abs_one, ← hs.range_comp]
    rfl
  refine ⟨h, hh, ?_⟩
  rw [SimpleClosedCurve.range, show γ.toFun = θ ∘ c from funext fun t => (hθc t).symm, range_comp,
    ← hT, hsphere, ← range_comp, ← range_comp, ← range_comp, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  simpa [T.zero] using hmove t

end FurtherProofs.DInvariant.CurveIsotopy
