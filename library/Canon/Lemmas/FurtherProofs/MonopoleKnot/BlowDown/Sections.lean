/-
The derivative of a section of the basepoint bundle along pairs and along the blow-up.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.MonopoleFloer.Count

/-!
# Sections of the basepoint bundle along pairs

A section of the basepoint bundle is smooth along finite-dimensional families of points of the
blow-up, so it obeys the chain rule.  Off the boundary its derivative can be taken along lines of
pairs.

## Main results

* `FurtherProofs.MonopoleKnot.hasDerivAt_section`: the chain rule.
* `FurtherProofs.MonopoleKnot.sectionDeriv_liftTangent`: the derivative along pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {p : Y} {σ : BlownUp Y → ℂ}

/-- **The chain rule for sections.**  Along a smooth path of triples a section of the basepoint
bundle has the derivative that it has along the velocity of the path. -/
theorem hasDerivAt_section (hσ : IsBasepointSection e (direction he u) p σ) {c : ℝ → BlownUp Y}
    (hc : IsSmoothTangentPath (coordinates c)) :
    HasDerivAt (fun s => σ (c s))
      (deriv (fun s : ℝ => σ ((c 0).move s (tangentTimeDeriv (coordinates c) 0))) 0) 0 := by
  obtain ⟨w, hw, h1, h2⟩ := exists_isSmoothFamily_eq_add_smul hc.1
  have hr : IsSmoothFamily fun t => ((fun _ _ => (c t).radius, 0) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_pi_space.2 fun _ => hc.2.contMDiff.comp contMDiff_fst, contMDiff_const⟩
  obtain ⟨v, hv, h3, h4⟩ := exists_isSmoothFamily_eq_add_smul hr
  set ρ : ℝ → ℝ := fun t => (v t).1 p 0 with hρ
  have hρs : ContDiff ℝ ∞ ρ := contDiff_pi.1 (contDiff_of_isSmoothFamily hv p).1 0
  have h5 : ∀ t, (c t).radius = (c 0).radius + t * ρ t := fun t =>
    congrFun (congrFun (congrArg Prod.fst (h3 t)) p) 0
  set F : (Fin 2 → ℝ) → BlownUp Y := fun x =>
    (c 0).move (x 0) ((w (x 1)).1, ρ (x 1), (w (x 1)).2) with hF
  have hFs : IsSmoothPointFamily F := by
    have hp : ∀ i, ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun x : (Fin 2 → ℝ) × Y => x.1 i := fun i =>
      (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contMDiff.comp contMDiff_fst
    have h0 := isSmoothField_slice hc.1 0
    exact ⟨⟨(h0.1.comp contMDiff_snd).add ((hp 0).smul (hw.1.comp ((hp 1).prodMk contMDiff_snd))),
      (h0.2.comp contMDiff_snd).add ((hp 0).smul (hw.2.comp ((hp 1).prodMk contMDiff_snd)))⟩,
      contDiff_const.add ((contDiff_apply ℝ ℝ 0).mul (hρs.comp (contDiff_apply ℝ ℝ 1)))⟩
  have e1 : ∀ s : ℝ, F ![s, s] = c s := fun s =>
    BlownUp.ext (congrArg Prod.fst (h1 s)).symm (h5 s).symm (congrArg Prod.snd (h1 s)).symm
  have e2 : ∀ s : ℝ, F ![s, 0] = (c 0).move s (tangentTimeDeriv (coordinates c) 0) := fun s => by
    have h6 : ((w 0).1, ρ 0, (w 0).2) = tangentTimeDeriv (coordinates c) 0 := by
      have hpi : ∀ {f : ℝ → Fin 3 → ℝ}, ContDiff ℝ ∞ f → ∀ k,
          deriv f 0 k = deriv (fun s => f s k) 0 := fun hf k =>
        congrFun (deriv_pi fun k => (contDiff_pi.1 hf k).differentiable (by simp) 0) k
      rw [timeDeriv_one] at h2 h4
      refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ ?_)
      · rw [h2]
        exact hpi (contDiff_of_isSmoothFamily hc.1 y).1 k
      · simp only [hρ, h4]
        exact hpi (contDiff_of_isSmoothFamily hr p).1 0
      · rw [h2]
        rfl
    rw [← h6]
    rfl
  have e3 : ∀ s : ℝ, F ![0, s] = F 0 := fun s => by simp [hF, BlownUp.move]
  have h6 := hasDerivAt_diagonal ((hσ.2 2 F hFs).differentiable (by simp) 0) fun s => by rw [e3]
  simpa only [e1, e2] using h6

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The derivative of a section along a variation on the blow-up is the one along the line of pairs
below it. -/
theorem sectionDeriv_liftTangent (hσ : IsBasepointSection e (direction he u) p σ)
    {w k : ℝ → MonopoleFloer.Field Y} (hx : IsSmoothField (w 0)) (h0 : (w 0).2 ≠ 0)
    (hh : IsSmoothField (k 0)) :
    sectionDeriv σ (fun t => blowUp e (w t)) (fun t => liftTangent e (blowUp e (w t)) (k t)) =
      deriv (fun s : ℝ => σ (blowUp e (w 0 + s • k 0))) 0 := by
  set x := w 0
  set h := k 0
  -- a bounded function of the time keeps the spinor away from zero
  obtain ⟨ρ, hρ, hρ0, h1⟩ : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ᶠ s in 𝓝 0, ρ s = s) ∧
      ∀ s, (x + ρ s • h).2 ≠ 0 := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    have hy' : 0 < ‖x.2 y‖ := norm_pos_iff.2 hy
    set δ : ℝ := ‖x.2 y‖ / (‖h.2 y‖ + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    let f : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ0, half_lt_self hδ0⟩
    refine ⟨fun s => f s * s, f.contDiff.mul contDiff_id, ?_, fun s h1 => ?_⟩
    · filter_upwards [f.eventuallyEq_one] with s hs
      simp [hs]
    · have h2 : |f s * s| ≤ δ := by
        rcases le_total δ |s| with h | h
        · rw [f.zero_of_le_dist (by simpa using h)]
          simpa using hδ0.le
        · rw [abs_mul, abs_of_nonneg f.nonneg]
          exact (mul_le_of_le_one_left (abs_nonneg s) f.le_one).trans h
      have h3 : x.2 y = -((f s * s) • h.2 y) := eq_neg_of_add_eq_zero_left (congrFun h1 y)
      have h4 : ‖x.2 y‖ ≤ δ * ‖h.2 y‖ := by
        conv_lhs => rw [h3, norm_neg, norm_smul, Real.norm_eq_abs]
        gcongr
      have h5 : δ * (‖h.2 y‖ + 1) = ‖x.2 y‖ := div_mul_cancel₀ _ (by positivity)
      linarith
  set z : ℝ → MonopoleFloer.Field Y := fun s => x + ρ s • h with hz
  have hzs : IsSmoothFamily z := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ρ p.1 :=
      hρ.contMDiff.comp contMDiff_fst
    exact ⟨(hx.1.comp contMDiff_snd).add (h2.smul (hh.1.comp contMDiff_snd)),
      (hx.2.comp contMDiff_snd).add (h2.smul (hh.2.comp contMDiff_snd))⟩
  have hs := isSmoothTangentPath_blowUp he hzs h1
  have hz0 : z 0 = x := by simp [hz, hρ0.self_of_nhds]
  have hc := fun t => isConfiguration_blowUp he (isSmoothField_slice hzs t) (h1 t)
  have hv : tangentTimeDeriv (coordinates fun t => blowUp e (z t)) 0 =
      liftTangent e (blowUp e x) h := by
    have h2 := isTangent_tangentTimeDeriv he hs (fun t => (hc t).1) 0
    have h3 := liftTangent_pushTangent he (hc 0).1 (hc 0).2.ne' h2.1.2.continuous h2.2
    have h4 : (fun t => (blowUp e (z t)).blowDown) = z := funext fun t =>
      blowDown_blowUp he (isSmoothField_slice hzs t) (h1 t)
    rw [← timeDeriv_blowDown hs, h4, hz0] at h3
    have h5 : HasDerivAt ρ 1 0 := (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hρ0
    have h6 : timeDeriv 1 z 0 = h := by
      rw [timeDeriv_one]
      refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
      · exact ((h5.smul_const (h.1 y)).const_add (x.1 y)).deriv.trans (one_smul _ _)
      · exact ((h5.smul_const (h.2 y)).const_add (x.2 y)).deriv.trans (one_smul _ _)
    rw [← h3, h6]
  have h2 := (hasDerivAt_section hσ hs).deriv
  rw [hv, hz0] at h2
  refine Eq.trans h2.symm (EventuallyEq.deriv_eq ?_)
  filter_upwards [hρ0] with s hs
  simp [hz, hs]

end FurtherProofs.MonopoleKnot
