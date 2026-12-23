/-
Almost every curve of a family is transverse to a given curve.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Families of curves and transversality

In a map of the plane to a surface the first coordinate is the parameter of a curve and the second
one numbers the curves.  For almost every number the curve is transverse to a given smooth curve at
the points where the map is a local diffeomorphism.

## Main results

* `FurtherProofs.ContactClass.ae_transverse`: the theorem.
-/

open Set Function Filter Topology MeasureTheory FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {Ψ : ℝ × ℝ → S} {α : ℝ → S}

/-- The velocity of a curve that is read in a map of the plane. -/
theorem curveVelocity_eq_mfderiv {q : ℝ → ℝ × ℝ} {s : ℝ} {v : ℝ × ℝ}
    (hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Ψ (q s)) (hq : HasDerivAt q v s)
    (hα : α =ᶠ[𝓝 s] Ψ ∘ q) : curveVelocity α s = Isotopy.bandDeriv Ψ (q s) v := by
  have h : curveVelocity α s = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Ψ ∘ q) s (1 : ℝ) := by
    rw [curveVelocity, hα.mfderiv_eq]
    rfl
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Ψ ∘ q) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Ψ (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q s (1 : ℝ)) :=
    mfderiv_comp_apply s hΨ hq.hasFDerivAt.hasMFDerivAt.mdifferentiableAt _
  rw [hq.hasFDerivAt.hasMFDerivAt.mfderiv] at hc
  exact h.trans (hc.trans (congrArg (Isotopy.bandDeriv Ψ (q s)) (one_smul ℝ v)))

/-- **Almost every curve of a family is transverse** to a given one where the family is a local
diffeomorphism. -/
theorem ae_transverse {D : Set (ℝ × ℝ)}
    (hΨ : ∀ p ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Ψ p)
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) :
    ∀ᵐ c : ℝ, ∀ θ t, (θ, c) ∈ D → Ψ (θ, c) = α t →
      signedArea (curveVelocity (fun u => Ψ (u, c)) θ) (curveVelocity α t) ≠ 0 := by
  classical
  let V : ℝ × ℝ → Set (ℝ × ℝ) := fun p =>
    if h : p ∈ D then (hΨ p h).localInverse.target else univ
  obtain ⟨T, hTD, hT, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := D) (f := V)
    fun p hp => mem_nhdsWithin_of_mem_nhds <| by
      simp only [V, dif_pos hp]
      exact (hΨ p hp).localInverse.open_target.mem_nhds (hΨ p hp).localInverse_mem_target
  -- the critical values of the second coordinate
  have hnull : ∀ p ∈ T, ∀ᵐ c : ℝ, ∀ θ t, (θ, c) ∈ D → (θ, c) ∈ V p → Ψ (θ, c) = α t →
      signedArea (curveVelocity (fun u => Ψ (u, c)) θ) (curveVelocity α t) ≠ 0 := fun p hp => by
    have hloc := hΨ p (hTD hp)
    set Φ := hloc.localInverse
    have hV : V p = Φ.target := dif_pos (hTD hp)
    let q : ℝ → ℝ × ℝ := Φ ∘ α
    have hq : ∀ t, α t ∈ Φ.source → ContDiffAt ℝ ∞ q t := fun t ht =>
      contMDiffAt_iff_contDiffAt.1 ((hloc.localInverse_contMDiffOn.contMDiffAt
        (hloc.localInverse_open_source.mem_nhds ht)).comp t (hα t))
    have h0 : volume ((fun t => (q t).2) '' {t | α t ∈ Φ.source ∧ (deriv q t).2 = 0}) = 0 := by
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv q t).2) (fun t ht => ?_)
        fun t ht => ?_
      · have hd := ((hq t ht.1).differentiableAt (by simp)).hasDerivAt
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          hd).hasFDerivAt.hasFDerivWithinAt
      · simp [ht.2, ContinuousLinearMap.det]
    filter_upwards [compl_mem_ae_iff.2 h0] with c hc θ t hθD hθ he
    rw [hV] at hθ
    have hs : Φ.symm (θ, c) = Ψ (θ, c) :=
      (hloc.localInverse_right_inv (Φ.map_target hθ)).symm.trans (congrArg Ψ (Φ.right_inv hθ))
    have ht : α t ∈ Φ.source := he ▸ hs ▸ Φ.map_target hθ
    have hqt : q t = (θ, c) := (congrArg Φ he.symm).trans (hloc.localInverse_left_inv hθ)
    have hd := ((hq t ht).differentiableAt (by simp)).hasDerivAt
    have hv : (deriv q t).2 ≠ 0 := fun h => hc ⟨t, ⟨ht, h⟩, congrArg Prod.snd hqt⟩
    have hqe : α =ᶠ[𝓝 t] Ψ ∘ q := by
      filter_upwards [hα.continuous.continuousAt.preimage_mem_nhds
        (hloc.localInverse_open_source.mem_nhds ht)] with u hu
      exact (hloc.localInverse_right_inv hu).symm
    have hΨθ := hΨ _ hθD
    have hm := hΨθ.mdifferentiableAt (by simp)
    rw [curveVelocity_eq_mfderiv (α := fun u => Ψ (u, c)) (q := fun u => (u, c)) hm
      ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ c)) EventuallyEq.rfl,
      curveVelocity_eq_mfderiv (hqt ▸ hm) hd hqe, hqt, Isotopy.signedArea_map]
    exact mul_ne_zero (by simpa using hv)
      (Isotopy.signedArea_unit_ne_zero (hΨθ.bijective_mfderiv (by simp)).1)
  filter_upwards [(ae_ball_iff hT).2 hnull] with c hc θ t hθ he
  obtain ⟨p, hp, hpV⟩ := mem_iUnion₂.1 (hcov hθ)
  exact hc p hp θ t hθ hpV he

end FurtherProofs.ContactClass

end
