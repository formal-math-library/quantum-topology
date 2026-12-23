/-
The Riemann sphere as a holomorphic sphere in its first power.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.HeegaardFloer.FirstPowerHolomorphic
import Mathlib.Tactic

/-!
# Holomorphic spheres in the first power of the sphere

## Main results

* `HeegaardFloer.FirstPower.exists_sphere_through`: through every point `w` of the plane there is a
  holomorphic sphere in the first power of the Riemann sphere that meets the point `∞` once.
-/

namespace HeegaardFloer.FirstPower

open Canon.Models.RiemannSphereOnePoint

open scoped Manifold ContDiff Topology

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface FirstPower.chartedSpace

/-- The maps `ζ + w` and `1/ζ + w` of the plane to the Riemann sphere are holomorphic, agree under
`ζ ↦ 1/ζ`, and the second takes the value `∞` once in the unit disc, transversally. -/
theorem exists_sphere_through (w : ℂ) :
    ∃ u v : C(ℂ, Fin 1 → OnePoint ℂ), (∀ ζ : ℂ, u ζ = fun _ => ((ζ + w : ℂ) : OnePoint ℂ)) ∧
      (∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) ∧
      (∀ f ∈ ({u, v} : Set C(ℂ, Fin 1 → OnePoint ℂ)),
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ f ∧
          ∀ ζ : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) f ζ Complex.I =
            complexStructure (Fin 1 → OnePoint ℂ) (f ζ)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) f ζ (1 : ℂ))) ∧
      HasMultiplicity (fun p : Fin 1 → OnePoint ℂ => p) OnePoint.infty
        (v.restrict (Metric.closedBall (0 : ℂ) 1)) 1 := by
  let h : ℂ → OnePoint ℂ := fun c => if c = 0 then OnePoint.infty else ((c⁻¹ + w : ℂ) : OnePoint ℂ)
  let G₀ : ℂ → ℂ := fun c => c / (1 + w * c)
  have h0 : h 0 = OnePoint.infty := if_pos rfl
  have hne : ∀ {c : ℂ}, c ≠ 0 → h c = ((c⁻¹ + w : ℂ) : OnePoint ℂ) := fun hc => if_neg hc
  have hG₀ : ContDiffAt ℂ ω G₀ 0 :=
    contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by simp)
  have hev : ∀ᶠ c in 𝓝 (0 : ℂ), h c = sphereInv (G₀ c : OnePoint ℂ) := by
    have hnear : ∀ᶠ c in 𝓝 (0 : ℂ), 1 + w * c ≠ 0 :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
        (by simp)
    filter_upwards [hnear] with c hc
    by_cases hc0 : c = 0
    · subst hc0; simp [h0, G₀]
    · rw [hne hc0, sphereInv_coe_of_ne (div_ne_zero hc0 hc), inv_div]
      congr 1
      field_simp
  have hcont : ∀ c, ContinuousAt h c := fun c => by
    by_cases hc : c = 0
    · subst hc
      exact ((continuous_sphereInv.comp OnePoint.continuous_coe).continuousAt.comp
        hG₀.continuousAt).congr (hev.mono fun _ he => he.symm)
    · refine ContinuousAt.congr ?_ ((eventually_ne_nhds hc).mono fun x hx => (hne hx).symm)
      exact OnePoint.continuous_coe.continuousAt.comp
        ((continuousAt_inv₀ hc).add continuousAt_const)
  let u : C(ℂ, Fin 1 → OnePoint ℂ) := ⟨fun ζ _ => ((ζ + w : ℂ) : OnePoint ℂ),
    continuous_pi fun _ => OnePoint.continuous_coe.comp (continuous_id.add continuous_const)⟩
  let v : C(ℂ, Fin 1 → OnePoint ℂ) :=
    ⟨fun c _ => h c, continuous_pi fun _ => continuous_iff_continuousAt.2 hcont⟩
  refine ⟨u, v, fun ζ => rfl, fun ζ hζ => funext fun _ => ?_, ?_, ?_⟩
  · show ((ζ + w : ℂ) : OnePoint ℂ) = h ζ⁻¹
    rw [hne (inv_ne_zero hζ), inv_inv]
  · have hu : ∀ ζ : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ u ζ ∧
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) u ζ Complex.I =
          Complex.I • (show Fin 1 → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) u ζ (1 : ℂ)) := fun ζ =>
      holomorphicAt_of_chart (G := fun c => c + w) u.continuous.continuousAt
        (contDiffAt_id.add contDiffAt_const) (Filter.Eventually.of_forall fun c => chartZero_coe _)
    have hv : ∀ ζ : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ v ζ ∧
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) v ζ Complex.I =
          Complex.I • (show Fin 1 → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) v ζ (1 : ℂ)) := fun ζ => by
      by_cases hζ : ζ = 0
      · subst hζ
        refine holomorphicAt_of_chart v.continuous.continuousAt hG₀ ?_
        filter_upwards [hev] with c hc
        show chartAt ℂ (h 0) (h c) = G₀ c
        rw [h0, hc]
        show chartInfty (sphereInv (G₀ c : OnePoint ℂ)) = G₀ c
        rw [chartInfty_apply, sphereInv_sphereInv, chartZero_coe]
      · refine holomorphicAt_of_chart (G := fun c => c⁻¹ + w) v.continuous.continuousAt
          ((contDiffAt_inv ℂ hζ).add contDiffAt_const) ?_
        filter_upwards [eventually_ne_nhds hζ] with c hc
        show chartAt ℂ (h ζ) (h c) = _
        rw [hne hζ, hne hc]
        exact chartZero_coe _
    rintro f (rfl | rfl)
    · exact ⟨fun ζ => (hu ζ).1, fun ζ => (hu ζ).2⟩
    · exact ⟨fun ζ => (hv ζ).1, fun ζ => (hv ζ).2⟩
  · have hext : ∀ c ∈ Metric.closedBall (0 : ℂ) 1,
        diskExtension (v.restrict (Metric.closedBall (0 : ℂ) 1)) c = v c := fun c hc => by
      rw [diskExtension, dif_pos hc]; rfl
    refine ⟨{0}, fun _ => 1, fun c hc => ?_, fun c₀ hc₀ => ?_, by simp⟩
    · rw [Finset.mem_singleton, hext c hc]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, k, hk⟩
        obtain rfl : p = v c := hp
        by_contra hc0
        change h c = OnePoint.infty at hk
        rw [hne hc0] at hk
        exact OnePoint.coe_ne_infty _ hk
      · rintro rfl
        exact ⟨v 0, rfl, 0, h0⟩
    · obtain rfl : c₀ = 0 := Finset.mem_singleton.1 hc₀
      have he := hext 0 (Metric.mem_closedBall_self zero_le_one)
      refine ⟨by simp, fun p hp => ?_, h, ContinuousLinearMap.id ℝ ℂ, h0, hcont 0, ?_, ?_,
        Or.inl rfl, by simp [ContinuousLinearMap.det]⟩
      · obtain rfl : p = v 0 := hp.trans he
        exact ⟨0, h0, fun k _ => Subsingleton.elim k 0⟩
      · filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with c hc
        exact ⟨v c, (hext c hc).symm, 0, rfl⟩
      · have hd : HasDerivAt G₀ 1 0 := by
          have := (hasDerivAt_id (0 : ℂ)).div
            (((hasDerivAt_id (0 : ℂ)).const_mul w).const_add 1) (by simp)
          simpa [G₀, Pi.div_def] using this
        have hd' : HasFDerivAt G₀ (ContinuousLinearMap.id ℝ ℂ) 0 := by
          refine (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
          ext x
          simp
        refine hd'.congr_of_eventuallyEq ?_
        filter_upwards [hev] with c hc
        show chartInfty (h c) = G₀ c
        rw [hc, chartInfty_apply, sphereInv_sphereInv, chartZero_coe]

end HeegaardFloer.FirstPower
