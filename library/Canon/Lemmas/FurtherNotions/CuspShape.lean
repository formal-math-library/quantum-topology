/-
The shape of the cusp of a hyperbolic knot.
-/
import Canon.Knot.GeometricCurve
import Canon.Lemmas.Knot.PeripheralCommute
import Canon.Lemmas.FurtherNotions.LogCoordinate

/-!
# The shape of the cusp

At the complete structure the meridian and the longitude of a hyperbolic knot act on the boundary
of hyperbolic space by translations `z ↦ z + a` and `z ↦ z + b`.  The shape `b / a` of the cusp is
the derivative `dv/du` of `v = log ℓ` by `u = log m` on the geometric component.

## Main results

* `FurtherNotions.CuspShape.exists_translations`: the two translations and their ratio.
-/

noncomputable section

open Filter TopologicalRecursion Matrix Knot
open scoped Topology Manifold MatrixGroups

namespace FurtherNotions.CuspShape

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {x ℓ : X → ℂ} {c : X}
  {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Where the eigenvalue of the longitude of a geometric curve is not zero it is analytic. -/
theorem analyticAt_longitude (h : IsGeometricCurve K x ℓ c) {p : X} (hp : ℓ p ≠ 0) :
    AnalyticAt ℂ (ℓ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
  have h1 := (h.meromorphic p).2
  refine h1.meromorphicOrderAt_nonneg_iff_analyticAt.1
    (h1.meromorphicOrderAt_eq_zero_iff.2 ?_).ge
  rwa [Function.comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]

/-- At the complete structure the eigenvalue of the longitude is `-1`. -/
theorem longitude_eq (h : IsGeometricCurve K x ℓ c) : ℓ c = -1 := by
  obtain ⟨y, μ, l, ρ, -, -, -, -, hl, hev⟩ := h.deforms_faithful
  exact hev.self_of_nhds.2.2.1.symm.trans hl

/-- The product of a continuous function with one that vanishes and is differentiable there. -/
theorem hasDerivAt_mul {b f : ℂ → ℂ} {f' : ℂ} (hb : ContinuousAt b 0) (hf : HasDerivAt f f' 0)
    (h0 : f 0 = 0) : HasDerivAt (fun ζ => b ζ * f ζ) (b 0 * f') 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine ((hb.tendsto.mono_left nhdsWithin_le_nhds).mul hf).congr fun ζ => ?_
  simp [slope_def_field, h0, mul_div_assoc]

/-- **The shape of the cusp.** The ratio of the translations is `dv/du`. -/
theorem exists_translations [RiemannSurface X] (h : IsGeometricCurve K x ℓ c)
    (hc : c ∈ logRegularSet x) :
    ∃ (y : K.complement) (μ l : FundamentalGroup K.complement y)
      (ρ : FundamentalGroup K.complement y →* SL(2, ℂ)) (a b : ℂ), IsPeripheralPair K μ l ∧
        FockGoncharov.IsDiscreteFaithful
          ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ) ∧
        (ρ μ : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, a; 0, 1] ∧
        (ρ l : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, b; 0, 1] ∧ a ≠ 0 ∧
          b / a = dlog ℓ c / (dlog x c / 2) := by
  obtain ⟨y, μ, l, ρ, hp, hcont, hdf, hμ, hl, hev⟩ := h.deforms_faithful
  obtain ⟨σ, hσ0, hσ, -, hζ⟩ := LogCoordinate.exists_coordinate hc h.map_point
  obtain ⟨hl0, hμ0, -, -⟩ := hev.self_of_nhds
  have hℓc := longitude_eq h
  have hdet : ∀ A : SL(2, ℂ), A 1 0 = 0 → A 0 0 * A 1 1 = 1 := fun A hA => by
    have h1 := A.det_coe
    rwa [det_fin_two, hA, mul_zero, sub_zero] at h1
  have hent : ∀ γ (i j : Fin 2), ContinuousAt (fun ζ => (ρ (σ ζ) γ) i j) 0 := fun γ i j => by
    have h1 : Continuous fun A : SL(2, ℂ) => A i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact h1.continuousAt.comp
      (ContinuousAt.comp (g := fun q => ρ q γ) (hσ0.symm ▸ (hcont γ).self_of_nhds) hσ)
  have hevσ := (hσ0 ▸ hσ.tendsto : Tendsto σ (𝓝 0) (𝓝 c)).eventually hev
  -- the eigenvalue of the meridian is `-exp (ζ / 2)`
  have hm : ∀ᶠ ζ in 𝓝 0, (ρ (σ ζ) μ) 0 0 = -Complex.exp (ζ / 2) := by
    have h1 : ContinuousAt (fun ζ => (ρ (σ ζ) μ) 0 0 - Complex.exp (ζ / 2)) 0 :=
      (hent μ 0 0).sub (by fun_prop)
    filter_upwards [h1.eventually_ne (y := 0) (by norm_num [hσ0, hμ]), hevσ, hζ]
      with ζ h2 ⟨_, _, _, h3⟩ ⟨h4, _⟩
    have h5 : Complex.exp (ζ / 2) ^ 2 = Complex.exp ζ := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 ?_).resolve_left h2)
    linear_combination h3 + h4 - h5
  -- meridian and longitude commute
  have hcomm : ∀ᶠ ζ in 𝓝 0, (ρ (σ ζ) μ) 0 1 * (ℓ (σ ζ) - (ℓ (σ ζ))⁻¹) =
      (ρ (σ ζ) l) 0 1 * (Complex.exp (-(ζ / 2)) - Complex.exp (ζ / 2)) := by
    filter_upwards [hm, hevσ] with ζ h1 ⟨h2, h3, h4, _⟩
    have h5 := congrArg (fun A : SL(2, ℂ) => A 0 1)
      ((commute_of_isPeripheralPair hp).map (ρ (σ ζ))).eq
    have h6 := hdet _ h2
    have h7 := hdet _ h3
    simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at h5
    rw [h4] at h5 h6
    rw [h1] at h5 h7
    rw [Complex.exp_neg, inv_eq_of_mul_eq_one_right h6,
      inv_eq_of_mul_eq_one_right (b := -(ρ (σ ζ) μ) 1 1) (by linear_combination h7)]
    linear_combination -h5
  have hdℓ : HasDerivAt (ℓ ∘ σ) (-dlog ℓ c / dlog x c) 0 := by
    have h1 := hζ.self_of_nhds.2 ℓ (-dlog ℓ c)
    rw [hσ0] at h1
    refine h1 ((analyticAt_longitude h (by simp [hℓc])).differentiableAt.hasDerivAt.congr_deriv ?_)
    rw [dlog, logDeriv_apply]
    simp [hℓc, div_neg]
  have h1 := hasDerivAt_mul (hent μ 0 1) (hdℓ.fun_sub (hdℓ.fun_inv (by simp [hσ0, hℓc])))
    (by norm_num [hσ0, hℓc])
  have h2 := hasDerivAt_mul (hent l 0 1)
    (f := fun ζ => Complex.exp (-(ζ / 2)) - Complex.exp (ζ / 2))
    (((hasDerivAt_id' (0 : ℂ)).div_const 2).fun_neg.cexp.fun_sub
      ((hasDerivAt_id' (0 : ℂ)).div_const 2).cexp) (by simp)
  have h3 := h1.unique (h2.congr_of_eventuallyEq hcomm)
  have hmat : ∀ A : SL(2, ℂ), A 1 0 = 0 → A 0 0 = -1 →
      (A : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, -A 0 1; 0, 1] := fun A hA hA' => by
    have h4 := hdet A hA
    rw [hA'] at h4
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, hA']
    linear_combination -h4
  have ha : (ρ c μ) 0 1 ≠ 0 := fun h4 => by
    have h5 : ρ c μ = -1 := Subtype.ext <| by
      rw [hmat _ hμ0 hμ, h4]
      simp [Matrix.one_fin_two]
    have h6 : μ = 1 := hdf.1 <| by
      rw [map_one, MonoidHom.comp_apply, h5]
      refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun g => by simp)
    rw [h6, map_one] at hμ
    norm_num at hμ
  refine ⟨y, μ, l, ρ c, -(ρ c μ) 0 1, -(ρ c l) 0 1, hp, hdf, hmat _ hμ0 hμ, hmat _ hl0 hl,
    neg_ne_zero.2 ha, ?_⟩
  rw [neg_div_neg_eq, div_eq_iff ha]
  norm_num [hσ0, hℓc] at h3
  linear_combination h3

end FurtherNotions.CuspShape

end
