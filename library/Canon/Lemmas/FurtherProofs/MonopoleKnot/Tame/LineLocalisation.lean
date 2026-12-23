/-
Localisation along a curve in the dual of a vector space.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Localisation

/-!
# Localisation along a curve

The case of a curve `y` in the dual of a vector space `V`, with a vector field `W` along it and a
function `m`.  If the integrals of the distribution `m - div W` against the functions `cos (v + r)`
vanish for all `v` in `V`, then `W` is tangent to the curve.  If `W` is zero, so is `m`.  Both
follow from the case of surfaces: the curve times an interval is a surface.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_eq_deriv`: the vector field is tangent.
* `FurtherProofs.MonopoleKnot.eq_zero_of_integral_mul_cos`: the function is zero.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter Real

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Localisation along a curve.**  A vector field `W` along a curve `y` in the dual of a vector
space is tangent to the curve at a point if the distribution `m - div W` on the curve vanishes. -/
theorem exists_forall_eq_deriv {y W : V →ₗ[ℝ] ℝ → ℝ} {m : ℝ → ℝ} {t₀ : ℝ}
    (hy : ∀ v, ContDiff ℝ ∞ (y v)) (hW : ∀ v, Continuous (W v)) (hm : Continuous m)
    (hWi : ∀ v, Integrable (W v)) (hmi : Integrable m)
    (h : ∀ v r, ∫ t, m t * cos (y v t + r) - W v t * sin (y v t + r) = 0)
    (hinj : ∀ t, (∀ v, y v t = y v t₀) → t = t₀)
    (hends : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → ∃ z : V → ℝ,
      (∀ v, Tendsto (y v) l (𝓝 (z v))) ∧ ∃ v, z v ≠ y v t₀)
    (himm : ∃ v, deriv (y v) t₀ ≠ 0) : ∃ c, ∀ v, W v t₀ = c * deriv (y v) t₀ := by
  let y' : V × ℝ →ₗ[ℝ] ℝ × ℝ → ℝ :=
    { toFun v p := y v.1 p.1 + v.2 * p.2
      map_add' v w := by
        ext p
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
        ring
      map_smul' r v := by
        ext p
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  let W' : V × ℝ →ₗ[ℝ] ℝ × ℝ → ℝ :=
    { toFun v p := W v.1 p.1
      map_add' v w := by
        ext p
        simp
      map_smul' r v := by
        ext p
        simp }
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-π) π)) := inferInstance
  have hi {f : ℝ → ℝ} (hf : Integrable f) :
      IntegrableOn (fun p : ℝ × ℝ => f p.1) (univ ×ˢ Icc (-π) π) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hf.comp_fst _
  have hd (v : V × ℝ) (p : ℝ × ℝ) :
      fderiv ℝ (y' v) (t₀, 0) p = p.1 * deriv (y v.1) t₀ + v.2 * p.2 := by
    have h1 : HasFDerivAt (y' v) _ (t₀, 0) :=
      (((hy v.1).differentiable (by simp) t₀).hasDerivAt.hasFDerivAt.comp (t₀, (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (t₀, (0 : ℝ))))).add
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := (t₀, (0 : ℝ)))).const_mul v.2)
    rw [h1.fderiv]
    simp
  have key := exists_forall_eq_fderiv (y := y') (W := W') (m := fun p => m p.1) (t₀ := t₀)
    (fun v => ((hy v.1).comp contDiff_fst).add (contDiff_const.mul contDiff_snd))
    (fun v => (hW v.1).comp continuous_fst) (hm.comp continuous_fst) (fun v => hi (hWi v.1))
    (hi hmi) (fun v r => ?_) (fun p hp hv => ?_) (fun l hl => ?_) (fun p hp => ?_)
  · obtain ⟨p, hp⟩ := key
    exact ⟨p.1, fun v => by simpa [hd, W'] using hp (v, 0)⟩
  · have h1 : IntegrableOn (fun p : ℝ × ℝ => m p.1 * cos (y' v p + r) - W' v p * sin (y' v p + r))
        (univ ×ˢ Icc (-π) π) := by
      have h2 : Continuous (y' v) := ((hy v.1).continuous.comp continuous_fst).add (by fun_prop)
      exact ((hi hmi).mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun p => abs_cos_le_one _)).sub
        ((hi (hWi v.1)).mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun p => abs_sin_le_one _))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ h1]
    refine integral_eq_zero_of_ae (ae_of_all _ fun α => ?_)
    simpa [y', W', add_assoc] using h v.1 (v.2 * α + r)
  · have h1 := hinj p.1 fun v => by simpa [y'] using hv (v, 0)
    exact Prod.ext h1 (by simpa [y'] using hv (0, 1))
  · obtain ⟨z, hz, v, hv⟩ := hends l hl
    refine ⟨fun v α => z v.1 + v.2 * α, fun v => ?_, fun α _ => ⟨(v, 0), by simpa [y'] using hv⟩⟩
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 (hz v.1) ε hε] with t ht α _
    simpa [y', dist_comm] using ht
  · obtain ⟨v, hv⟩ := himm
    refine Prod.ext ?_ (by simpa [hd] using hp (0, 1))
    simpa [hd, hv] using hp (v, 0)

/-- **A function along a curve** in the dual of a vector space is zero at a point if its integrals
against the functions `cos (v + r)` vanish. -/
theorem eq_zero_of_integral_mul_cos {y : V →ₗ[ℝ] ℝ → ℝ} {m : ℝ → ℝ} {t₀ : ℝ}
    (hy : ∀ v, ContDiff ℝ ∞ (y v)) (hm : Continuous m) (hmi : Integrable m)
    (h : ∀ v r, ∫ t, m t * cos (y v t + r) = 0) (hinj : ∀ t, (∀ v, y v t = y v t₀) → t = t₀)
    (hends : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → ∃ z : V → ℝ,
      (∀ v, Tendsto (y v) l (𝓝 (z v))) ∧ ∃ v, z v ≠ y v t₀)
    (himm : ∃ v, deriv (y v) t₀ ≠ 0) : m t₀ = 0 := by
  let W : V × ℝ →ₗ[ℝ] ℝ → ℝ := (LinearMap.toSpanSingleton ℝ (ℝ → ℝ) m).comp (LinearMap.snd ℝ V ℝ)
  have key := exists_forall_eq_deriv (y := y.comp (LinearMap.fst ℝ V ℝ)) (W := W) (m := 0)
    (t₀ := t₀) (fun v => hy v.1) (fun v => hm.const_smul v.2) continuous_const
    (fun v => hmi.smul v.2) (integrable_zero _ _ _) (fun v r => ?_)
    (fun t ht => hinj t fun v => ht (v, 0)) (fun l hl => ?_)
    (himm.imp' (fun v => (v, 0)) fun v hv => hv)
  · obtain ⟨c, hc⟩ := key
    simpa [W] using hc (0, 1)
  · have h1 := h v.1 (r + π / 2)
    simp only [← add_assoc, cos_add_pi_div_two] at h1
    calc ∫ t, (0 : ℝ → ℝ) t * cos (y v.1 t + r) - W v t * sin (y v.1 t + r)
        = ∫ t, v.2 * (m t * -sin (y v.1 t + r)) := integral_congr_ae (ae_of_all _ fun t => by
          simp [W, mul_assoc])
      _ = 0 := by rw [integral_const_mul, h1, mul_zero]
  · obtain ⟨z, hz, v, hv⟩ := hends l hl
    exact ⟨fun v => z v.1, fun v => hz v.1, (v, 0), hv⟩

end FurtherProofs.MonopoleKnot
