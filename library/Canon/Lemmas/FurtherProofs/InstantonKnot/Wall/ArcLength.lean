/-
Arc length on the second circle of the flat torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Periods
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TorusArea

/-!
# Arc length on a circle of the torus

The second circle of the flat torus gets any line element.  Arc length is a new coordinate on this
circle, in which the line element is constant.  So the unit square covers the torus with the new
metric as it covers a flat one.

## Main results

* `FurtherProofs.InstantonKnot.exists_arcLength`: the coordinate.
* `FurtherProofs.InstantonKnot.volume_stretch_squareTorus`: the volume.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Real
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Arc length on a circle**: a coordinate in which the line element `v` is constant. -/
theorem exists_arcLength {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hv0 : ∀ t, 0 < v t)
    (hv1 : Function.Periodic v 1) : ∃ e : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ e ∧ StrictMono e ∧ e 0 = 0 ∧
      (∀ t, e (t + 1) = e t + 1) ∧
        (∀ t, HasDerivAt e.symm ((∫ s in (0 : ℝ)..1, v s)⁻¹ * v t) t) ∧
          ∀ t, HasDerivAt e ((∫ s in (0 : ℝ)..1, v s) * (v (e t))⁻¹) t := by
  set L := ∫ s in (0 : ℝ)..1, v s
  have hi (a b : ℝ) : IntervalIntegrable v volume a b := hv.continuous.intervalIntegrable a b
  have hL : 0 < L := intervalIntegral.intervalIntegral_pos_of_pos (hi 0 1) hv0 one_pos
  let V (t : ℝ) : ℝ := L⁻¹ * ∫ s in (0 : ℝ)..t, v s
  have hV (t : ℝ) : HasDerivAt V (L⁻¹ * v t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hi 0 t)
      (hv.continuous.stronglyMeasurableAtFilter _ _) hv.continuous.continuousAt).const_mul _
  have hVc : ContDiff ℝ ∞ V := contDiff_infty_iff_deriv.2
    ⟨fun t => (hV t).differentiableAt, by
      rw [funext fun t => (hV t).deriv]
      exact contDiff_const.mul hv⟩
  have hV0 : V 0 = 0 := by simp [V]
  have hV1 (t : ℝ) : V (t + 1) = V t + 1 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t + 1))
    rw [hv1.intervalIntegral_add_eq t 0, zero_add] at h1
    simp only [V]
    rw [← h1, mul_add, inv_mul_cancel₀ hL.ne']
  have hVm : StrictMono V := strictMono_of_hasDerivAt_pos hV fun t => mul_pos (inv_pos.2 hL) (hv0 t)
  have hVn (n : ℤ) : V n = n := by
    induction n using Int.induction_on with
    | zero => simpa using hV0
    | succ n ih =>
      have h2 : V n = n := by simpa using ih
      simpa [h2] using hV1 n
    | pred n ih =>
      have h1 := hV1 (-n - 1)
      rw [sub_add_cancel] at h1
      have h2 : V (-n) = -n := by simpa using ih
      push_cast
      linarith
  have hVs : Function.Surjective V := fun y => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := (⌊y⌋ : ℝ)) (b := ((⌊y⌋ + 1 : ℤ) : ℝ))
      (by simp) hVc.continuous.continuousOn (show y ∈ Icc _ _ by
        rw [hVn, hVn]
        exact ⟨Int.floor_le y, by simpa using (Int.lt_floor_add_one y).le⟩)
    exact ⟨t, ht⟩
  let e := (hVm.orderIsoOfSurjective V hVs).toHomeomorph
  have he (t : ℝ) : V (e.symm t) = t := e.apply_symm_apply t
  have hne (t : ℝ) : L⁻¹ * v t ≠ 0 := (mul_pos (inv_pos.2 hL) (hv0 t)).ne'
  refine ⟨e.symm, e.contDiff_symm_deriv hne hV hVc,
    (hVm.orderIsoOfSurjective V hVs).symm.strictMono, hVm.injective ((he 0).trans hV0.symm),
    fun t => hVm.injective ?_, hV, fun t => ?_⟩
  · rw [he, hV1, he]
  · have h1 := (hV (e.symm t)).of_local_left_inverse e.symm.continuous.continuousAt (hne _)
      (.of_forall he)
    rwa [mul_inv, inv_inv] at h1

/-- The image of a measure with a density. -/
private theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {Φ : X → Y} (hΦ : Measurable Φ) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity fun x => f (Φ x)).map Φ = (μ.map Φ).withDensity f := by
  ext s hs
  rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hΦ]

section Measure

variable {v : ℝ → ℝ} {e : ℝ ≃ₜ ℝ} {L : ℝ} (he0 : e 0 = 0) (he1 : ∀ t, e (t + 1) = e t + 1)
  (he : StrictMono e) (hL : 0 < L) (hv0 : ∀ t, 0 < v t)
  (hd : ∀ t, HasDerivAt e.symm (L⁻¹ * v t) t)
include he0 he1 he hL hv0 hd

private theorem map_restrict_Icc : (volume.restrict (Icc (0 : ℝ) 1)).map e =
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun t => ENNReal.ofReal (L⁻¹ * v t) := by
  have h1 := map_withDensity_abs_det_fderiv_eq_addHaar volume measurableSet_Icc.nullMeasurableSet
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => (hd t).hasFDerivAt.hasFDerivWithinAt)
    e.symm.injective.injOn
  have h2 : e.symm '' Icc 0 1 = Icc 0 1 := by
    have h3 : e 1 = 1 := by simpa [he0] using he1 0
    rw [e.symm.image_eq_preimage_symm]
    ext t
    show e t ∈ Icc (0 : ℝ) 1 ↔ _
    constructor
    · exact fun h => ⟨he.le_iff_le.1 (he0.le.trans h.1), he.le_iff_le.1 (h.2.trans h3.ge)⟩
    · exact fun h => ⟨he0.ge.trans (he.monotone h.1), (he.monotone h.2).trans h3.le⟩
  simp only [ContinuousLinearMap.det_toSpanSingleton] at h1
  have h3 (t : ℝ) : |L⁻¹ * v t| = L⁻¹ * v t := abs_of_pos (mul_pos (inv_pos.2 hL) (hv0 t))
  simp only [h2, h3] at h1
  conv_lhs => rw [← h1]
  rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

/-- **Volumes by arc length**: the unit square covers the torus once. -/
theorem volume_stretch_squareTorus (hv : Continuous v) {g : squareTorus.Stretch}
    (hg : ∀ y, g.toFun (FlatTorus.proj y) = Matrix.diagonal ![1, (v (y 1))⁻¹]) :
    (squareTorus.stretch g).volume = ENNReal.ofReal (π * L) •
      (volume.restrict (Icc (0 : ℝ × ℝ) 1)).map fun z => FlatTorus.proj !₂[z.1, e z.2] := by
  have hp : Measurable fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2] :=
    (FlatTorus.continuous_proj.comp (by fun_prop)).measurable
  have hm : Measurable fun x => ENNReal.ofReal (g.toFun x).det⁻¹ :=
    (g.continuous_det.measurable.inv).ennreal_ofReal
  have h1 : (volume.restrict (Icc (0 : ℝ × ℝ) 1)).map (Prod.map id e) =
      (volume.restrict (Icc (0 : ℝ × ℝ) 1)).withDensity fun z => ENNReal.ofReal (L⁻¹ * v z.2) := by
    have h3 : volume.restrict (Icc (0 : ℝ × ℝ) 1) =
        (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
      rw [Icc_prod_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
      rfl
    rw [h3, ← Measure.map_prod_map _ _ measurable_id e.measurable, Measure.map_id,
      map_restrict_Icc he0 he1 he hL hv0 hd, prod_withDensity_right (by fun_prop)]
  have h2 : (fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, e z.2]) =
      (fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2]) ∘ Prod.map id e := rfl
  have h3 (z : ℝ × ℝ) : ENNReal.ofReal (π * L) * ENNReal.ofReal (L⁻¹ * v z.2) =
      ENNReal.ofReal π * ENNReal.ofReal (g.toFun (FlatTorus.proj !₂[z.1, z.2])).det⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hg]
    congr 1
    simp
    field_simp
  rw [g.volume_stretch, volume_squareTorus_eq_smul, h2, ← Measure.map_map hp (by fun_prop), h1,
    withDensity_smul_measure, ← map_proj_restrict_unitSquare, ← map_withDensity_comp _ hp hm,
    ← Measure.map_smul, ← Measure.map_smul, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg _ (withDensity_congr_ae (.of_forall fun z => (h3 z).symm))

end Measure

end FurtherProofs.InstantonKnot
