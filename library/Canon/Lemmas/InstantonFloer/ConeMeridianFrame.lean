/-
A slit tubular neighbourhood of a singular circle with its frame of cone angle `π`.
-/
import Canon.Lemmas.Manifold.ExpCubeFrame
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A neighbourhood of a component of the singular set

In the coordinates `ρ = π / 2 + arctan (x 0)`, `θ = 2 arctan (x 1)` and `z = arctan (x 2)` on
`Fin 3 → ℝ` the frame `InstantonFloer.meridianFrame` is orthonormal for the metric
`dρ² + (ρ / 2)² dθ² + dz²`, of cone angle `π` along `ρ = 0`: the coordinates cover a tubular
neighbourhood of a piece of a link component, minus the link and a half-plane.

## Main results

* `InstantonFloer.structureFunction_meridianFrame`: its only bracket is `[e 0, e 1] = -e 1 / ρ`.
* `InstantonFloer.frameVolume_meridianFrame`, `InstantonFloer.integral_inv_radius`: the volume,
  and the value `π ^ 3` of the integral of `1 / ρ`.
* `InstantonFloer.eq_zero_of_memLp_meridian`: the components of the form `c dθ` are square
  integrable only for `c = 0`.
-/

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace InstantonFloer

/-- The distance `π / 2 + arctan (x 0)` from the singular circle. -/
def radius (x : Fin 3 → ℝ) : ℝ := Real.pi / 2 + Real.arctan (x 0)

theorem radius_pos (x : Fin 3 → ℝ) : 0 < radius x := by
  have := Real.neg_pi_div_two_lt_arctan (x 0)
  unfold radius
  linarith

theorem contDiff_radius : ContDiff ℝ ∞ radius :=
  contDiff_const.add (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0))

/-- The coefficients of the frame in the coordinate fields. -/
def meridianCoeff (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if i = 1 then (radius x)⁻¹ * (1 + x 1 ^ 2) else 1 + x i ^ 2

theorem meridianCoeff_pos (i : Fin 3) (x : Fin 3 → ℝ) : 0 < meridianCoeff i x := by
  unfold meridianCoeff
  have := radius_pos x
  split_ifs <;> positivity

theorem contDiff_meridianCoeff (i : Fin 3) : ContDiff ℝ ∞ (meridianCoeff i) := by
  unfold meridianCoeff
  split_ifs
  · exact (contDiff_radius.inv fun x => (radius_pos x).ne').mul
      (contDiff_const.add ((contDiff_apply ℝ ℝ 1).pow 2))
  · exact contDiff_const.add ((contDiff_apply ℝ ℝ i).pow 2)

/-- The orthonormal frame of `dρ² + (ρ / 2)² dθ² + dz²`. -/
def meridianFrame : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  diagFrame meridianCoeff

theorem isLocalFrameOn_meridianFrame :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ meridianFrame univ :=
  isLocalFrameOn_diagFrame _ (fun i x => (meridianCoeff_pos i x).ne') contDiff_meridianCoeff

theorem hasFDerivAt_radius (x : Fin 3 → ℝ) :
    HasFDerivAt radius ((1 + x 0 ^ 2)⁻¹ • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ))
      x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have h := ((Real.hasDerivAt_arctan (x 0)).comp_hasFDerivAt x h0).const_add (Real.pi / 2)
  change HasFDerivAt (fun y : Fin 3 → ℝ => Real.pi / 2 + Real.arctan (y 0)) _ x
  rw [← one_div]
  exact h

theorem fderiv_meridianCoeff_one (x v : Fin 3 → ℝ) :
    fderiv ℝ (fun y : Fin 3 → ℝ => (radius y)⁻¹ * (1 + y 1 ^ 2)) x v =
      -((radius x) ^ 2)⁻¹ * (1 + x 0 ^ 2)⁻¹ * v 0 * (1 + x 1 ^ 2) +
        (radius x)⁻¹ * (2 * x 1 * v 1) := by
  have hE := (hasDerivAt_inv (radius_pos x).ne').comp_hasFDerivAt x (hasFDerivAt_radius x)
  have hq : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => 1 + y 1 ^ 2) x := by fun_prop
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => (radius y)⁻¹ * (1 + y 1 ^ 2)) _ x :=
    hE.mul hq.hasFDerivAt
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    fderiv_one_add_sq, Function.comp_apply]
  ring

theorem mlieBracket_meridianFrame (i j : Fin 3) (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (meridianFrame i) (meridianFrame j) x =
      (if i = 0 ∧ j = 1 then -(radius x)⁻¹ else if i = 1 ∧ j = 0 then (radius x)⁻¹ else 0) •
        meridianFrame 1 x := by
  have h2 : ((2 : Fin 3) = 1) = False := by decide
  have hr := (radius_pos x).ne'
  rw [meridianFrame, mlieBracket_diagFrame _ contDiff_meridianCoeff]
  change _ = ((if i = 0 ∧ j = 1 then -(radius x)⁻¹ else if i = 1 ∧ j = 0 then (radius x)⁻¹
    else 0) • (meridianCoeff 1 x • Pi.single 1 1 : Fin 3 → ℝ) : Fin 3 → ℝ)
  refine funext fun k => ?_
  unfold meridianCoeff
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_ne_one, if_false,
      if_true, h2, fderiv_meridianCoeff_one, fderiv_one_add_sq] <;>
    simp <;> field_simp

theorem structureFunction_meridianFrame (i j k : Fin 3) (x : Fin 3 → ℝ) :
    structureFunction isLocalFrameOn_meridianFrame i j k x =
      if k = 1 then
        (if i = 0 ∧ j = 1 then -(radius x)⁻¹ else if i = 1 ∧ j = 0 then (radius x)⁻¹ else 0)
      else 0 := by
  rw [structureFunction, mlieBracket_meridianFrame, map_smul]
  fin_cases k <;> simp [IsLocalFrameOn.coeff_self isLocalFrameOn_meridianFrame (mem_univ x)]

theorem frameVolume_meridianFrame :
    frameVolume meridianFrame =
      volume.withDensity fun x => ENNReal.ofReal (radius x * cubeDensity x) := by
  unfold meridianFrame
  rw [frameVolume_diagFrame]
  congr 1
  funext x
  have hr := radius_pos x
  rw [abs_of_pos (by positivity [meridianCoeff_pos 0 x, meridianCoeff_pos 1 x,
    meridianCoeff_pos 2 x]), ← ENNReal.ofReal_inv_of_pos (by
    positivity [meridianCoeff_pos 0 x, meridianCoeff_pos 1 x, meridianCoeff_pos 2 x])]
  congr 1
  have h2 : ((2 : Fin 3) = 1) = False := by decide
  simp only [meridianCoeff, Fin.isValue, zero_ne_one, if_false, if_true, h2, cubeDensity,
    Fin.prod_univ_three]
  field_simp

theorem continuous_meridianDensity : Continuous fun x => radius x * cubeDensity x :=
  contDiff_radius.continuous.mul continuous_cubeDensity

theorem integrable_meridian_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : (Fin 3 → ℝ) → V} :
    Integrable g (frameVolume meridianFrame) ↔
      Integrable fun x => (radius x * cubeDensity x) • g x := by
  rw [frameVolume_meridianFrame, integrable_withDensity_iff_integrable_smul'
    continuous_meridianDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_pos (radius_pos _) (cubeDensity_pos _)).le]

theorem integral_meridian (g : (Fin 3 → ℝ) → ℝ) :
    ∫ x, g x ∂frameVolume meridianFrame = ∫ x, radius x * cubeDensity x * g x := by
  rw [frameVolume_meridianFrame, integral_withDensity_eq_integral_toReal_smul
    continuous_meridianDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_pos (radius_pos _) (cubeDensity_pos _)).le, smul_eq_mul]

/-- The neighbourhood has finite volume. -/
instance isFiniteMeasure_meridianFrame : IsFiniteMeasure (frameVolume meridianFrame) := by
  rw [frameVolume_meridianFrame]
  refine isFiniteMeasure_withDensity_ofReal ?_
  refine ((integrable_cubeDensity.const_mul Real.pi).mono'
    continuous_meridianDensity.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)).2
  rw [Real.norm_of_nonneg (mul_pos (radius_pos x) (cubeDensity_pos x)).le]
  refine mul_le_mul_of_nonneg_right ?_ (cubeDensity_pos x).le
  have := Real.arctan_lt_pi_div_two (x 0)
  unfold radius
  linarith

theorem integral_inv_radius :
    ∫ x, (radius x)⁻¹ ∂frameVolume meridianFrame = Real.pi ^ 3 := by
  rw [integral_meridian]
  have : ∀ x, radius x * cubeDensity x * (radius x)⁻¹ = cubeDensity x := fun x => by
    field_simp [(radius_pos x).ne']
  simp only [this]
  unfold cubeDensity
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => (1 + t ^ 2)⁻¹),
    integral_univ_inv_one_add_sq]
  simp

theorem not_integrable_radial :
    ¬ Integrable fun t : ℝ => (1 + t ^ 2)⁻¹ * (Real.pi / 2 + Real.arctan t)⁻¹ := fun h => by
  have hpos : ∀ t, 0 < Real.pi / 2 + Real.arctan t := fun t => by
    linarith [Real.neg_pi_div_two_lt_arctan t]
  set f := fun t : ℝ => (1 + t ^ 2)⁻¹ * (Real.pi / 2 + Real.arctan t)⁻¹
  set F := fun t : ℝ => Real.log (Real.pi / 2 + Real.arctan t)
  have hF : ∀ t, HasDerivAt F (f t) t := fun t => by
    have := ((Real.hasDerivAt_arctan t).const_add (Real.pi / 2)).log (hpos t).ne'
    convert this using 1
    simp [f, div_eq_mul_inv]
  have hf0 : ∀ t, 0 ≤ f t := fun t => by have := hpos t; positivity
  have hlow : ∀ t ≤ (0 : ℝ), F 0 - ∫ s, f s ≤ F t := fun t ht => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) h.intervalIntegrable
      (a := t) (b := 0)
    have hle := setIntegral_le_integral (s := Ioc t 0) h (ae_of_all _ hf0)
    rw [← intervalIntegral.integral_of_le ht, this] at hle
    linarith
  have hlim : Tendsto F atBot atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hpos⟩)
    have := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_add (Real.pi / 2)
    simpa using this
  obtain ⟨t, ht, ht'⟩ :=
    ((hlim.eventually (eventually_le_atBot (F 0 - (∫ s, f s) - 1))).and
      (eventually_le_atBot (0 : ℝ))).exists
  linarith [hlow t ht']

/-- The components along the frame of `c dθ` are square integrable only for `c = 0`: the
holonomy round the singular circle is fixed in a space of square integrable forms. -/
theorem eq_zero_of_memLp_meridian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q : V)
    (h : MemLp (fun x => (radius x)⁻¹ • q) 2 (frameVolume meridianFrame)) : q = 0 := by
  by_contra hq
  have hi := integrable_meridian_iff.1 ((memLp_two_iff_integrable_sq_norm h.1).1 h)
  have hmeas : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
  have hp := (hmeas.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  obtain ⟨y, hy⟩ := hp.prod_left_ae.exists
  refine not_integrable_radial ((hy.const_mul
    (((1 + y 0 ^ 2)⁻¹ * (1 + y 1 ^ 2)⁻¹ * ‖q‖ ^ 2)⁻¹)).congr (ae_of_all _ fun t => ?_))
  have hr : 0 < Real.pi / 2 + Real.arctan t := by linarith [Real.neg_pi_div_two_lt_arctan t]
  have hq' := norm_pos_iff.2 hq
  simp [radius, cubeDensity, Fin.prod_univ_three, norm_smul, abs_of_pos hr,
    MeasurableEquiv.piFinSuccAbove_symm_apply]
  field_simp
  rfl

end InstantonFloer
