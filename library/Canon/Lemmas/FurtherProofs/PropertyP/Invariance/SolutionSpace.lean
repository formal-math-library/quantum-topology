/-
The space of solutions of a path of equations on a twisted framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The space of solutions of a path of equations

Let `P t` be perturbations of the equation of anti-self-duality, for the times `t` of a normed
space.  The solutions near a connection `A₀`, for all times, form a space with the distance of `L²`
and `L⁴`.  The gauge transformations which carry `A₀` to a connection near `A₀` act on it by
isometries.

## Main definitions

* `FurtherProofs.PropertyP.SolutionSpace he P A₀`: the solutions.
* `FurtherProofs.PropertyP.nearGauge e q A₀`: the gauge transformations.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.exists_smul_eq_iff`: the orbits are the classes of gauge
  equivalence.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The values of the inverse of an invertible function. -/
theorem coe_inv_apply {M : Type*} (u : (M → ℍ[ℝ])ˣ) (x : M) :
    ((u⁻¹ : (M → ℍ[ℝ])ˣ) : M → ℍ[ℝ]) x = ((u : M → ℍ[ℝ]) x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (congrFun u.inv_mul x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

variable (e q) in
/-- The gauge transformations which carry the form `A₀` to a form near it. -/
def nearGauge (A₀ : Fin 4 → M → ℍ[ℝ]) : Subgroup (M → ℍ[ℝ])ˣ where
  carrier := {u | (u : M → ℍ[ℝ]) ∈ gaugeGroup I q ∧ IsNear e (gaugeTransform e u A₀) A₀}
  one_mem' := ⟨(gaugeGroup I q).one_mem, by
    rw [Units.val_one, gaugeTransform_one]
    exact .refl A₀⟩
  mul_mem' {u v} hu hv := ⟨(gaugeGroup I q).mul_mem hu.1 hv.1, by
    rw [Units.val_mul, gaugeTransform_mul (hu.1.1.mdifferentiable (by simp))
      (hv.1.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup hu.1)]
    exact (hu.2.gaugeTransform hv.1).trans hv.2⟩
  inv_mem' {u} hu := by
    have h : ((u⁻¹ : (M → ℍ[ℝ])ˣ) : M → ℍ[ℝ]) ∈ gaugeGroup I q := by
      have h1 := inv_mem_gaugeGroup hu.1
      rwa [← funext (coe_inv_apply u)] at h1
    refine ⟨h, ?_⟩
    have h1 := (hu.2.gaugeTransform h).symm
    rwa [← gaugeTransform_mul (hu.1.1.mdifferentiable (by simp)) (h.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hu.1), ← Units.val_mul, mul_inv_cancel, Units.val_one,
      gaugeTransform_one] at h1

variable {Λ : Type*}

/-- The solutions near `A₀` of the equations with the perturbations `P t`, for all times `t`. -/
@[ext]
structure SolutionSpace (he : IsLocalFrameOn I E ∞ e univ) (P : Λ → Perturbation (I := I) e q)
    (A₀ : Fin 4 → M → ℍ[ℝ]) where
  /-- The time. -/
  time : Λ
  /-- The solution. -/
  form : Fin 4 → M → ℍ[ℝ]
  isSolution : IsSolution he (P time) form
  isNear : IsNear e form A₀

namespace SolutionSpace

variable [NormedAddCommGroup Λ] {he : IsLocalFrameOn I E ∞ e univ}
  {P : Λ → Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]}

instance : PseudoEMetricSpace (SolutionSpace he P A₀) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  .induced (fun z => (z.time, z.isNear.memLp_two.toLp, z.isNear.memLp_four.toLp)) inferInstance

/-- The distance. -/
theorem edist_def (z w : SolutionSpace he P A₀) : edist z w = max (edist z.time w.time)
    (max (eLpNorm (toForm (z.form - w.form)) 2 (frameVolume e))
      (eLpNorm (toForm (z.form - w.form)) 4 (frameVolume e))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h : toForm (z.form - w.form) = toForm (z.form - A₀) - toForm (w.form - A₀) := by
    simp only [toForm_sub, sub_sub_sub_cancel_right]
  rw [h, ← Lp.edist_toLp_toLp _ _ z.isNear.memLp_two w.isNear.memLp_two,
    ← Lp.edist_toLp_toLp _ _ z.isNear.memLp_four w.isNear.memLp_four]
  rfl

variable [BoundarylessManifold I M] [ht : Fact (IsTwist e q)]

/-- Gauge transformations act on solutions. -/
instance : MulAction (nearGauge e q A₀) (SolutionSpace he P A₀) where
  smul g z :=
    { time := z.time
      form := gaugeTransform e (g⁻¹ : nearGauge e q A₀).1 z.form
      isSolution := z.isSolution.gaugeTransform (g⁻¹).2.1 ht.out
      isNear := (z.isNear.gaugeTransform (g⁻¹).2.1).trans (g⁻¹).2.2 }
  one_smul z := SolutionSpace.ext rfl (by
    show gaugeTransform e ((1 : nearGauge e q A₀)⁻¹).1 z.form = z.form
    rw [inv_one]
    exact gaugeTransform_one _)
  mul_smul g h z := SolutionSpace.ext rfl (by
    show gaugeTransform e ((g * h)⁻¹).1 z.form =
      gaugeTransform e (g⁻¹).1 (gaugeTransform e (h⁻¹).1 z.form)
    rw [mul_inv_rev, ← gaugeTransform_mul ((h⁻¹).2.1.1.mdifferentiable (by simp))
      ((g⁻¹).2.1.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup (h⁻¹).2.1)]
    rfl)

omit [NormedAddCommGroup Λ] in
@[simp]
theorem time_smul (g : nearGauge e q A₀) (z : SolutionSpace he P A₀) : (g • z).time = z.time := rfl

omit [NormedAddCommGroup Λ] in
theorem form_smul (g : nearGauge e q A₀) (z : SolutionSpace he P A₀) :
    (g • z).form = gaugeTransform e (g⁻¹).1 z.form := rfl

instance : IsIsometricSMul (nearGauge e q A₀) (SolutionSpace he P A₀) where
  isometry_smul g z w := by
    have h : ∀ p, eLpNorm (toForm ((g • z).form - (g • w).form)) p (frameVolume e) =
        eLpNorm (toForm (z.form - w.form)) p (frameVolume e) := fun p =>
      eLpNorm_congr_norm_ae (ae_of_all _ fun x =>
        norm_toForm_gaugeTransform_sub (g⁻¹).2.1.2.1 x)
    simp only [edist_def, h, time_smul]

omit [NormedAddCommGroup Λ] in
/-- **The orbits are the classes of gauge equivalence.** -/
theorem exists_smul_eq_iff {z w : SolutionSpace he P A₀} :
    (∃ g : nearGauge e q A₀, g • z = w) ↔
      z.time = w.time ∧ IsGaugeEquivalent e q z.form w.form := by
  refine ⟨fun ⟨g, hg⟩ => hg ▸ ⟨rfl, _, (g⁻¹).2.1, rfl⟩, fun ⟨ht', u, hu, h⟩ => ?_⟩
  have h0 := ne_zero_of_mem_gaugeGroup hu
  let v : (M → ℍ[ℝ])ˣ := ⟨u, fun x => (u x)⁻¹, funext fun x => mul_inv_cancel₀ (h0 x),
    funext fun x => inv_mul_cancel₀ (h0 x)⟩
  have hv : v ∈ nearGauge e q A₀ := ⟨hu, ((z.isNear.gaugeTransform hu).symm.trans
    (h ▸ .refl _)).trans w.isNear⟩
  refine ⟨(⟨v, hv⟩ : nearGauge e q A₀)⁻¹, SolutionSpace.ext ht' ?_⟩
  rw [form_smul, inv_inv]
  exact h

end SolutionSpace

end FurtherProofs.PropertyP
