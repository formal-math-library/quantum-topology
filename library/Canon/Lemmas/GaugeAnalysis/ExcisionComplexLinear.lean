/-
The deformed operator with parameter one is complex linear; the linearised one need not be.
-/
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.Cobordism
import Canon.Lemmas.GaugeAnalysis.ExcisionTurningField

/-!
# Complex linearity at the end of the sign homotopy

The linearised operator of a cobordism is odd in the smooth 1-form, with no condition on the
perturbation.  So, where the perturbation term is differentiable along it, the deformed operator
with parameter one takes the complex structure on 1-forms to the one on values.  On the four-torus
with a turning almost complex structure the linearised operator with its 2-form doubled does not.

## Main results

* `GaugeAnalysis.Excision.linearised_neg`: the linearised operator is odd.
* `GaugeAnalysis.Excision.deformed_one_oneFormI`: the complex linearity at parameter one.
* `GaugeAnalysis.Excision.linearised_turning_not_complexLinear`: the linearised operator fails it.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.EmptyModel
open FarTopology.Excision FarTopology.Excision.FourTorus FarTopology.Excision.FlatChart
open GaugeAnalysis.ComplexField GaugeAnalysis.ComplexCobordism

section General

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
  (c : MarkedConnection X.atlas univ w₄)

/-- The linearised operator takes the negative of a smooth 1-form to the negative of its value. -/
theorem linearised_neg {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u) :
    X.linearised α β c (-u) = -X.linearised α β c u := by
  have hu' : c.bundle.IsOneForm (-u) := by
    rw [show -u = (-1 : ℝ) • u by module]
    exact GaugeAnalysis.isOneForm_smul (-1) hu
  rw [show X.linearised α β c u = _ from extendForms_of_isOneForm hu,
    show X.linearised α β c (-u) = _ from extendForms_of_isOneForm hu']
  have hp : ∀ (μ : Fin 4) (f : Coord 4 → End3) (z : Coord 4),
      pderiv μ (fun y => -f y) z = -pderiv μ f z := fun μ f z => by
    simp [pderiv, fderiv_fun_neg]
  have hm : ∀ p q : End3, p * -q = -(p * q) := fun p q => by simp [ContinuousLinearMap.ext_iff]
  have hn : ∀ p q : End3, -p * q = -(p * q) := fun p q => by simp [ContinuousLinearMap.ext_iff]
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  · by_cases hz : z ∈ X.atlas.domain i
    · have hr : ∀ κ, raised X.metric (-u) i κ = fun y => -raised X.metric u i κ y := fun κ =>
        funext fun y => by simp [raised]
      simp only [CobordismData.linearised.operator, Prod.fst_neg,
        Pi.neg_apply, if_pos hz, covAdjoint, hr, hp, Fin.sum_univ_four]
      refine end3_ext fun l => ?_
      simp only [map_neg, map_add, map_sub, map_smul, hm, hn, smul_eq_mul]
      ring
    · simp [CobordismData.linearised.operator, hz]
  · by_cases hz : z ∈ X.atlas.domain i
    · have hc : ∀ κ l, covCurl c.form (-u) i z κ l = -covCurl c.form u i z κ l := fun κ l => by
        simp only [covCurl, Pi.neg_apply, hp, hm, hn]
        abel
      have hd : deriv (fun s : ℝ => X.perturb α β c (c.form + s • -u) i z μ ν) 0 =
          -deriv (fun s : ℝ => X.perturb α β c (c.form + s • u) i z μ ν) 0 := by
        have e := deriv_comp_neg (x := 0)
          (f := fun s : ℝ => X.perturb α β c (c.form + s • u) i z μ ν)
        have hs : ∀ s : ℝ, s • -u = (-s) • u := fun s => by module
        simpa only [hs, neg_zero] using e
      have hs : selfDual X.metric (covCurl c.form (-u)) i z μ ν =
          -selfDual X.metric (covCurl c.form u) i z μ ν := by
        simp only [selfDual, hc, smul_neg, Finset.sum_neg_distrib, ← neg_add]
      simp only [CobordismData.linearised.operator, Prod.snd_neg,
        Pi.neg_apply, if_pos hz, hs, hd]
      module
    · simp [CobordismData.linearised.operator, hz]

open CobordismData.deformed (doubled)

/-- **At parameter one the deformed operator is complex linear** on the smooth 1-forms along which
the perturbation term is differentiable. -/
theorem deformed_one_oneFormI {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u)
    (hdiff : ∀ i, ∀ z ∈ X.atlas.domain i, ∀ μ ν, DifferentiableAt ℝ
      (fun s : ℝ => X.perturb α β c (c.form + s • X.complexField.oneFormI u) i z μ ν) 0) :
    X.deformed α β c (fun _ => 1) (X.complexField.oneFormI u) =
      X.complexField.valueI (X.deformed α β c (fun _ => 1) u) := by
  have hII : X.complexField.oneFormI (X.complexField.oneFormI u) = -u := by
    funext i z μ
    by_cases hz : z ∈ X.atlas.domain i
    · exact oneFormI_oneFormI X.complexField hz u μ
    · have h0 := hu.2.1 i z hz
      exact end3_ext fun l => by simp [FarTopology.Excision.ComplexField.oneFormI, h0]
  have hJJ := valueI_valueI_linearised X α β c (isOneForm_oneFormI X.complexField hu) hdiff
  have hneg : ∀ v, X.complexField.valueI (-v) = -X.complexField.valueI v := fun v => by
    rw [show -v = (-1 : ℝ) • v from (neg_one_smul ℝ v).symm, valueI_smul]
    module
  have hdn : doubled (-X.linearised α β c u) = -doubled (X.linearised α β c u) :=
    isLinearMap_doubled.map_neg _
  rw [GaugeAnalysis.ComplexCobordism.deformed_one, GaugeAnalysis.ComplexCobordism.deformed_one, hII,
    linearised_neg X α β c hu, hdn, hneg,
    sub_eq_add_neg ((2 : ℝ)⁻¹ • doubled (X.linearised α β c u)), valueI_add, hneg, valueI_smul,
    valueI_smul, hJJ]
  module

end General

attribute [local instance] isEmpty_emptyLink

/-- On the turning structure the linearised operator is not complex linear, also with its 2-form
doubled: applied to `J dx₁`, the two orders give different values. -/
theorem linearised_turning_not_complexLinear
    (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    CobordismData.deformed.doubled (turningCobordism.linearised α β (waveConnection 1 0)
        (turningCobordism.complexField.oneFormI constantForm)) ≠
      turningCobordism.complexField.valueI (CobordismData.deformed.doubled
        (turningCobordism.linearised α β (waveConnection 1 0) constantForm)) := fun e => by
  have hz : quarterPoint ∈ torusAtlas.domain quarterIndex :=
    Metric.mem_ball_self (by norm_num)
  have hc : (waveConnection 1 0).form quarterIndex quarterPoint = 0 := by
    show waveForm 1 0 quarterIndex quarterPoint = 0
    rw [waveForm_zero]
    rfl
  have hu : ∀ μ ν, pderiv μ (fun y => constantForm quarterIndex y ν) quarterPoint = 0 :=
    fun μ ν => by
      have e : (fun y => constantForm quarterIndex y ν) =ᶠ[𝓝 quarterPoint]
          fun _ => if ν = 1 then generator else 0 := by
        filter_upwards [(torusAtlas.isOpen_domain quarterIndex).mem_nhds hz] with y hy
        simp [constantForm, hy]
      simp [pderiv, e.fderiv_eq]
  have h0 : ∀ μ ν, (CobordismData.deformed.doubled
      (turningCobordism.linearised α β (waveConnection 1 0) constantForm)).2
        quarterIndex quarterPoint μ ν = 0 := fun μ ν => by
    have h0 : ∀ a b, covCurl (waveConnection 1 0).form constantForm quarterIndex quarterPoint a b =
        0 := fun a b => by rw [covCurl_flat hc, hu, hu, sub_self]
    rw [ClosedCobordism.linearised_eq turningCobordism α β (waveConnection 1 0)
      (.of_isOneForm isOneForm_constantForm)]
    simp [CobordismData.deformed.doubled, CobordismData.linearised.operator, hz, selfDual, h0,
      smul_zero_end]
  have hII := (GaugeAnalysis.ComplexField.valueI_valueI turningCobordism.complexField hz
    (v := CobordismData.deformed.doubled
      (turningCobordism.linearised α β (waveConnection 1 0) constantForm))
    (fun μ ν => by rw [h0, h0, neg_zero])
    (fun μ ν => by simp [selfDual, h0, smul_zero_end])).2 0 2
  rw [h0, neg_zero] at hII
  obtain ⟨-, h'⟩ := deformed_turning α β
  rw [GaugeAnalysis.ComplexCobordism.deformed_one, e] at h'
  simp only [Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, h0, hII,
    smul_zero_end, sub_zero] at h'
  exact generator_ne_zero ((smul_eq_zero_iff_right (R := ℝ) Real.pi_ne_zero).1
    (neg_eq_zero.1 h'.symm))

end GaugeAnalysis.Excision

end
