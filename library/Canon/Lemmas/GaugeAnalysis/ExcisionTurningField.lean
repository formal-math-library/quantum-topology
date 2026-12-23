/-
A four-torus with an almost complex structure which turns along the first coordinate.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusCobordism
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum.FieldStructure

/-!
# An operator which is not complex linear

On the flat four-torus let the almost complex structure turn once with the first coordinate, in
place of being constant.  It is no longer Kähler, and the linearised operator at the product
connection does not commute with it: it kills the constant form `J dx₁` and not its image under
the structure.  So the complex linear operator at the end of the sign homotopy is another operator
than the linearised one.

## Main results

* `GaugeAnalysis.Excision.deformed_turning`: the two values at one point.
* `GaugeAnalysis.Excision.deformed_turning_ne`: the operators differ.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.EmptyModel
open FarTopology.Excision FarTopology.Excision.FourTorus FarTopology.Excision.FlatChart
open GaugeAnalysis.ExcisionCylinderDatum (standardStructure standardStructure_sq
  standardStructure_transpose standardStructure_positive)

attribute [local instance] isEmpty_emptyLink

/-- The unit vector `(cos 2π x₀, sin 2π x₀, 0)` of space. -/
def turningVector (y : Coord 4) : Fin 3 → ℝ :=
  ![Real.cos (2 * Real.pi * y 0), Real.sin (2 * Real.pi * y 0), 0]

/-- It has length one. -/
theorem turningVector_unit (y : Coord 4) : turningVector y ⬝ᵥ turningVector y = 1 := by
  simp [turningVector, dotProduct, Fin.sum_univ_three, ← sq]

/-- Its components are smooth. -/
theorem contDiff_turningVector (k : Fin 3) : ContDiff ℝ ∞ fun y => turningVector y k := by
  fin_cases k
  · exact Real.contDiff_cos.comp (by fun_prop)
  · exact Real.contDiff_sin.comp (by fun_prop)
  · exact contDiff_const

/-- The almost complex structure of the vector. -/
def turningField : ComplexField torusMetric where
  toFun _ y := standardStructure (turningVector y)
  contDiffOn_toFun _ μ ν := by
    have h := contDiff_turningVector
    refine ContDiff.contDiffOn ?_
    fin_cases μ <;> fin_cases ν <;> simp [standardStructure] <;>
      first
        | exact contDiff_const
        | exact h _
        | exact (h _).neg
  square _ y _ := standardStructure_sq (turningVector_unit y)
  orthogonal _ y _ := by
    show (standardStructure (turningVector y))ᵀ * 1 * standardStructure (turningVector y) = 1
    rw [Matrix.mul_one, standardStructure_transpose, Matrix.neg_mul,
      standardStructure_sq (turningVector_unit y), neg_neg]
  positive _ y _ := standardStructure_positive (turningVector y)
  comm_lift i j U ψ hl r hr := by
    obtain ⟨n, hn⟩ := exists_periods hl hr 0
    have e : turningVector (ψ r) = turningVector r := by
      simp only [turningVector, hn, mul_add, mul_comm (2 * Real.pi) (n : ℝ),
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    simp [jacobian_lift hl hr, e]

/-- The torus with this structure as a cobordism without ends. -/
abbrev turningCobordism : CobordismData (emptyData (⊥ : AddSubgroup (signClasses NoPoints)))
    (emptyData (⊥ : AddSubgroup (signClasses NoPoints))) noEnd noEnd (∅ : Set Torus) ∅
    (⊥ : AddSubgroup (signClasses Torus)) where
  atlas := torusAtlas
  isConical := torusCobordism.isConical
  isOriented := torusCobordism.isOriented
  isConvex := torusCobordism.isConvex
  metric := torusMetric
  leftEnd := emptyEnd _ ⟨_, .inl rfl⟩
  rightEnd := emptyEnd _ ⟨_, .inr rfl⟩
  isEndPair := torusCobordism.isEndPair
  isSurface := torusCobordism.isSurface
  meetsInCurves := torusCobordism.meetsInCurves
  classes_left := torusCobordism.classes_left
  surjective_left := torusCobordism.surjective_left
  classes_right := torusCobordism.classes_right
  surjective_right := torusCobordism.surjective_right
  leftTerm := emptyTerm
  rightTerm := emptyTerm
  isInvariant_left := torusCobordism.isInvariant_left
  isInvariant_right := torusCobordism.isInvariant_right
  complexField := turningField
  hasField_left i := i.elim
  hasField_right i := i.elim

open Classical in
/-- The constant form `J dx₁`. -/
def constantForm : FrameOneForm torusAtlas :=
  fun i x μ => if x ∈ torusAtlas.domain i ∧ μ = 1 then generator else 0

/-- It is a smooth 1-form. -/
theorem isOneForm_constantForm : torusBundle.IsOneForm constantForm := by
  refine ⟨fun i μ => ?_, fun i x hx => funext fun μ => if_neg fun h => hx h.1, fun i x μ => ?_,
    fun i j U ψ hl r hr _ μ => ?_⟩
  · exact (contDiffOn_const (c := if μ = 1 then generator else 0)).congr fun x hx => by
      by_cases hμ : μ = 1 <;> simp [constantForm, hx, hμ]
  · unfold constantForm
    split_ifs
    · exact star_generator
    · rw [star_zero_end, neg_zero]
  · have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    simp [torusBundle, constantForm, jacobian_lift hl hr, Matrix.one_apply, h1, h2, zero_smul_end,
      eq_comm]

/-- The point where the vector is the second one. -/
def quarterPoint : Coord 4 := EuclideanSpace.single 0 (1 / 4)

/-- The chart around it. -/
def quarterIndex : torusAtlas.Index := quarterPoint

/-- A quarter of a turn there. -/
theorem turningVector_quarter :
    2 * Real.pi * quarterPoint 0 = Real.pi / 2 := by
  simp [quarterPoint]
  ring

/-- The derivatives of a function of the first coordinate times the generator. -/
theorem pderiv_profile {f : ℝ → ℝ} {f' : ℝ} (z : Coord 4)
    (hf : HasDerivAt f f' (z 0)) (μ : Fin 4) :
    pderiv μ (fun y : Coord 4 => f (y 0) • generator) z =
      (if μ = 0 then f' else 0) • generator := by
  have h0 : HasFDerivAt (fun y : Coord 4 => y 0)
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : Coord 4 →L[ℝ] ℝ) z :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Coord 4 => f (y 0) • generator) _ z :=
    (hf.comp_hasFDerivAt z h0).smul_const generator
  rw [pderiv, h1.fderiv]
  by_cases hμ : μ = 0 <;> simp [hμ, eq_comm, zero_smul_end]

/-- **At one point the linearised operator kills `J dx₁` and the complex linear one does not.** -/
theorem deformed_turning (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    (turningCobordism.linearised α β (waveConnection 1 0) constantForm).2 quarterIndex quarterPoint
        0 2 = 0 ∧
      (turningCobordism.deformed α β (waveConnection 1 0) (fun _ => 1) constantForm).2 quarterIndex
        quarterPoint 0 2 = -(Real.pi • generator) := by
  have hz : quarterPoint ∈ torusAtlas.domain quarterIndex :=
    Metric.mem_ball_self (by norm_num)
  have hc : (waveConnection 1 0).form quarterIndex quarterPoint = 0 := by
    show waveForm 1 0 quarterIndex quarterPoint = 0
    rw [waveForm_zero]
    rfl
  have hg : ∀ y, turningCobordism.metric.gram quarterIndex y = 1 := fun _ => rfl
  set v := turningCobordism.complexField.oneFormI constantForm with hv
  have hu : ∀ μ ν, pderiv μ (fun y => constantForm quarterIndex y ν) quarterPoint = 0 :=
    fun μ ν => by
      have e : (fun y => constantForm quarterIndex y ν) =ᶠ[𝓝 quarterPoint]
          fun _ => if ν = 1 then generator else 0 := by
        filter_upwards [(torusAtlas.isOpen_domain quarterIndex).mem_nhds hz] with y hy
        simp [constantForm, hy]
      simp [pderiv, e.fderiv_eq]
  have hd : ∀ μ ν, pderiv μ (fun y => v quarterIndex y ν) quarterPoint =
      (if μ = 0 ∧ ν = 0 then 2 * Real.pi else 0) • generator := fun μ ν => by
    have e : (fun y => v quarterIndex y ν) =ᶠ[𝓝 quarterPoint] fun y =>
        (![fun t => -Real.cos (2 * Real.pi * t), fun _ => 0, fun _ => 0,
          fun t => -Real.sin (2 * Real.pi * t)] ν) (y 0) • generator := by
      filter_upwards [(torusAtlas.isOpen_domain quarterIndex).mem_nhds hz] with y hy
      fin_cases ν <;>
        simp [hv, ComplexField.oneFormI, turningField, standardStructure, turningVector,
          constantForm, hy, Fin.sum_univ_four, zero_smul_end] <;> module
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) (quarterPoint 0) := by
      simpa using (hasDerivAt_id (quarterPoint 0)).const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun t => -Real.cos (2 * Real.pi * t)) (2 * Real.pi)
        (quarterPoint 0) := by
      simpa [turningVector_quarter] using hl.cos.fun_neg
    have hsin : HasDerivAt (fun t => -Real.sin (2 * Real.pi * t)) 0 (quarterPoint 0) := by
      simpa [turningVector_quarter] using hl.sin.fun_neg
    rw [pderiv, e.fderiv_eq, ← pderiv]
    fin_cases ν <;>
      first
        | exact (pderiv_profile quarterPoint hcos μ).trans (by simp)
        | exact (pderiv_profile quarterPoint (hasDerivAt_const _ (0 : ℝ)) μ).trans (by simp)
        | exact (pderiv_profile quarterPoint hsin μ).trans (by simp)
  have hvs : IsC1 torusBundle v := .of_isOneForm
    (GaugeAnalysis.ComplexField.isOneForm_oneFormI turningCobordism.complexField isOneForm_constantForm)
  have h2 : ∀ w : FrameOneForm torusAtlas, IsC1 torusBundle w →
      (∀ μ ν, pderiv μ (fun y => w quarterIndex y ν) quarterPoint =
        pderiv ν (fun y => w quarterIndex y μ) quarterPoint) →
      ∀ μ ν, (turningCobordism.linearised α β (waveConnection 1 0) w).2 quarterIndex quarterPoint
        μ ν = 0 := fun w hws hw μ ν => by
    have h0 : ∀ a b, covCurl (waveConnection 1 0).form w quarterIndex quarterPoint a b = 0 :=
      fun a b => by rw [covCurl_flat hc, hw a b, sub_self]
    rw [ClosedCobordism.linearised_eq turningCobordism α β (waveConnection 1 0) hws]
    simp [CobordismData.linearised.operator, hz, selfDual, h0, smul_zero_end]
  have hv2 := h2 v hvs fun μ ν => by
    rw [hd, hd]
    simp only [and_comm]
  have hu2 := h2 constantForm (.of_isOneForm isOneForm_constantForm) fun μ ν => by rw [hu, hu]
  refine ⟨hu2 0 2, ?_⟩
  have hv1 := (ClosedCobordism.linearised_flat turningCobordism α β (waveConnection 1 0) hz hg hc
    hvs).1
  simp only [hd, Fin.sum_univ_four] at hv1
  simp only [CobordismData.deformed, CobordismData.deformed.doubled, ← hv, Pi.smul_apply, hu2,
    ComplexField.valueI, hv1, hv2]
  simp [turningField, standardStructure, turningVector, turningVector_quarter, torusMetric,
    zero_smul_end, smul_smul, Fin.sum_univ_four]
  module

/-- **The complex linear operator is not the linearised one.** -/
theorem deformed_turning_ne (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    turningCobordism.deformed α β (waveConnection 1 0) (fun _ => 1) constantForm ≠
      turningCobordism.deformed α β (waveConnection 1 0) (fun _ => 0) constantForm := fun e => by
  obtain ⟨h, h'⟩ := deformed_turning α β
  have h0 : (turningCobordism.deformed α β (waveConnection 1 0) (fun _ => 0) constantForm).2
      quarterIndex quarterPoint 0 2 = 0 := by
    simp [CobordismData.deformed, CobordismData.deformed.doubled, h, zero_smul_end, smul_zero_end]
  rw [e, h0] at h'
  exact generator_ne_zero ((smul_eq_zero_iff_right (R := ℝ) Real.pi_ne_zero).1
    (neg_eq_zero.1 h'.symm))

end GaugeAnalysis.Excision

end
