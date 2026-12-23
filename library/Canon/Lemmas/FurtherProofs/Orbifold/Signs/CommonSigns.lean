/-
Common signs of the operators with complex linear limits, from a self-dual two-form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexClassSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimits

/-!
# Common signs from a two-form

The operators over a four-orbifold whose limits at the ends are complex linear have common signs.
If a self-dual two-form of length one is given at the ends, then the signs of its complex structure
are such signs.  It need not be smooth.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.hasComplexSigns`: **common signs**.
-/

open Function MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (ImaginaryForm complexSigns continuous_metricSymbol fieldForm
  isMultiple_complexSigns metricSymbol_one productMatrix toForm toForm_conjugate
  toForm_imaginaryProduct)
open SliceDatum (ComplexTerm Label)

set_option maxSynthPendingDepth 3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Gauge transformations keep the complex structure of a self-dual two-form. -/
private theorem TwoForm.conjugateLp_lpStructure (w : F.TwoForm) (g : F.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 T.volume) :
    conjugateLp g (w.lpStructure f) = w.lpStructure (conjugateLp g f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjugateLp g (w.lpStructure f), w.coeFn_lpStructure f,
    w.coeFn_lpStructure (conjugateLp g f), coeFn_conjugateLp g f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_neg]
  refine congrArg Neg.neg (toForm.injective ?_)
  rw [toForm_conjugate, toForm_imaginaryProduct, toForm_imaginaryProduct, toForm_conjugate]
  refine PiLp.ext fun i => ?_
  change g.1 x * (∑ k, productMatrix (fieldForm (w.toFun x)) i k • toForm (f x) k) * (g.1 x)⁻¹ =
    ∑ k, productMatrix (fieldForm (w.toFun x)) i k • (g.1 x * toForm (f x) k * (g.1 x)⁻¹)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

namespace Ends

variable [T2Space M] {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {v : ∀ k, (N k).UnitForm}

/-- For the metric of the ends the operators have these terms of order zero at the ends. -/
theorem labelClass_one (x : ∀ k, Label (v k)) :
    W.labelClass x 1 = W.operators fun k => (x k).term := by
  rw [operators, principalPart,
    ← MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one]
  rfl

/-- **Common signs exist** if a self-dual two-form is given at the ends. -/
theorem IsAtEnds.hasComplexSigns [DecidableEq κ] {w : F.TwoForm} (hw : W.IsAtEnds v w) :
    W.HasComplexSigns v := by
  have h1 := W.hasEnds_operators (β := fun k (C : ComplexTerm (v k)) => C.1) fun k C => C.2.1
  have h2 (C : ∀ k, ComplexTerm (v k)) : ∀ L ∈ W.operators fun k => (C k).1,
      PropertyP.IsAlmostComplex w.jetStructure w.lpStructure L :=
    fun L hL => hw.isAlmostComplex hL fun k => (C k).2.2
  unfold HasComplexSigns
  simp only [labelClass_one, Label.term]
  refine ⟨complexSigns w.jetStructure w.lpStructure, fun C => ?_, fun C k t => ?_, fun g C => ?_⟩
  · exact (h1.isOperatorClass C).orients_complexSigns w.jetStructure_comp_self
      w.lpStructure_comp_self (h2 C)
  · exact (h1.isGlueing C k t).isExhausting.exists_complexSigns_eq
      (J := fun _ => w.jetStructure) (J' := fun _ => w.lpStructure)
      (𝒟 := fun _ => W.operators fun j => (update C k t j).1) (hw.eventually_isComplex k)
      (fun _ => w.jetStructure_comp_self) (fun _ => w.lpStructure_comp_self)
      w.jetStructure_comp_self w.lpStructure_comp_self (v k).jetStructure_comp_self
      (ContinuousLinearMap.ext (v k).valueTerm_valueTerm) (fun _ => h2 _) (h2 C)
      fun K hK => SliceDatum.isAlmostComplex_of_mem_lines (W.sign_mul_self k) (β := C k)
        (β' := t) hK
  · refine isMultiple_complexSigns w.jetStructure_comp_self w.lpStructure_comp_self
      (fun K => F.imaginaryForms.injective_jetValue ?_)
      (fun f => w.conjugateLp_lpStructure g.1 f) (h2 C)
    rw [jetValue_conjugateJets, w.jetValue_jetStructure, w.jetValue_jetStructure,
      jetValue_conjugateJets]
    exact w.conjugateLp_lpStructure g.1 _

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
