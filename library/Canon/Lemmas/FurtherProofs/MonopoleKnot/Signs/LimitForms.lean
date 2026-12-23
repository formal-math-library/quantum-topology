/-
Coherent signs of operators on forms over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexNormal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceComplex

/-!
# Coherent signs on forms over a cylinder

The limits of an operator on forms over a cylinder need not be complex linear.  There are signs for
all limits that multiply when the cylinder is cut, and at one complex linear limit they are the
complex signs.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.FormLimit`: all limits on forms.
* `FurtherProofs.InstantonKnot.MetricFrame.formPaths`: the operators on forms with two limits.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.End.exists_formSigns`: **coherent signs** on forms.
-/

open scoped Manifold ContDiff
open Set Filter MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

section Slice

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (T : MetricFrame I Y 3)

/-- All terms of order zero on forms for which the operator over the cylinder is invertible. -/
def FormLimit : Type :=
  {β : Completion (SmoothSection T.sliceForms) →L[ℝ] Completion (SmoothSection T.sliceForms) //
    (T.formLine (.const ℝ β)).IsInvertible}

variable {T} in
/-- Complex linear limits are limits. -/
def FormTerm.toLimit (s : T.FormTerm) : T.FormLimit := ⟨s.1, s.2.2⟩

/-- The operators on forms over the cylinder over an end of the sign `ε` whose terms tend to `s` and
to `t`. -/
def formPaths (ε : ℝ) (s t : T.FormLimit) :
    Set (T.lineForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.cylinder.volume) :=
  T.sliceForms.pathOperators T.lineForms (valueSymbol ℝ)
    (consForm 3 ℝ).symm.toContinuousLinearEquiv (consForm 3 ℝ).toContinuousLinearEquiv ε s.1 t.1

end Slice

namespace End

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {T : MetricFrame J M 4} (Ψ : T.End I)

/-- Operators on forms over the cylinder over an end are glued. -/
theorem isGlueing_formPaths (a : ℝ) (r s t : Ψ.frame.FormLimit) :
    IsGlueing atTop (Ψ.formCuts a) (Ψ.frame.formPaths Ψ.sign r t) (Ψ.frame.formPaths Ψ.sign r s)
      (Ψ.frame.formPaths Ψ.sign s t) := by
  have h := MetricBundle.isGlueing_lineOperators (F := Ψ.frame.sliceForms) (γ := valueSymbol ℝ)
    (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := (consForm 3 ℝ).toContinuousLinearEquiv) Ψ.frame.isIdentification_lineForms
    (β := fun s : Ψ.frame.FormLimit => s.1) (fun s => by
      rw [MetricBundle.lineOperator_eq]
      exact s.2) a r s t
  simp only [MetricBundle.lineOperators_eq] at h
  exact h

/-- **Coherent signs on forms** over the cylinder over an end exist.  They are the complex signs if
both limits are the same complex linear term. -/
theorem exists_formSigns (hI : IsComplexField Ψ.frame.sliceForms (hessianSymbol ℝ)
      fun _ => (formI ℝ).toContinuousLinearMap) : ∃ σ : Ψ.frame.FormLimit → Ψ.frame.FormLimit →
      BorderFunction Ψ.frame.lineForms.jets
        (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 Ψ.frame.cylinder.volume),
    (∀ s t, Orients (Ψ.frame.formPaths Ψ.sign s t) (σ s t)) ∧
    (∀ r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop, Multiplies atTop (Ψ.formCuts a) 1
      (Ψ.frame.formPaths Ψ.sign r t) (σ r t) (Ψ.frame.formPaths Ψ.sign r s) (σ r s)
      (Ψ.frame.formPaths Ψ.sign s t) (σ s t)) ∧
    ∀ s : Ψ.frame.FormTerm, IsMultiple 1 (Ψ.frame.formPaths Ψ.sign s.toLimit s.toLimit)
      (σ s.toLimit s.toLimit) (complexSigns Ψ.frame.formJetsI Ψ.frame.formLpI) := by
  have h := MetricBundle.exists_complexLine (F := Ψ.frame.sliceForms) (γ := valueSymbol ℝ)
    (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (L' := (consForm 3 ℝ).toContinuousLinearEquiv) Ψ.frame.isIdentification_lineForms
    (A := Ψ.frame.formJetsI) (A' := Ψ.frame.formLpI) (Y := fun _ => lineI) (Y' := fun _ => lineI)
    (fun u => by
      rw [jetValue_formJetsI hI]
      exact lineI.coeFn_compLpL _) (fun f => lineI.coeFn_compLpL f)
    (formJetsI_comp_formJetsI hI) formLpI_comp_formLpI (β := fun s : Ψ.frame.FormLimit => s.1)
    (fun s => by
      rw [MetricBundle.lineOperator_eq]
      exact s.2) (C := range FormTerm.toLimit) (by
        rintro _ ⟨s, rfl⟩
        rw [MetricBundle.lineOperator_eq]
        exact formLine_comp_formJetsI s.2.1.choose s.2.1.choose_spec)
  simp only [MetricBundle.lineOperators_eq] at h
  obtain ⟨σ, hσ, m, ρ, hρ, h⟩ := h
  exact ⟨σ, hσ, m, fun s => hρ ⟨_, s, rfl⟩ ▸ h ⟨_, s, rfl⟩ ⟨_, s, rfl⟩⟩

end End

end FurtherProofs.InstantonKnot.MetricFrame
