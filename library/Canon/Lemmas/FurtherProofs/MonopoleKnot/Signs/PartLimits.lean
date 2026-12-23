/-
Operators on forms and on spinors with given limits at the ends, for all metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Flux
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SliceForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartSymbols
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts

/-!
# Forms and spinors with given limits at the ends

Over a four-manifold with ends there are operators on forms, and operators on spinors, with given
complex linear limits at the ends.  They exist for all Riemannian metrics and move with the metric.

## Main definitions

* `FurtherProofs.InstantonKnot.IsEndSystem.formClass`: the operators on forms.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.spinorClass`: the operators on spinors.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.hasEnds_isMoving_forms`: the limits on forms.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.hasEnds_isMoving_spinors`: the limits on spinors.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : InstantonKnot.MetricFrame I M 4} {κ : Type*}

namespace InstantonKnot.IsEndSystem

open MonopoleKnot (formOperator continuous_formSymbol formSymbol_one isFredholm_formOperator_add)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {τ : M → ℝ} {Φ : κ → T.End J}
  (h : IsEndSystem τ Φ)

/-- One-forms are cut far out on the end `k`. -/
def formPieces (k : κ) : Ioi (0 : ℝ) → Pieces (MetricBundle.trivial T ℝ).forms.jets
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)
    ((MetricBundle.trivial T ℝ).forms.jets × (Φ k).frame.lineForms.jets)
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume ×
      Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 (Φ k).frame.cylinder.volume) :=
  h.pieces k (PiLp 2 fun _ : Fin 4 => ℝ) (Φ k).frame.isIdentification_lineForms
    (Φ k).isIdentification.trivial.forms

variable [Fintype κ]

/-- **The operators on forms with given limits** at the ends for the metric `G`. -/
def formClass (x : ∀ k, (Φ k).frame.FormTerm) (G : T.Metric) :
    Set ((MetricBundle.trivial T ℝ).forms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) :=
  endClass atTop h.formPieces (formOperator G) fun k => (x k).operator

/-- **Operators on forms with given limits at the ends** for all metrics. -/
theorem hasEnds_isMoving_forms [DecidableEq κ] :
    (∀ G, HasEnds atTop h.formPieces (fun k r => (Φ k).formCuts r) (fun x => h.formClass x G)
        fun k s t => (Φ k).frame.formLines (Φ k).sign s t) ∧
      ∀ x, IsMoving (formOperator (T := T)) (h.formClass x) := by
  have h1 := (MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol.hasEnds_isMoving (h := h)
    (F₁ := fun k => (Φ k).frame.sliceForms) (G := fun k => (Φ k).frame.lineForms)
    (ρ := (consForm 3 ℝ).symm) (σ := (consForm 3 ℝ).symm)
    (b := fun k (s : (Φ k).frame.FormTerm) => s.1) isDiracSymbol_valueSymbol
    (fun k => by exact (Φ k).isSliceBundle_values ((Φ k).isIdentification_trivial ℝ))
    (fun p => by rw [valueSymbol_zero]; rfl) (fun k => (Φ k).frame.isParallelSymbol_sliceForms)
    consForm_symm_valueSymbol (fun k => (Φ k).frame.isIdentification_lineForms)
    (fun k => (Φ k).isIdentification.trivial.forms) (fun k => (Φ k).frame.isParallel_lineForms)
    continuous_formSymbol formSymbol_one (fun b hb => isFredholm_formOperator_add hb)
    fun k s => by
      rw [MetricBundle.lineOperator_eq]
      exact s.2.2
  simp only [MetricBundle.lineOperator_eq, MetricBundle.lineOperators_eq] at h1
  exact h1

end InstantonKnot.IsEndSystem

namespace MonopoleKnot.SpincBundle

open InstantonKnot

variable {S : SpincBundle T}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The values of the Dirac operator on an end are spinors on the slices. -/
private theorem End.isSliceBundle_minus (e : S.End) :
    e.toMetricEnd.IsSliceBundle S.minus e.datum.spinors (.refl ℝ ℍ[ℝ]) :=
  ⟨e.datum.spinc.minus, e.isIdentification_minus, e.datum.isParallel_minus⟩

namespace Ends

variable {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)

/-- Spinors are cut far out on the end `k`. -/
def spinorPieces (k : κ) : Ioi (0 : ℝ) → Pieces S.plus.jets (Lp ℍ[ℝ] 2 T.volume)
    (S.plus.jets × (N k).spinc.plus.jets)
    (Lp ℍ[ℝ] 2 T.volume × Lp ℍ[ℝ] 2 (N k).metric.cylinder.volume) :=
  W.isEndSystem.pieces k ℍ[ℝ] (fun c => (N k).spinors.isIdentification_translate c)
    (W.isIdentification_plus k)

variable [Fintype κ]

/-- **The operators on spinors with given limits** at the ends for the metric `G`. -/
def spinorClass (x : ∀ k, (N k).SpinorTerm) (G : T.Metric) :
    Set (S.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume) :=
  endClass atTop W.spinorPieces (S.spinorOperator G) fun k => (x k).operator

/-- **Operators on spinors with given limits at the ends** for all metrics. -/
theorem hasEnds_isMoving_spinors [DecidableEq κ] :
    (∀ G, HasEnds atTop W.spinorPieces
        (fun k r => (N k).spinorCuts (ε k) (W.sign_mul_self k) r) (fun x => W.spinorClass x G)
        fun k s t => (N k).spinorLines (ε k) s t) ∧
      ∀ x, IsMoving S.spinorOperator (W.spinorClass x) := by
  have h := S.isParallelSymbol_cliffordSymbol.hasEnds_isMoving (h := W.isEndSystem)
    (F₁ := fun k => (N k).spinors) (G := fun k => (N k).spinc.plus) (ρ := .refl ℝ ℍ[ℝ])
    (σ := .refl ℝ ℍ[ℝ]) (b := fun k (s : (N k).SpinorTerm) => s.1) isDiracSymbol_cliffordSymbol
    (fun k => by exact (W.toEnd k).isSliceBundle_minus)
    (fun p => by simp [cliffordSymbol_apply, clifford_single_zero])
    (fun k => (N k).isParallelSymbol_spinors) (fun i p => rfl)
    (fun k c => (N k).spinors.isIdentification_translate c) (fun k => W.isIdentification_plus k)
    (fun k => (N k).isParallel_plus) continuous_spinorSymbol spinorSymbol_one
    (fun b hb => isFredholm_spinorOperator_add S hb) fun k s => by exact s.2.2
  exact h

end Ends

end MonopoleKnot.SpincBundle

end FurtherProofs
