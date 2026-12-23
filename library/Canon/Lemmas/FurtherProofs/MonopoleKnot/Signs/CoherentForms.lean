/-
Coherent signs of operators on forms over a four-manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ReferenceSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceComplex

/-!
# Coherent signs of operators on forms

Over a four-manifold with ends the operators on forms have signs for all metrics and for all complex
linear limits at the ends.  They are coherent if they do not jump when the metric moves, and if they
multiply with the complex signs over the cylinders when a limit is changed.

## Main definition

* `FurtherProofs.InstantonKnot.IsEndSystem.AreFormSigns`: coherent signs.

## Main result

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_areFormSigns`: **coherent signs exist**, and
  those for one choice of limits may be given.
-/

open scoped Manifold ContDiff
open Set Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

open MonopoleKnot (formOperator)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Sections over the cylinder over an end are cut by complex linear maps. -/
private theorem isComplex_cuts {Ψ : T.End J} {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {F : MetricBundle Ψ.frame.cylinder V} {A : F.jets →L[ℝ] F.jets}
    {y : V →L[ℝ] V} (y' : W →L[ℝ] W) (hF : ∀ c, F.IsIdentification F (translate Ψ.Slice c))
    (hA : ∀ u, F.jetValue (A u) = y.compLpL 2 Ψ.frame.cylinder.volume (F.jetValue u)) (a : ℝ)
    (b : Ioi (0 : ℝ)) : (MetricFrame.End.laterPieces W hF a b).IsComplex A (y'.compLpL 2 _)
      (A.prodMap A) ((y'.compLpL 2 _).prodMap (y'.compLpL 2 _)) :=
  (Ψ.laterNeck a b.2).isComplex_pieces y' _ _ hA hA hA

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Forms over the cylinder over an end are cut by complex linear maps. -/
private theorem isComplex_formCuts {Ψ : T.End J} (hI : IsComplexField Ψ.frame.sliceForms
      (hessianSymbol ℝ) fun _ => (formI ℝ).toContinuousLinearMap) (a : ℝ) (b : Ioi (0 : ℝ)) :
    (Ψ.formCuts a b).IsComplex Ψ.frame.formJetsI Ψ.frame.formLpI
      (Ψ.frame.formJetsI.prodMap Ψ.frame.formJetsI)
      (Ψ.frame.formLpI.prodMap Ψ.frame.formLpI) := by
  have h := isComplex_cuts (F := Ψ.frame.lineForms) (A := Ψ.frame.formJetsI) (y := lineI) lineI
    Ψ.frame.isIdentification_lineForms
  have h1 := h (MetricFrame.jetValue_formJetsI hI) a b
  exact h1

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {τ : M → ℝ} {Φ : κ → T.End J}

/-- The signs `σ x G` of the operators on forms with the limits `x` do not jump when the metric `G`
moves.  They multiply with the complex signs over the cylinders over the ends. -/
structure IsEndSystem.AreFormSigns (h : IsEndSystem τ Φ)
    (σ : (∀ k, (Φ k).frame.FormTerm) → T.Metric → BorderFunction
      (MetricBundle.trivial T ℝ).forms.jets (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)) :
    Prop where
  orientsMoving (x : ∀ k, (Φ k).frame.FormTerm) : OrientsMoving formOperator (h.formClass x) (σ x)
  multiplies (x : ∀ k, (Φ k).frame.FormTerm) (k : κ) (t : (Φ k).frame.FormTerm) (G : T.Metric) :
    Multiplies atTop (h.formPieces k) 1 (h.formClass (update x k t) G) (σ (update x k t) G)
      (h.formClass x G) (σ x G) ((Φ k).frame.formLines (Φ k).sign (x k) t)
      (complexSigns (Φ k).frame.formJetsI (Φ k).frame.formLpI)

/-- **Coherent signs of operators on forms** exist.  They are given for one choice of limits. -/
theorem IsEndSystem.exists_areFormSigns (h : IsEndSystem τ Φ) {x₀ : ∀ k, (Φ k).frame.FormTerm}
    {o : T.Metric → BorderFunction (MetricBundle.trivial T ℝ).forms.jets
      (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)}
    (ho : OrientsMoving formOperator (h.formClass x₀) o) :
    ∃ σ, h.AreFormSigns σ ∧ ∀ G, IsMultiple 1 (h.formClass x₀ G) (o G) (σ x₀ G) := by
  have h1 := h.hasEnds_isMoving_forms
  have h2 (k : κ) := (x₀ k).2.1.choose
  have h3 := HasEnds.exists_multiplies_complexSigns h1.1 h1.2
    (J := fun k => (Φ k).frame.formJetsI) (K := fun k => (Φ k).frame.formLpI)
    (fun k => .of_forall fun a => .of_forall fun b => isComplex_formCuts (h2 k) a b)
    (fun k => MetricFrame.formJetsI_comp_formJetsI (h2 k))
    (fun k => MetricFrame.formLpI_comp_formLpI)
    (fun k s t T hT => MetricFrame.isAlmostComplex_of_mem_formLines (Φ k).sign_mul_self hT) ho
  obtain ⟨σ, hσ, e, hm⟩ := h3
  exact ⟨σ, ⟨hσ, hm⟩, e⟩

end FurtherProofs.InstantonKnot
