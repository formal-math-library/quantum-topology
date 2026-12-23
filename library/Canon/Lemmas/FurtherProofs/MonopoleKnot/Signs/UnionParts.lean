/-
Operators on forms and on spinors over unions along long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionCuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartLimits

/-!
# Forms and spinors over unions

Some ends of two four-manifolds are joined in longer and longer necks.  Operators on forms over the
two manifolds whose limits agree on the joined ends are glued to such operators over the union, and
so are operators on spinors.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.formPieces`: one-forms are cut in a neck.
* `FurtherProofs.MonopoleKnot.IsNeckOf.spinorPieces`: spinors are cut in a neck.

## Main results

* `FurtherProofs.InstantonKnot.MetricSlice.isGlueingAlong_forms`: operators on forms are glued.
* `FurtherProofs.MonopoleKnot.isGlueingAlong_spinors`: operators on spinors are glued.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {T' : InstantonKnot.MetricFrame I' L 4}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T'' : InstantonKnot.MetricFrame I'' R 4} {s : L → ℝ}
  {s' : R → ℝ}

namespace InstantonKnot

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {𝒮 : Type*} {A : 𝒮 → MetricSlice J 3}

section Neck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {r : ℝ}

/-- One-forms are cut in the neck. -/
def LongNeck.formPieces (X : LongNeck T' s T'' s' T r) :
    Pieces (MetricBundle.trivial T ℝ).forms.jets (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)
      ((MetricBundle.trivial T' ℝ).forms.jets × (MetricBundle.trivial T'' ℝ).forms.jets)
      (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T'.volume × Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T''.volume) :=
  X.pieces (PiLp 2 fun _ : Fin 4 => ℝ) X.isNeckHalf_left.toIsIdentification.trivial.forms
    X.isNeckHalf_right.toIsIdentification.trivial.forms

namespace MetricSlice

variable {κ : Type*} [Fintype κ] {N : κ → 𝒮} {ε : κ → ℝ} (W : Ends T (fun k => A (N k)) ε)

/-- Operators on forms are operators of Dirac type with given limits. -/
private theorem formClass_one (x : ∀ k, (A (N k)).frame.FormTerm) :
    W.isEndSystem.formClass x 1 = W.limitClass (F₀ := fun S => (A S).frame.sliceForms)
      (fun S => (A S).frame.isIdentification_lineForms) (valueSymbol ℝ)
        (consForm 3 ℝ).symm.toContinuousLinearEquiv (consForm 3 ℝ).toContinuousLinearEquiv
          (fun k => (W.isIdentification k).trivial.forms) fun k => (x k).1 := by
  have h := MetricBundle.metricOperator_one (F := (MetricBundle.trivial T ℝ).forms)
    MonopoleKnot.continuous_formSymbol MonopoleKnot.formSymbol_one
  exact congrArg (endClass atTop W.isEndSystem.formPieces · fun k => (x k).operator) h

end MetricSlice

end Neck

variable {K κ κ' : Type*} [Fintype K] [Fintype κ] [Fintype κ'] {N : K → 𝒮} {N₁ : κ → 𝒮}
  {N₂ : κ' → 𝒮} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : MetricSlice.Ends T' (fun k => A (Sum.elim N N₁ k)) (Sum.elim ε ε₁)}
  {W'' : MetricSlice.Ends T'' (fun k => A (Sum.elim N N₂ k)) (Sum.elim ε' ε₂)} {ι : Type*}
  {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, MetricSlice.Ends (T i) (fun k => A (Sum.elim N₁ N₂ k)) (Sum.elim ε₁ ε₂)}

/-- **Operators on forms with given limits** are glued along necks. -/
theorem MetricSlice.isGlueingAlong_forms (hr : Tendsto r l atTop)
    (hX : ∀ i, IsUnion (X i) W' W'' (W i)) {x : ∀ k, (A (Sum.elim N N₁ k)).frame.FormTerm}
    {y : ∀ k, (A (Sum.elim N N₂ k)).frame.FormTerm} {w : ∀ k, (A (Sum.elim N₁ N₂ k)).frame.FormTerm}
    (h : AreJoinedLimits (𝓛 := fun S => (A S).frame.FormTerm) x y w) :
    IsGlueingAlong l (fun i => (X i).formPieces) (fun i => (W i).isEndSystem.formClass w 1)
      (W'.isEndSystem.formClass x 1) (W''.isEndSystem.formClass y 1) := by
  classical
  have h1 (i : ι) := ((W i).isEndSystem.hasEnds_isMoving_forms.1 1).isOperatorClass w
  have h2 := (W'.isEndSystem.hasEnds_isMoving_forms.1 1).isOperatorClass x
  have h3 := (W''.isEndSystem.hasEnds_isMoving_forms.1 1).isOperatorClass y
  simp only [formClass_one] at h1 h2 h3 ⊢
  exact isGlueingAlong (𝓛 := fun S => (A S).frame.FormTerm)
    (fun S => (A S).frame.isIdentification_lineForms) _ _ _ _ _ (fun S s => s.1) hr hX
      (fun i k => ((W i).isIdentification k).trivial.forms) _ _ h h1 h2 h3

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

variable {S' : SpincBundle T'} {S'' : SpincBundle T''} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- Spinors are cut in the neck. -/
def IsNeckOf.spinorPieces {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    {T : MetricFrame I M 4} {S : SpincBundle T} {r : ℝ} {X : LongNeck T' s T'' s' T r}
    (h : IsNeckOf X S W' W'') : Pieces S.plus.jets (Lp ℍ[ℝ] 2 T.volume)
      (S'.plus.jets × S''.plus.jets) (Lp ℍ[ℝ] 2 T'.volume × Lp ℍ[ℝ] 2 T''.volume) :=
  X.pieces ℍ[ℝ] h.isIdentification_plus_left h.isIdentification_plus_right

/-- Operators on spinors are operators of Dirac type with given limits. -/
private theorem spinorClass_one [Fintype κ] (W' : S'.Ends N₁ ε₁) (x : ∀ k, (N₁ k).SpinorTerm) :
    W'.spinorClass x 1 = W'.toEnds.toMetricEnds.limitClass (A := SliceDatum.toMetricSlice)
      (F₀ := SliceDatum.spinors) (fun N c => N.spinors.isIdentification_translate c) cliffordSymbol
        (.id ℝ ℍ[ℝ]) (.id ℝ ℍ[ℝ]) W'.isIdentification_plus fun k => (x k).1 := by
  have h := MetricBundle.metricOperator_one (F := S'.plus) continuous_spinorSymbol spinorSymbol_one
  exact congrArg (endClass atTop W'.spinorPieces · fun k => (x k).operator) h

variable [Fintype K] [Fintype κ] [Fintype κ'] {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}

/-- **Operators on spinors with given limits** are glued along necks. -/
theorem isGlueingAlong_spinors (hr : Tendsto r l atTop) (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hW : ∀ i, HasOuterEnds (X i) W' W'' (W i)) {x : ∀ k, (Sum.elim N N₁ k).SpinorTerm}
    {y : ∀ k, (Sum.elim N N₂ k).SpinorTerm} {w : ∀ k, (Sum.elim N₁ N₂ k).SpinorTerm}
    (h : AreJoinedLimits (𝓛 := SliceDatum.SpinorTerm) x y w) :
    IsGlueingAlong l (fun i => (hX i).spinorPieces) (fun i => (W i).spinorClass w 1)
      (W'.spinorClass x 1) (W''.spinorClass y 1) := by
  classical
  have h1 (i : ι) := ((W i).hasEnds_isMoving_spinors.1 1).isOperatorClass w
  have h2 := (W'.hasEnds_isMoving_spinors.1 1).isOperatorClass x
  have h3 := (W''.hasEnds_isMoving_spinors.1 1).isOperatorClass y
  simp only [spinorClass_one] at h1 h2 h3 ⊢
  exact MetricSlice.isGlueingAlong (A := SliceDatum.toMetricSlice) (F₀ := SliceDatum.spinors)
    (F := fun N => N.spinc.plus) (𝓛 := SliceDatum.SpinorTerm) (W' := W'.toEnds.toMetricEnds)
    (W'' := W''.toEnds.toMetricEnds) (W := fun i => (W i).toEnds.toMetricEnds)
    (fun N c => N.spinors.isIdentification_translate c) cliffordSymbol (.id ℝ ℍ[ℝ]) (.id ℝ ℍ[ℝ])
    W'.isIdentification_plus W''.isIdentification_plus (fun N s => s.1) hr
      (fun i => isUnion (hX i) (hW i)) (fun i => (W i).isIdentification_plus)
        (fun i => (hX i).isIdentification_plus_left) (fun i => (hX i).isIdentification_plus_right) h
          h1 h2 h3

end MonopoleKnot

end FurtherProofs
