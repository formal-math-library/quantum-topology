/-
The limits of the linearised equations at an end of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndFieldExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitOperators

/-!
# Limits at an end

Far out on an end of a four-manifold the linearised equation at a connection is close to
`d/dt + D₀ + β`, where `D₀` is the extended Hessian of the reference connection of the slice and `β`
is of order zero.  For a critical connection `β` comes from its extended Hessian.  To compare signs
we also need terms `β` for which the operator is complex linear.  The complex structure is the
product with the self-dual two-form which belongs to a one-form of length one on the slice.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.ZeroTerm`: the terms `β`.
* `FurtherProofs.InstantonKnot.SliceDatum.line`, `FurtherProofs.InstantonKnot.SliceDatum.lines`:
  operators over the cylinder.
* `FurtherProofs.InstantonKnot.SliceDatum.cuts`: the cylinder is cut.
* `FurtherProofs.InstantonKnot.SliceDatum.ComplexTerm`: the terms of complex linear operators.
* `FurtherProofs.InstantonKnot.SliceDatum.Label`: the limits.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot.MetricBundle (pairJets trivial)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] (N : SliceDatum I)

/-- The operators of order zero on the square integrable pairs over the slice. -/
abbrev ZeroTerm : Type _ := Completion (SmoothSection N.bundle.imaginaryPairs) →L[ℝ]
  Completion (SmoothSection N.bundle.imaginaryPairs)

/-- The operator `d/dt + D₀ + b t` over the cylinder. -/
def line (b : ℝ →ᵇ N.ZeroTerm) : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  N.bundle.imaginaryPairs.lineOperator (Ψ := N.frame.cylinderEnd 1 (one_mul 1))
    N.bundle.cylinder.imaginaryForms imaginarySymbol
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
    (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) b

/-- The operators over the cylinder whose terms tend to `β₀` for times of the sign `-ε` and to `β₁`
for times of the sign `ε`. -/
def lines (ε : ℝ) (β₀ β₁ : N.ZeroTerm) : Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  {K | ∃ b : ℝ →ᵇ N.ZeroTerm, Tendsto (fun t => b (ε * t)) atBot (𝓝 β₀) ∧
    Tendsto (fun t => b (ε * t)) atTop (𝓝 β₁) ∧ K = N.line b}

/-- Forms over the cylinder over an end of the sign `ε` are cut into forms over two cylinders. -/
def cuts (ε : ℝ) (hε : ε * ε = 1) (a : ℝ) : Ioi (0 : ℝ) → Pieces
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)
    (N.bundle.cylinder.imaginaryForms.jets × N.bundle.cylinder.imaginaryForms.jets)
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ×
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  MetricFrame.End.laterPieces (Ψ := N.frame.cylinderEnd ε hε) (ImaginaryForm 4)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) a

/-- The one-forms of length one on the slice. -/
structure UnitForm where
  /-- The one-form. -/
  toFun : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ
  isSmooth : (trivial N.frame ℝ).forms.IsSmooth toFun
  norm_eq_one (y : N.Slice) : ‖toFun y‖ = 1

variable {N} (v : N.UnitForm)

/-- **The complex structure** of the forms over the cylinder. -/
def UnitForm.jetStructure :
    N.bundle.cylinder.imaginaryForms.jets →L[ℝ] N.bundle.cylinder.imaginaryForms.jets :=
  -pairJets N.bundle.cylinder.isParallelPairing_imaginaryProduct (isBounded_fieldForm v.isSmooth)

/-- The complex structure of the square integrable forms over the cylinder. -/
def UnitForm.lpStructure : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  -fieldMulL _ _ ((isBounded_fieldForm v.isSmooth).memLp imaginaryProduct)

/-- The terms of invertible complex linear operators. -/
def ComplexTerm : Type _ :=
  {β : N.ZeroTerm // (N.line (.const ℝ β)).IsInvertible ∧
    N.line (.const ℝ β) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ β)}

/-- **The limits at an end**: critical connections and complex linear operators. -/
abbrev Label : Type _ := {B // N.term.IsCritical B} ⊕ ComplexTerm v

variable {v}

/-- The term of a limit. -/
def Label.term : Label v → N.ZeroTerm := Sum.elim (fun B => N.term.limitTerm B.2.1) Subtype.val

end FurtherProofs.InstantonKnot.SliceDatum
