/-
Operators over the cylinder over a closed three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extended
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineOperators

/-!
# Limits at an end

Far out on an end of a four-orbifold the linearised equation at a connection is close to
`d/dt + D₀ + β`, where `D₀` is the extended Hessian of the reference connection of the slice and `β`
is of order zero.  For a critical connection `β` comes from its extended Hessian.  To compare signs
we also need terms `β` for which the operator is complex linear.  The complex structure is the
product with the self-dual two-form which belongs to a one-form of length one on the slice.  This
one-form need not be smooth, as in the theory of singular connections the field that is tangent to
the link is divided by its length.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.ZeroTerm`: the terms `β`.
* `FurtherProofs.Orbifold.SliceDatum.line`, `FurtherProofs.Orbifold.SliceDatum.lines`:
  operators over the cylinder.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm`: the one-forms of length one, with their complex
  structures.
* `FurtherProofs.Orbifold.SliceDatum.ComplexTerm`: the terms of complex linear operators.
* `FurtherProofs.Orbifold.SliceDatum.Label`: the limits.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (ImaginaryForm fieldForm imaginary imaginaryPair imaginaryProduct imaginarySymbol
  pairsIn valuesIn)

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

/-- A path of operators of order zero over the slice as an operator over the cylinder. -/
def valueTerm (b : ℝ →ᵇ N.ZeroTerm) : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4).compLpL 2 _
    ∘L N.bundle.imaginaryPairs.sliceTerm b ∘L
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary)).compLpL 2 _

/-- The one-forms of length one on the slice, with their complex structures of the forms over the
cylinder.  A one-form need not be smooth, but the commutator of its complex structure and the
extended Hessian is of order zero. -/
structure UnitForm where
  /-- The one-form. -/
  toFun : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ
  norm_eq_one (y : N.Slice) : ‖toFun y‖ = 1
  /-- The complex structure of the square integrable pairs over the slice. -/
  product : N.ZeroTerm
  /-- The commutator of the extended Hessian and the complex structure. -/
  commutator : N.ZeroTerm
  /-- **The complex structure** of the forms over the cylinder. -/
  jetStructure : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    N.bundle.cylinder.imaginaryForms.jets
  coeFn_valueTerm (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.valueTerm (.const ℝ product) f =ᵐ[N.frame.cylinder.volume]
      fun p => -imaginaryProduct (fieldForm (toFun p.2)) (f p)
  jetValue_jetStructure (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (jetStructure K) =
      N.valueTerm (.const ℝ product) (N.bundle.cylinder.imaginaryForms.jetValue K)
  line_jetStructure (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.line 0 (jetStructure K) = N.valueTerm (.const ℝ product) (N.line 0 K) +
      N.valueTerm (.const ℝ commutator) (N.bundle.cylinder.imaginaryForms.jetValue K)
  inner_commutator (x y : Completion (SmoothSection N.bundle.imaginaryPairs)) :
    ⟪commutator x, y⟫ = ⟪x, commutator y⟫

variable {N} (v : N.UnitForm)

/-- The complex structure of the square integrable forms over the cylinder. -/
def UnitForm.lpStructure : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  N.valueTerm (.const ℝ v.product)

/-- The one-form is smooth. -/
def UnitForm.IsSmooth : Prop := (MetricBundle.trivial N.frame ℝ).forms.IsSmooth v.toFun

/-- The terms of invertible complex linear operators. -/
def ComplexTerm : Type _ :=
  {β : N.ZeroTerm // (N.line (.const ℝ β)).IsInvertible ∧
    N.line (.const ℝ β) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ β)}

/-- **The limits at an end**: critical connections and complex linear operators. -/
abbrev Label : Type _ := {B // N.term.IsCritical B} ⊕ ComplexTerm v

end FurtherProofs.Orbifold.SliceDatum
