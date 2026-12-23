/-
The operators over a bordism and their signs relative to signs at the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedTerms

/-!
# Operators and signs relative to the ends

## Main results

* `FurtherProofs.Orbifold.SliceDatum.RegularTerm`: the terms of order zero over a slice whose
  operators over the cylinder are invertible.
* `FurtherProofs.Orbifold.QuaternionBundle.WeightSigns`: signs of the operators on the forms over
  a four-orbifold, for each weight.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.operators`: the operators over a bordism with
  the limits `d/dt + D₀ + β₁` at the incoming end and `d/dt + D₀ + β₀` at the outgoing end.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.AreRelativeSigns`: the operators with the
  limits `β₁` and `β₀` have the signs `δ` relative to the signs `σ₁` and `σ₀` over the cylinders
  over the ends, which change `β₁` to `c₁` and `c₀` to `β₀`: with the limits `c₁` and `c₀` the
  signs are those of the complex structure of the self-dual two-form `w`.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.AreSmallSigns`: for all small weights `exp (ε
  t)` the operators with the limits `β₁` and `β₀` have the signs `δ` relative to the signs `σ₁`
  and `σ₀` over the cylinders over the ends, which change `β₁` and `β₀` to their complex linear
  parts.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm Multiplies Orients OrientsMoving complexSigns)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- The terms of order zero over a slice whose operators over the cylinder are invertible. -/
abbrev SliceDatum.RegularTerm (N : SliceDatum I) : Type _ :=
  {β : N.ZeroTerm // (N.line (.const ℝ β)).IsInvertible}

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

variable {N₁ N₀ : SliceDatum (𝓡 3)}

variable (F) in
/-- Signs of the operators on the forms over a four-orbifold, for each weight. -/
abbrev QuaternionBundle.WeightSigns : Type _ :=
  ℝ → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)

namespace QuaternionBundle.Cobordism

variable (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀)

/-- **The operators over a bordism** with the limits `d/dt + D₀ + β₁` at the incoming end and
`d/dt + D₀ + β₀` at the outgoing end. -/
def operators (β₁ : N₁.ZeroTerm) (β₀ : N₀.ZeroTerm) :
    Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :=
  Ends.operators W fun
    | .inl _ => β₁
    | .inr _ => β₀

/-- The operators with the limits `β₁` and `β₀` have the signs `δ` **relative** to the signs `σ₁`
and `σ₀` over the cylinders over the ends, which change `β₁` to `c₁` and `c₀` to `β₀`: with the
limits `c₁` and `c₀` the signs are those of the complex structure of the self-dual two-form `w`. -/
structure AreRelativeSigns (w : F.TwoForm) (β₁ c₁ : N₁.ZeroTerm) (β₀ c₀ : N₀.ZeroTerm)
    (σ₁ : BorderFunction N₁.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N₁.frame.cylinder.volume))
    (σ₀ : BorderFunction N₀.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N₀.frame.cylinder.volume))
    (δ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)) : Prop where
  orients : Orients (W.operators β₁ β₀) δ
  exists_multiplies : ∃ γ, Orients (W.operators c₁ β₀) γ ∧
    Multiplies atTop (W.pieces (.inl 0)) 1 (W.operators c₁ β₀) γ (W.operators β₁ β₀) δ
      (N₁.lines (-1) β₁ c₁) σ₁ ∧
    Multiplies atTop (W.pieces (.inr 0)) 1 (W.operators c₁ β₀) γ (W.operators c₁ c₀)
      (complexSigns w.jetStructure w.lpStructure) (N₀.lines 1 c₀ β₀) σ₀

/-- For all small weights `exp (ε t)` the operators with the limits `β₁` and `β₀` have the signs `δ`
relative to the signs `σ₁` and `σ₀` over the cylinders over the ends, which change `β₁` and `β₀` to
their complex linear parts.  The signs do not jump. -/
def AreSmallSigns (w : F.TwoForm) (v₁ : N₁.UnitForm) (v₀ : N₀.UnitForm) (β₁ : N₁.ZeroTerm)
    (β₀ : N₀.ZeroTerm) (σ₁ : N₁.WeightSigns) (σ₀ : N₀.WeightSigns) (δ : F.WeightSigns) : Prop :=
  ∃ ε₀ > 0, (∀ ε ∈ Ioc 0 ε₀, W.AreRelativeSigns w (β₁ - ε • .id ℝ _)
      (v₁.complexPart β₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _) (v₀.complexPart β₀ - ε • .id ℝ _) (σ₁ ε)
      (σ₀ ε) (δ ε)) ∧
    ∃ D, OrientsMoving D (fun ε : Ioc (0 : ℝ) ε₀ =>
      W.operators (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε

end QuaternionBundle.Cobordism

end FurtherProofs.Orbifold
