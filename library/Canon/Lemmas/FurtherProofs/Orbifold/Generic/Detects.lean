/-
Slice terms which determine the coclosed one-forms over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# Detection of coclosed forms over orbifolds

The perturbations of a slice should be so many that the products with them determine the one-forms
which are orthogonal to the gauge directions.

## Main definitions

* `FurtherProofs.Orbifold.SliceTerm.DetectsAt 𝓣 a`: the slice terms in `𝓣` detect coclosed forms
  at the connection `a`.
* `FurtherProofs.Orbifold.SliceTerm.Detects 𝓣`: they do so at all irreducible connections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [OrbifoldSpace I S] [MeasurableSpace S] [BorelSpace S]
  {T : MetricFrame I S 3} {F : QuaternionBundle T}

/-- The integrals of the products with the slice terms in `𝓣` determine the coclosed one-forms at
the connection `a`. -/
def SliceTerm.DetectsAt (𝓣 : Set (SliceTerm F)) (a : S → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop :=
  ∀ b, F.IsConnection b → (∀ y, F.divergence b y + ∑ i, ⁅a y i, b y i⁆ = 0) →
    (∀ S ∈ 𝓣, ∫ y, ⟪S.toFun a y, b y⟫ ∂T.volume = 0) → b = 0

/-- The integrals of the products with the slice terms in `𝓣` determine the coclosed one-forms at
each irreducible connection. -/
def SliceTerm.Detects (𝓣 : Set (SliceTerm F)) : Prop :=
  ∀ a, F.IsConnection a → (∀ ψ, F.IsTest ψ → F.covForm a ψ = 0 → ψ = 0) → SliceTerm.DetectsAt 𝓣 a

end FurtherProofs.Orbifold
