/-
Borders of forms over a four-orbifold which are bounded in time, for all weights.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Bounded borders

An elliptic operator over a four-orbifold with ends acts on the forms which have an exponential
weight.  The borders which are used for all weights are made of forms which vanish far out on the
ends.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsBoundedFunction`: functions bounded in time.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBoundedBorder`: borders which are bounded in time.
-/

open scoped RealInnerProductSpace
open MeasureTheory
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} (F : QuaternionBundle T) (τ : M → ℝ) {X : Type*} [AddCommGroup X]
  [Module ℝ X] {U' T' : ℝ → Submodule ℝ X} {Q₀ : Set (X → ℝ)}

/-- The function `q` is the inner product with a form which vanishes for large values of `τ`.  In
the spaces with the weight `exp (ε τ)` forms are multiplied by this function. -/
def IsBoundedFunction (R : ∀ ε, Realisation (U' ε) (T' ε) Q₀ F.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 T.volume)) (q : X → ℝ) : Prop :=
  ∃ (η : Lp (ImaginaryForm 4) 2 T.volume) (a : ℝ), (∀ᵐ x ∂T.volume, a < |τ x| → η x = 0) ∧
    ∀ ε, ∀ u : U' ε, q u =
      ∫ x, ⟪Real.exp (-(ε * τ x)) • η x, F.imaginaryForms.jetValue ((R ε).emb u) x⟫ ∂T.volume

/-- The vectors of the border `b` are forms which vanish for large values of `τ`, and its functions
are inner products with such forms. -/
structure IsBoundedBorder (R : ∀ ε, Realisation (U' ε) (T' ε) Q₀ F.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 T.volume)) (b : SingularInstanton.Border X X) : Prop where
  vector_mem (ε : ℝ) (j : Fin b.m) : b.ψ j ∈ T' ε
  form_mem (k : Fin b.n) : (fun u => b.Q u k) ∈ Q₀
  vector (j : Fin b.m) : ∃ (g : Lp (ImaginaryForm 4) 2 T.volume) (a : ℝ),
    (∀ᵐ x ∂T.volume, a < |τ x| → g x = 0) ∧ ∀ ε, (R ε).tgt ⟨b.ψ j, vector_mem ε j⟩ =ᵐ[T.volume]
      fun x => Real.exp (ε * τ x) • g x
  form (k : Fin b.n) : F.IsBoundedFunction τ R fun u => b.Q u k

end FurtherProofs.Orbifold.QuaternionBundle
