/-
Orientations of the linearised equations give signs to the solutions with all conditions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Fields

/-!
# The signs of solutions

## Main results

* `FurtherProofs.Orbifold.Problem.Signs.isSign`: the signs of solutions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (corner_bordered)

open FurtherProofs.InstantonKnot (isInvertible_bordered)

open PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] {P : Problem 𝒯 Λ Φ} {Q : Problem 𝒯 Λ Ψ}
  {K : Set (Λ × (M → V))}

/-- The linearised problem without the last condition. -/
theorem Problem.IsLinearization.of_level {u : Λ → (M → V) → ℝ} {a : ℝ} {z : Λ × (M → V)}
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ × ℝ} (h : (P.level u a).IsLinearization z L) :
    P.IsLinearization z
      ((ContinuousLinearMap.id ℝ (Lp D 2 T.volume)).prodMap (.fst ℝ Φ ℝ) ∘L L) := fun l J w hJ =>
  ⟨(h l J w hJ).1, (h l J w hJ).2.fst⟩

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]

/-- **The signs of the solutions** of a problem `Q` with the same equation as `P` and any
conditions. -/
theorem Problem.Signs.isSign (o : P.Signs K) {S : Type*} [PseudoEMetricSpace S]
    {f : S → T.FieldSpace K} (hf : Continuous f)
    (hQ : ∀ {y L}, Q.IsLinearization (f y).1 L →
      .fst ℝ _ Ψ ∘L L ∘L .inr ℝ Λ _ = P.fieldOperator (f y).1) :
    Q.IsSign (fun y => (f y).1) o.sgn := by
  have hsgn (y : S) (A : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ) :
      o.sgn (f y).1 A = o.signOf (f y) A := dif_pos (f y).2
  have hD {y : S} {L A : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ}
      (hL : Q.IsLinearization (f y).1 L) (hA : ∀ x, (A x).1 = (L x).1) :
      .fst ℝ _ Ψ ∘L A ∘L .inr ℝ Λ _ = P.fieldOperator (f y).1 := by
    rw [← hQ hL]
    exact ContinuousLinearMap.ext fun x => hA (0, x)
  refine ⟨fun {y L A} hL hi hA => ?_, fun {y L A B} hL hA hB h h' => ?_, fun {z L A} hL hi hA => ?_⟩
  · rw [hsgn]
    exact o.sign_eq_one_or ((corner_bordered A).trans (hD hL hA)) (isInvertible_bordered hi)
  · rw [hsgn, hsgn]
    exact o.signOf_eq_mul_relSign (hD hL h) hA hB fun x => (h' x).trans (h x).symm
  · have h1 := o.eventually_signOf_eq (hD hL hA) hi
    have h2 : Tendsto (fun p : S × (Λ × 𝒯.bundle.jets) × (Λ × 𝒯.bundle.jets →L[ℝ]
        Lp D 2 T.volume × Ψ) => (f p.1, p.2.2)) (𝓝 (z, 0, A)) (𝓝 (f z, A)) :=
      ((hf.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).continuousAt
    filter_upwards [h2.eventually h1] with p hp _ L' hL' hp'
    rw [hsgn, hsgn]
    exact hp (hD hL' hp')

end FurtherProofs.Orbifold
