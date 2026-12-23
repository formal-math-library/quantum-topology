/-
Sections over a cylinder with an exponential weight, and borders with compact support.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceSquare

/-!
# Sections with an exponential weight

Sections over a cylinder which grow or decay like an exponential function are realised by square
integrable ones: they are multiplied by `exp (ε t)`.  Borders of sections with compact support in
time do not depend on the weight.

## Main definitions

* `FurtherProofs.Orbifold.AreWeightedPaths`: sections with an exponential weight.
* `FurtherProofs.Orbifold.IsCompactBorder`: borders with compact support.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open MeasureTheory UniformSpace
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The elements of `T₀` are by `p` paths of sections over the slice whose products with `exp (ε t)`
are square integrable, and those of `U₀` have a square integrable derivative.  They are moved in
time by `τ`. -/
structure AreWeightedPaths {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
    (R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 T.cylinder.volume))
    (p : X → ℝ → Completion (SmoothSection F)) (τ : ℝ → X → X) (ε : ℝ) : Prop where
  le : U₀ ≤ T₀
  jetValue_emb (u : U₀) : F.cylinder.jetValue (R.emb u) = R.tgt ⟨u, le u.2⟩
  surjective_emb : Function.Surjective R.emb
  sliceEquiv_tgt (f : T₀) : F.sliceEquiv (R.tgt f) =ᵐ[volume] fun t => Real.exp (ε * t) • p f t
  move_mem {f : X} (c : ℝ) : f ∈ T₀ → τ c f ∈ T₀
  move_mem' {u : X} (c : ℝ) : u ∈ U₀ → τ c u ∈ U₀
  form_mem {q : X → ℝ} (c : ℝ) : q ∈ Q₀ → (fun u => q (τ c u)) ∈ Q₀
  move {f : X} (c : ℝ) : f ∈ T₀ → p (τ c f) =ᵐ[volume] fun t => p f (t - c)

/-- The vectors of the border `b` have compact support in time, and its functions are inner products
with continuous paths of this kind. -/
structure IsCompactBorder (𝒰 𝒯 : Set X) (Q₀ : Set (X → ℝ))
    (p : X → ℝ → Completion (SmoothSection F)) (b : Border X X) : Prop where
  vector_mem (j : Fin b.m) : b.ψ j ∈ 𝒯
  form_mem (k : Fin b.n) : (fun u => b.Q u k) ∈ Q₀
  vector (j : Fin b.m) : ∃ R, ∀ᵐ t, R < |t| → p (b.ψ j) t = 0
  form (k : Fin b.n) : ∃ η : ℝ → Completion (SmoothSection F), Continuous η ∧
    HasCompactSupport η ∧ ∀ u ∈ 𝒰, b.Q u k = ∫ t, ⟪η t, p u t⟫

end FurtherProofs.Orbifold
