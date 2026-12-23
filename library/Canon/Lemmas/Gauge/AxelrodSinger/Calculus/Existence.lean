/-
Existence and uniqueness of the derivative of a form with values in an adjoint bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Forms
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection

/-!
# The derivative of a smooth form exists and is unique

Parallel sections pass through every point of the bundle, so a derivative in the sense of
`Gauge.IsTwistedDeriv` is determined at every point.

## Main results

* `Gauge.AxelrodSinger.eq_twistedDeriv`: uniqueness.
-/

open MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {k : ℕ} {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
  {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}

/-- Any derivative of a smooth form is the twisted derivative. -/
theorem eq_twistedDeriv (hη : IsAdjointForm Θ η) (h : IsTwistedDeriv Θ η ζ) :
    ζ = twistedDeriv Θ η := funext fun p => by
  obtain ⟨U, s, -, hx, hs, hp⟩ := exists_isParallelSection Θ p isOpen_univ (mem_univ _)
  rw [← hp, h U s hs _ hx, twistedDeriv_apply hη hs hx]

/-- Any derivative of a smooth form is a smooth form. -/
theorem isAdjointForm_of_isTwistedDeriv (hη : IsAdjointForm Θ η) (h : IsTwistedDeriv Θ η ζ) :
    IsAdjointForm Θ ζ :=
  eq_twistedDeriv hη h ▸ isAdjointForm_twistedDeriv hη

end Gauge.AxelrodSinger

end
