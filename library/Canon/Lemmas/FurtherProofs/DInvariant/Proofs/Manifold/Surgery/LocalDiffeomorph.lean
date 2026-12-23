import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Orientation

/-!
# Orientation-preserving maps as local diffeomorphisms

A map of manifolds which is smooth near an interior point and preserves orientation there has a
bijective differential at it, so that it is a local diffeomorphism at it.
-/

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- A map that is smooth near an interior point and preserves orientation at it is a local
diffeomorphism there. -/
theorem Orientation.PreservesAt.isLocalDiffeomorphAt {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : M → M'} {x : M} (h : o.PreservesAt o' f x)
    (hx : I.IsInteriorPoint x) (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I I' ∞ f y) :
    IsLocalDiffeomorphAt I I' ∞ f x := by
  obtain ⟨A, hA, -⟩ := h
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx hf ?_
  rw [show (⇑(mfderiv I I' f x)) = A from funext fun v => (hA v).symm]
  exact A.bijective

end FurtherProofs.DInvariant.Manifold
