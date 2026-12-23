/-
One handle more.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Punctured
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Transitive

/-!
# The handle step

A handle step carries the extension property and the transitivity on non-separating spheres from
`j'` to `j`: from the three-sphere, and from a manifold with transitive spheres when some
extending diffeomorphism takes the sphere of the step to a sphere jointly non-separating with it.

## Main results

* `HandleCalculus.HandleStep.extends_of_punctured`
* `HandleCalculus.HandleStep.extends_of_transitive`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M]
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] [T2Space W'] [CompactSpace W']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
  [CompactSpace M'] [PreconnectedSpace M'] [Nonempty M']
  {j : M → W} {j' : M' → W'}

namespace HandleStep

variable (D : HandleStep j j')

include D in
/-- **The first handle.** -/
theorem extends_of_punctured (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j')
    (oM : Canon.ManifoldOrientation (𝓡 3) M) (oM' : Canon.ManifoldOrientation (𝓡 3) M')
    (hext : ∀ φ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', Extends j' φ)
    (hpunct : ∀ p : M', ∃ ι : E3 → M', IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ Injective ι ∧
      range ι = {p}ᶜ) :
    (∀ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Extends j φ) ∧ IsSphereTransitive oM :=
  have horbit := fun c => D.mem_orbit_of_punctured hj hj' oM oM' hpunct (cX := c)
  ⟨D.extends_all hj hj' hext horbit, D.isSphereTransitive oM horbit⟩

include D in
/-- **A further handle.** -/
theorem extends_of_transitive (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j')
    (oM : Canon.ManifoldOrientation (𝓡 3) M) (oM' : Canon.ManifoldOrientation (𝓡 3) M')
    (hext : ∀ φ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', Extends j' φ) (htrans : IsSphereTransitive oM')
    {Q : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hQ : Extends j Q) (hQd : Disjoint (Q '' core D.c) (core D.c))
    (hQc : IsPreconnected (core D.c ∪ Q '' core D.c)ᶜ) :
    (∀ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Extends j φ) ∧ IsSphereTransitive oM :=
  have horbit := fun c => D.mem_orbit_of_transitive hj hj' oM oM' hext htrans hQ hQd hQc (cX := c)
  ⟨D.extends_all hj hj' hext horbit, D.isSphereTransitive oM horbit⟩

end HandleStep

end HandleCalculus
