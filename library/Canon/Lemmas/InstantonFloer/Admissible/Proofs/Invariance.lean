/-
The homology of instantons does not depend on the data.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherNotions.InstantonFloer.Invariance

/-!
# Instanton homology is well defined

A closed oriented three-manifold has an oriented frame, so the results of
`Canon.Lemmas.FurtherNotions.InstantonFloer.Invariance` hold without one being given.

* `InstantonFloer.Admissible.OrientationData.differential_comp_self`: the differential squares to
  zero.
* `InstantonFloer.Admissible.OrientationData.exists_linearEquiv_homology`: any two choices of data
  have isomorphic homology.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible.OrientationData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a b : FloerData o w}

/-- **The differential of the instanton complex squares to zero.** -/
theorem differential_comp_self (d : OrientationData a) : d.differential ∘ₗ d.differential = 0 := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨e⟩ := Closed.nonempty_orientedFrame_of_compactSpace o
  exact d.differential_comp_differential e

/-- **Instanton homology does not depend on the data**: any two choices of a metric, perturbations
and orientations have isomorphic homology, with the same even and odd part. -/
theorem exists_linearEquiv_homology (d : OrientationData a) (d' : OrientationData b) :
    ∃ L : d.homology ≃ₗ[ℂ] d'.homology, ∀ p x, L x ∈ d'.parityPart p ↔ x ∈ d.parityPart p := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨e⟩ := Closed.nonempty_orientedFrame_of_compactSpace o
  exact exists_equiv_homology d d' e

end InstantonFloer.Admissible.OrientationData

end
