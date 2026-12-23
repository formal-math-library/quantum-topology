/-
The operators of closed oriented surfaces on instanton homology.
-/
import Canon.Lemmas.InstantonFloer.Admissible.EmbeddedSurface
import Canon.Lemmas.InstantonFloer.Admissible.OperatorLaws
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves

/-!
# The operators of closed oriented surfaces

The operator `InstantonFloer.Admissible.OrientationData.mu` is defined for a surface with a map to
the circle of which it is a regular fibre.  Every closed oriented surface in the 3-manifold has such
maps, and all of them give the same operator.

## Main results

* `InstantonFloer.Admissible.OrientationData.mu_eq_of_isParametrisation`
* `InstantonFloer.Admissible.OrientationData.existsUnique_mu`
-/

open scoped Manifold ContDiff
open Module FurtherProofs.InstantonKnot

noncomputable section

namespace InstantonFloer.Admissible.OrientationData

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w} (d : OrientationData a)
  {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {f : S → M}

/-- **The operator of a surface** does not depend on the map to the circle of which it is a
regular fibre. -/
theorem mu_eq_of_isParametrisation {R R' : FibreSurface (𝓡 3) M} (h : R.IsParametrisation o oS f)
    (h' : R'.IsParametrisation o oS f) : d.mu R = d.mu R' := by
  obtain ⟨-, σ, ρ, -, hi, η, d', τ, ho, hc⟩ :=
    (d.slice (Closed.nonempty_orientedFrame_of_compactSpace o)).exists_isOfficial
  exact (ho.isAdditive_mu hc hi).eq_of_sameClassOn ⟨R'.2.2.1, R'.2.2.2.1⟩ ⟨R.2.2.1, R.2.2.2.1⟩
    (h'.sameClassOn h)

/-- **Every closed oriented surface `f : S → M` has exactly one operator `μ(S)`** on the instanton
homology of `M`: it is a regular fibre of a map to the circle, and all such maps give one
operator. -/
theorem existsUnique_mu (oS : Manifold.Orientation (𝓡 2) S)
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃! T : End ℂ d.homology, ∃ R : FibreSurface (𝓡 3) M,
      R.IsParametrisation o oS f ∧ d.mu R = T := by
  obtain ⟨R, hR⟩ := FibreSurface.exists_isParametrisation o oS hf
  refine ⟨_, ⟨R, hR, rfl⟩, ?_⟩
  rintro _ ⟨R', hR', rfl⟩
  exact d.mu_eq_of_isParametrisation hR' hR

end InstantonFloer.Admissible.OrientationData

end
