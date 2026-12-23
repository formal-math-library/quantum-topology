/-
Surfaces that are fibres of circle-valued maps are closed oriented manifolds.
-/
import Canon.InstantonFloer.Admissible.FibreSurface
import Canon.Lemmas.Manifold.BoundarylessImmersion
import Canon.Lemmas.Manifold.FibreDuality.Parametrisation

/-!
# Parametrisations of the surfaces in a 3-manifold

Every `InstantonFloer.Admissible.FibreSurface` is the image of a closed oriented surface under a
smooth embedding.

## Main definition

* `InstantonFloer.Admissible.FibreSurface.IsParametrisation`

## Main result

* `InstantonFloer.Admissible.FibreSurface.exists_parametrisation`
-/

open Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible.FibreSurface

universe u

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The map `f` from the oriented surface `S` is a parametrisation of `R`: a smooth embedding with the
image `R` that keeps the orientation.  A vector on which the dual one-form is positive, put before the
image of an oriented basis, gives the orientation of the 3-manifold. -/
structure IsParametrisation (R : FibreSurface I M) (o : Manifold.Orientation I M) {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (oS : Manifold.Orientation (𝓡 2) S) (f : S → M) : Prop where
  /-- The map is a smooth embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 2) I ∞ f
  /-- Its image is the surface. -/
  range_eq : range f = R.carrier
  /-- It keeps the orientation. -/
  frameSign_eq : ∀ (q : S) (u : TangentSpace I (f q)) (w : Fin 2 → TangentSpace (𝓡 2) q),
    0 < R.dualForm (f q) (fun _ => u) →
      Manifold.frameSign (o.toFun (f q)) (fun i =>
        (Fin.cons u fun l => mfderiv (𝓡 2) I f q (w l) : Fin 3 → TangentSpace I (f q))
          (Fin.cast finrank_euclideanSpace_fin i)) =
        Manifold.frameSign (oS.toFun q) fun i => w (Fin.cast finrank_euclideanSpace_fin i)

/-- Every surface has a parametrisation by a closed oriented surface. -/
theorem exists_parametrisation [I.Boundaryless] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation I M) (R : FibreSurface I M) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
      (oS : Manifold.Orientation (𝓡 2) S) (f : S → M), R.IsParametrisation o oS f := by
  obtain ⟨S, h1, h2, h3, h4, h5, oS, j, hj, hi, hd, hr, ho⟩ := Manifold.exists_orientedFibre o
    (k := 2) finrank_euclideanSpace_fin R.2.2.1 R.2.2.2.1 R.2.2.2.2
  exact ⟨S, h1, h2, h3, h4, h5, oS, j,
    Manifold.Boundaryless.isSmoothEmbedding_of_injective_mfderiv (by simp) hj hi hd,
    hr.trans R.2.1.symm, ho⟩

end InstantonFloer.Admissible.FibreSurface
