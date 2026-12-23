/-
The orientations and the second homology of the product of two 2-spheres, for skein modules.
-/
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.SphereNeg
import Canon.Lemmas.TopManifold.SphereProductHomology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orientations and homology of `S² × S²`

The product of two spheres has two orientations, exchanged by a reflection of the first factor,
so its skein lasagna modules for the two orientations are isomorphic; its second homology is
`ℤ²`.

## Main results

* `Lasagna.SphereSquare.subsingleton_skeinModule_orientation`: from one orientation to all.
* `Lasagna.SphereSquare.nonempty_homology_linearEquiv`: `H₂(S² × S²; ℤ) ≅ ℤ²`.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna.SphereSquare

/-- The second integral homology of `S² × S²` is free of rank two. -/
theorem nonempty_homology_linearEquiv :
    Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      ≃ₗ[ℤ] (Fin 2 → ℤ)) := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨northPole⟩
  obtain ⟨b, -, -⟩ := SingularHomology.SphereProduct.exists_basis
    (Classical.arbitrary (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  exact ⟨b.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ (finSumFinEquiv (m := 1) (n := 1)).symm)⟩

/-- If the skein lasagna module of `S² × S²` for the product orientation is zero, it is zero for
every orientation. -/
theorem subsingleton_skeinModule_orientation {R : Type} [CommRing R] {A : Theory.{0} R 2}
    (h : Subsingleton (SkeinModule A productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))))
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Subsingleton (SkeinModule A o (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  rcases Manifold.Orientation.eq_or_eq_neg o productOrientation with rfl | rfl
  · exact h
  obtain ⟨φ, hφ⟩ := Manifold.Orientation.diffeomorphic_neg_sphere (n := 2) two_pos
    (Manifold.sphereOrientation 2)
  let f := φ.prodCongr (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
  have hf : productOrientation.Preserves (-productOrientation) f := by
    rw [productOrientation, ← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.Preserves.prodMap hφ
      (Manifold.Orientation.preserves_diffeomorph_refl _) (φ.mdifferentiable (by simp))
      mdifferentiable_id
  have hbd : (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).IsMappedTo
      f (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    ⟨Set.image_empty _, Set.image_empty _⟩
  obtain ⟨Φ, -, -⟩ := SkeinModule.exists_linearEquiv_push (A := A) f hf hbd
  exact Φ.symm.toEquiv.subsingleton

end Lasagna.SphereSquare

end
