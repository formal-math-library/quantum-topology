import Canon.Lemmas.Links2.Proofs.Skein.GluingEpimorphism
import Canon.Other.Proofs.Lemmas.Skein.Torus.LinearAutomorphism
import Canon.Published2.TorusSkein.ModularAction

/-!
# The modular group and the skein algebra of the torus

The proofs let an integer matrix of determinant one act on the skein algebra of the torus by the
homomorphism `Canon.Skein.Torus.skeinLinearMap`.  The comparison of the two skein algebras of the
torus carries it to the automorphism by which the matrix acts officially.

## Main result

* `Published2.Links.TorusSkein.torusSkeinEquiv_skeinLinearMap`
-/

open Function
open scoped Manifold ContDiff MatrixGroups

namespace Published2.Links.TorusSkein

open GluingEpimorphism Skein Skein.OtherBridge SkeinModule

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **The action of a matrix of determinant one** on the skein algebra of the torus: the map of the
proofs is the official automorphism, for all matrices and all coefficients. -/
theorem torusSkeinEquiv_skeinLinearMap {a b c d : ℤ} (h : a * d - b * c = 1)
    (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A) :
    torusSkeinEquiv R A (Canon.Skein.Torus.skeinLinearMap A h x) =
      TorusSkein.modularAction R A ⟨!![a, b; c, d], (Matrix.det_fin_two_of a b c d).trans h⟩
        (torusSkeinEquiv R A x) := by
  let M : SL(2, ℤ) := ⟨!![a, b; c, d], (Matrix.det_fin_two_of a b c d).trans h⟩
  have hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (fromThickening : Canon.Torus × Canon.openUnitInterval → Canon.Torus × ℝ) :=
    contMDiff_fromThickening
  have hM : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Manifold3.torusAutomorphism M) :=
    Surface.preserves_torusOrientation_linMap (h.symm ▸ one_pos : 0 < a * d - b * c)
  have hl := Canon.Skein.Torus.contMDiff_linearMap (a := a) (b := b) (c := c) (d := d)
  have ho := Canon.Skein.isOrientationPreserving_thicken hl
    (Canon.Skein.Torus.isOrientationPreserving_linearMap h)
  have hi := (Canon.Skein.Torus.linearMap_injective h).prodMap
    (injective_id (α := Canon.openUnitInterval))
  rw [torusSkeinEquiv_apply, torusSkeinEquiv_apply]
  refine (congrArg _ (skeinModuleEquiv_map (o := intervalOrientation) (o' := intervalOrientation)
    finrank_thickTorus finrank_thickTorus (Canon.Skein.contMDiff_thicken hl) hi ho x)).trans ?_
  refine (LinearMap.congr_fun (SkeinModule.map_comp hf fromThickening_injective
    preserves_fromThickening (Canon.Skein.contMDiff_thicken hl) hi
    ((Manifold.Orientation.preserves_toOther_iff intervalOrientation intervalOrientation _).1 ho))
    _).symm.trans ?_
  exact LinearMap.congr_fun (SkeinModule.map_comp
    (contMDiff_prodMap_id (Manifold3.torusAutomorphism M).contMDiff)
    ((Manifold3.torusAutomorphism M).injective.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff (Manifold3.torusAutomorphism M).contMDiff hM) hf
    fromThickening_injective preserves_fromThickening) _

end Published2.Links.TorusSkein
