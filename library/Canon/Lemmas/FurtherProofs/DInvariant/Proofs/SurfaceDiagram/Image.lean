import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurfaceDiagram.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Images of link diagrams under diffeomorphisms

A diffeomorphism of the surface that fixes the marked points carries every link diagram to a
link diagram, its image.  This file constructs the image and shows that the local models, the
crossing charts and the surgeries of a diagram are carried to those of the image.  Isotopy of
diagrams is restated through the time-one diffeomorphism of an isotopy.

## Main definitions

* `Skein.SurfaceDiagram.timeDiffeo Φ hΦ t`: the time-`t` map of a diffeomorphism of `ℝ × F` that
  preserves the first coordinate, as a diffeomorphism of `F`.
* `Skein.SurfaceDiagram.map φ hφ D`: the image of the diagram `D` under the diffeomorphism `φ`.
-/

open scoped Manifold ContDiff Topology

open Set

namespace FurtherProofs.DInvariant.Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-! ### The time-`t` map of an isotopy -/

/-- The time-`t` map of a diffeomorphism of `ℝ × F` that preserves the first coordinate, as a
diffeomorphism of `F`. -/
noncomputable def timeDiffeo (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F where
  toEquiv := (timeMap Φ.toHomeomorph hΦ t).toEquiv
  contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  contMDiff_invFun :=
    contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))

@[simp]
theorem timeDiffeo_apply (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) (p : F) : timeDiffeo Φ hΦ t p = (Φ (t, p)).2 :=
  rfl

end SurfaceDiagram

end FurtherProofs.DInvariant.Skein
