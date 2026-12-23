/-
Isomorphisms of marked surfaces act in the same way in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Lamination
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Naturality
import Canon.Published2.MarkedSurface.SkeinEquiv

/-!
# The action of the isomorphisms of marked surfaces

An isomorphism of marked surfaces acts on the integer laminations and on the classical skein
algebras of the proofs, which consist of smooth curves, and on the official ones, which consist of
sets of points.  The actions correspond to each other.

## Main results

* `Published2.Links.MarkedSurface.laminationMap_weightedImage`: integer laminations.
* `Published2.Links.MarkedSurface.skeinHom_map`: the induced homomorphism of skein algebras.
* `Published2.Links.MarkedSurface.skeinHom_mapEquiv`: the induced isomorphism.
-/

open Canon.MarkedSurface (ClassicalSkeinAlgebra CurveDiagram IntegerLamination Iso)
open MarkedSurface (integerLaminations)
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

variable {S T : Canon.MarkedSurface}

/-- The homeomorphism below an isomorphism carries the marked points onto the marked points. -/
theorem image_toHomeomorph (e : Iso S T) :
    e.toDiffeomorph.toHomeomorph '' (S.marked : Set S.carrier) = T.marked :=
  e.image_marked

/-- The curves of the image of a lamination are the images of its curves, with the same weights. -/
theorem weightedImage_map (μ : IntegerLamination S) (e : Iso S T) :
    (μ.map e).weightedImage = μ.weightedImage.mapDomain (e.toDiffeomorph '' ·) := by
  rw [IntegerLamination.weightedImage, IntegerLamination.weightedImage,
    Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.mapDomain_single]
    exact congrArg (Finsupp.single · _) (CurveDiagram.component_map (D := μ.toCurveDiagram) i)

/-- The image of an integer lamination in the sense of the proofs is the official one: whenever the
curves of a lamination form an official integer lamination, its official image consists of the
curves of its image. -/
theorem laminationMap_weightedImage (μ : IntegerLamination S) (e : Iso S T)
    (h : μ.weightedImage ∈ integerLaminations (S.marked : Set S.carrier)) :
    (Published2.MarkedSurface.laminationMap e.toDiffeomorph.toHomeomorph (image_toHomeomorph e)
      ⟨μ.weightedImage, h⟩ : Set T.carrier →₀ ℕ) = (μ.map e).weightedImage :=
  (weightedImage_map μ e).symm

/-- The isomorphism of skein algebras that an isomorphism of marked surfaces induces in the proofs
corresponds to the official one. -/
theorem skeinHom_mapEquiv (e : Iso S T) (x : ClassicalSkeinAlgebra S) :
    skeinHom T (ClassicalSkeinAlgebra.mapEquiv e x) =
      Published2.MarkedSurface.skeinEquiv e.toDiffeomorph.toHomeomorph (image_toHomeomorph e)
        (skeinHom S x) := by
  refine DFunLike.congr_fun (ClassicalSkeinAlgebra.algHom_ext
    (φ := (skeinHom T).toIntAlgHom.comp (ClassicalSkeinAlgebra.map e))
    (ψ := (Published2.MarkedSurface.isoHom _ (image_toHomeomorph e)).comp
      (skeinHom S).toIntAlgHom) fun D => ?_) x
  show skeinHom T (ClassicalSkeinAlgebra.map e _) =
    Published2.MarkedSurface.isoHom _ (image_toHomeomorph e) (skeinHom S _)
  rw [ClassicalSkeinAlgebra.map_mk, skeinHom_mk, skeinHom_mk, Published2.MarkedSurface.isoHom_mk,
    CurveDiagram.image_map]
  rfl

/-- The homomorphism of skein algebras that an isomorphism of marked surfaces induces in the proofs
corresponds to the official one of the embedding. -/
theorem skeinHom_map [SecondCountableTopology T.carrier]
    (hT : _root_.MarkedSurface.IsMarkedSurface (𝓡∂ 2) T.carrier (T.marked : Set T.carrier))
    (e : Iso S T) (x : ClassicalSkeinAlgebra S) :
    skeinHom T (ClassicalSkeinAlgebra.map e x) =
      Published2.MarkedSurface.skeinMap hT e.toDiffeomorph.toHomeomorph.isEmbedding
        (by rw [← image_toHomeomorph e, Set.preimage_image_eq _ (Homeomorph.injective _)])
        (by simp) (skeinHom S x) :=
  (skeinHom_mapEquiv e x).trans
    (DFunLike.congr_fun (Published2.MarkedSurface.isoHom_eq_skeinMap hT _ (image_toHomeomorph e)) _)

end Published2.Links.MarkedSurface
