/-
The bangles, bands and bracelets of smooth laminations and the official ones.
-/
import Canon.Bridge.Proofs.MarkedSkein.ClassicalHom
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Bridge.Proofs.MullerSkein.Bracelet.WeightedImage
import Canon.MarkedSurface.Lamination

/-!
# Bangles, bands and bracelets in the classical skein algebra

The proofs build the classical skein algebra of a marked surface from smooth diagrams, and
officially it is built from the sets of points of diagrams.  Sending a smooth diagram to its points
gives a homomorphism of the algebras, and it sends the bangle, the band and the bracelet of an
integer lamination of the proofs to the official ones of the curves of the lamination.

## Main definitions and results

* `Published2.Links.MarkedSurface.skeinHom`: the homomorphism of the skein algebras;
* `Published2.Links.MarkedSurface.skeinHom_band`: it sends bands to bands;
* `Published2.Links.MarkedSurface.skeinHom_bangle`, `skeinHom_bracelet`: likewise for the others.
-/

noncomputable section

open Canon.MarkedSurface (ClassicalSkeinAlgebra CurveDiagram IntegerLamination)
open MarkedSurface (SkeinAlgebra)
open Polynomial

namespace Published2.Links.MarkedSurface

/-- The homomorphism from the skein algebra of smooth diagrams to the official one, which sends the
class of a diagram to the class of its points. -/
def skeinHom (S : Canon.MarkedSurface) :
    ClassicalSkeinAlgebra S →+* SkeinAlgebra (S.marked : Set S.carrier) :=
  (Canon.MarkedSurface.exists_classicalHom S (fun _ _ h => h.ambientIsotopic) (Homeomorph.refl _)
    (Set.image_id _)).choose

variable {S : Canon.MarkedSurface}

/-- The class of a diagram goes to the class of its points. -/
@[simp]
theorem skeinHom_mk (D : CurveDiagram S) :
    skeinHom S (ClassicalSkeinAlgebra.mk D) = SkeinAlgebra.mk _ D.image :=
  ((Canon.MarkedSurface.exists_classicalHom S (fun _ _ h => h.ambientIsotopic) (Homeomorph.refl _)
    (Set.image_id _)).choose_spec D).trans (congrArg _ (Set.image_id _))

/-- There is only one homomorphism with these values. -/
theorem eq_skeinHom {Φ : ClassicalSkeinAlgebra S →+* SkeinAlgebra (S.marked : Set S.carrier)}
    (h : ∀ D, Φ (ClassicalSkeinAlgebra.mk D) = SkeinAlgebra.mk _ D.image) : Φ = skeinHom S :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (DFunLike.congr_fun (RingHom.ext_int
    ((Φ.comp _).comp MvPolynomial.C) (((skeinHom S).comp _).comp MvPolynomial.C)))
      fun D => (h D).trans (skeinHom_mk D).symm)

open Classical in
/-- The products over the curves of a lamination are the same. -/
theorem skeinHom_classicalProduct (p : ℕ → ℤ[X]) (μ : IntegerLamination S) :
    skeinHom S (μ.classicalProduct p) = μ.weightedImage.prod fun C a =>
      if C ∩ S.marked = ∅ then aeval (SkeinAlgebra.mk (S.marked : Set S.carrier) C) (p a)
      else SkeinAlgebra.mk (S.marked : Set S.carrier) C ^ a := by
  rw [Finsupp.prod, μ.support_weightedImage, Finset.prod_image μ.component_injective.injOn,
    IntegerLamination.classicalProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hev : ∀ q : ℤ[X], skeinHom S (aeval (ClassicalSkeinAlgebra.mk (μ.single i)) q) =
      aeval (SkeinAlgebra.mk (S.marked : Set S.carrier) (μ.component i)) q := fun q => by
    rw [← μ.single_image i, ← skeinHom_mk]
    exact (aeval_algHom_apply (skeinHom S).toIntAlgHom _ q).symm
  rw [hev, μ.weightedImage_component]
  have := μ.component_inter_marked_eq_empty_iff i
  cases hi : μ.isArc i
  · rw [cond_false, if_pos (this.2 hi)]
  · rw [cond_true, if_neg fun e => Bool.noConfusion (hi.symm.trans (this.1 e)), map_pow, aeval_X]

/-- **The bands agree**: the homomorphism of the skein algebras sends the band of an integer
lamination of the proofs to the official band of its curves. -/
theorem skeinHom_band (μ : IntegerLamination S) :
    skeinHom S μ.band = MarkedSurface.band (S.marked : Set S.carrier) μ.weightedImage := by
  rw [IntegerLamination.band, skeinHom_classicalProduct]
  rfl

/-- The homomorphism of the skein algebras sends bracelets to bracelets. -/
theorem skeinHom_bracelet (μ : IntegerLamination S) :
    skeinHom S μ.bracelet = MarkedSurface.bracelet (S.marked : Set S.carrier) μ.weightedImage := by
  rw [IntegerLamination.bracelet, skeinHom_classicalProduct]
  rfl

/-- The homomorphism of the skein algebras sends bangles to bangles. -/
theorem skeinHom_bangle (μ : IntegerLamination S) :
    skeinHom S μ.bangle = MarkedSurface.bangle (S.marked : Set S.carrier) μ.weightedImage := by
  rw [IntegerLamination.bangle, skeinHom_classicalProduct]
  simp [MarkedSurface.bangle]

end Published2.Links.MarkedSurface

end
