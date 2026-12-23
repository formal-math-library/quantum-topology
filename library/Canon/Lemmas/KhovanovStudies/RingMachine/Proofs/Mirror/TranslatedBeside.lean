/-
Over a commutative ring: classes at translated pictures.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.TranslatedBeside
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Product.PictureProduct

/-!
# Over a commutative ring: classes at translated pictures

The statements of
`Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.TranslatedBeside`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, unchanged.

## Main definitions and results

* `eval_translatedPicture`: a class at a translated picture is the translated value.
-/

open Knot Set GlFoam FoamCat FloerLinks FloerLinks.Ball
open FurtherProofs.SplitProduct (Beside IsBeside exists_beside diagramSupport_of_isSideBySide
  isMovieMap_translated)
open FurtherProofs.LasagnaAlgebra (shiftPlane shiftPlane_apply translatedLink translatedPicture)
open scoped Manifold

noncomputable section

open Lasagna Lasagna.GlTwo FurtherProofs.LasagnaAlgebra KhovanovStudies.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

variable {N : ℕ} {k : Type} [CommRing k]

/-- A class at a translated picture is the translated value. -/
theorem eval_translatedPicture (hM : Ball.HasLinkMaps N k) {n : ℕ}
    {L : Link (𝓡 3) Lasagna.GlTwo.R3 n} (P : LinkPicture L) (v : ℝ × ℝ) (x : LinkKhR N k L) :
    LinkKhR.eval (translatedPicture P v) x =
      ((shiftPlane v).movedMap N P.target.diagram).homologyMap k (LinkKhR.eval P x) := by
  have e := isKhRMap_linkMap hM (LinkCobordism.cylinder L) x P (translatedPicture P v) _ _
    (isMovieMap_translated (N := N) (k := k) P.target v)
    (isotopicB_trans (LinkCobordism.isotopic_stack_cylinder P.track).symm
      (LinkCobordism.isotopic_cylinder_stack P.track))
  rw [linkMap_cylinder, LinearMap.id_apply] at e
  exact e.symm

end KhovanovStudies.RingMachine

end
