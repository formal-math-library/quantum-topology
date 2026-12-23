import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDotLifts

/-!
# The unit isotopy at a marked point

In the proof about factorization homology of a surface with a marked point, a disc attaches to the
plane marked at the origin, and attaching no disc is joined to the identity by an isotopy. The
official unit isotopy joins the identity of a surface with a collar to the morphism that attaches
no disc along the collar. Forgetting the mark, the isotopy of the proof is the official one of the
plane, with the identity as its collar, run backwards; and it is the only isotopy of embeddings of
the marked plane of which this is true.

## Main results

* `Published2.Links.FactorizationHomology.forgetFam_dotUnitPath_symm`
* `Published2.Links.FactorizationHomology.eq_dotUnitPath_symm`
-/

universe w

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology _root_.FactorizationHomology.Bridge Surface IncreasingMap
  MarkedPointSurface Mkd2Op

/-- A push of the marked plane lies over the push of the plane along its identity collar. -/
private theorem forgetFam_endHom {β : IncreasingMap} (hβ : β 0 = 0) (hf : β.FixesNonpos) :
    forgetFam.map (endHom.{w} β hβ).1 =
      Mfld2Op.pushHom₁ (𝟙 (Surface.plane.{w + 1} false)) isProperAtEnd_id β hf :=
  eq_of_heq <| heq_forgetFam_map (fun _ => rfl) (fun _ => rfl) (fun _ : Fin 1 => (0 : Fin 1))
    (fun _ => stripEnd β hβ) _ (fun _ => heq_of_eq (push_id_collar β hf).symm) _ (fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl) _ fun _ => rfl

/-- **The unit isotopy of the proof is the official one run backwards.** At every time, forgetting
the mark of the plane takes the embedding of the reversed isotopy of the proof to the embedding of
the official unit isotopy of the plane, attached to along its identity collar. -/
theorem forgetFam_dotUnitPath_symm (t : I) :
    forgetFam.map (dotUnitPath.{w}.symm t).1 =
      Mfld2Op.attachUnitPath (𝟙 (Surface.plane.{w + 1} false)) isProperAtEnd_id t :=
  (forgetFam_endHom _ (fixesNonpos_squeeze.mix fixesNonpos_id _)).trans
    (Mfld2Op.pushHom₁_congr _ _ (mix_symm t _ _) _ (fixesNonpos_id.mix fixesNonpos_squeeze t))

/-- The reversed isotopy of the proof is the only path of embeddings of the marked plane in itself
that becomes the official unit isotopy of the plane when the mark is forgotten. -/
theorem eq_dotUnitPath_symm {f g : markedOne markedPlane.{w + 1} ⟶ markedOne markedPlane}
    (γ : Path f g) (hγ : ∀ t, forgetFam.map (γ t).1 =
      Mfld2Op.attachUnitPath (𝟙 (Surface.plane.{w + 1} false)) isProperAtEnd_id t) (t : I) :
    γ t = dotUnitPath.{w}.symm t :=
  FamClass.wide_ext (injective_famFunctor_map _ _
    ((hγ t).trans (forgetFam_dotUnitPath_symm t).symm))

end Published2.Links.FactorizationHomology

end
