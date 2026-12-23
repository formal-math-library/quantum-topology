import Canon.HigherFusion.Ribbon.Functors
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Values of ribbon functors at objects

## Main results

* `HigherFusion.RotatedPictureExtension.evalFunctors_value`: a strict ribbon functor `F` has the
  value `F a` at an object `a`, and a ribbon functor followed by a strict one `G` has the value of
  `G` at the value of the first.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion.RotatedPictureExtension

/-- **Evaluation of ribbon functors is the value at the object.**  At an object `a` of `C` a strict
ribbon functor `F` has the value `F a`, and any ribbon functor `φ` followed by a strict one `G` has
the value `G (φ a)`. -/
theorem evalFunctors_value {C D E : RotatedPictureExtension} (a : C.objects _⦋0⦌) :
    (∀ F : C.G ⟶ D.G, (C.evalFunctors D a).app (op ⦋0⦌) (coherentNat.ofNatTrans F) =
      (F.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌) a) ∧
    ∀ (φ : (C.functors D) _⦋0⦌) (G : D.G ⟶ E.G),
      (C.evalFunctors E a).app (op ⦋0⦌) ((coherentNat.postcomp C.G G).app (op ⦋0⦌) φ) =
        (G.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌)
          ((C.evalFunctors D a).app (op ⦋0⦌) φ) :=
  ⟨fun F => coherentNat.evalAt_ofNatTrans F _ a, fun φ G =>
    congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.postcomp_evalAt G _ a)⟩

end HigherFusion.RotatedPictureExtension
