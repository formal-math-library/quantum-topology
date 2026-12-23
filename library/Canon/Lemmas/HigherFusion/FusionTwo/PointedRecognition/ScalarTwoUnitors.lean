/-
2-unitors of graded 2-vector spaces with given coefficients.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Coefficients

/-!
# Scalar 2-unitors

Functions of two degrees rescale the three 2-unitors of graded 2-vector spaces. With a
pentagonator of a function `ω` of four degrees, the two prism axioms are equations between them.

## Main definitions and results

* `HigherFusion.GradedTwoVect.scalarTwoUnitors`: the rescaled 2-unitors.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- The 2-unitors with coefficients given by three functions of two degrees. -/
def scalarTwoUnitors (l m r : G → G → kˣ) : TwoUnitors (tensorUnit k G) where
  lambda A B := monoIso (lambdaEquiv A B) (fun p => l (A.deg p.1.2) (B.deg p.2))
    (lambdaEquiv_src A B) (lambdaEquiv_tgt A B)
  lambda_naturality {A B A' B'} f g := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      lNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    refine monoHom_congr (fun _ => rfl) (fun p => ?_)
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    exact congrArg Units.val (congrArg₂ l
      ((congrArg (fun z => A'.deg z.1.2) p.meet.symm).trans (deg_eq f p.fst.1.2))
      ((congrArg (fun z => B'.deg z.2) p.meet.symm).trans (deg_eq g p.fst.2)))
  mu A B := monoIso (muEquiv A B) (fun p => m (A.deg p.1.1) (B.deg p.2))
    (muEquiv_src A B) (muEquiv_tgt A B)
  mu_naturality {A B A' B'} f g := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      lNat_eq, rNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    refine monoHom_congr (fun _ => rfl) (fun p => ?_)
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    exact congrArg Units.val (congrArg₂ m
      ((congrArg (fun z => A'.deg z.1.1) p.meet.symm).trans (deg_eq f p.fst.1.1))
      ((congrArg (fun z => B'.deg z.2) p.meet.symm).trans (deg_eq g p.fst.2)))
  rho A B := monoIso (rhoEquiv A B) (fun p => r (A.deg p.1.1) (B.deg p.1.2))
    (rhoEquiv_src A B) (rhoEquiv_tgt A B)
  rho_naturality {A B A' B'} f g := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      rNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    refine monoHom_congr (fun _ => rfl) (fun p => ?_)
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    exact congrArg Units.val (congrArg₂ r
      ((congrArg (fun z => A'.deg z.1.1) p.meet.symm).trans (deg_eq f p.fst.1.1))
      ((congrArg (fun z => B'.deg z.1.2) p.meet.symm).trans (deg_eq g p.fst.1.2)))

end HigherFusion.GradedTwoVect

end
