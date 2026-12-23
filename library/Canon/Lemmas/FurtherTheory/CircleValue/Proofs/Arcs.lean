/-
The values of a framed theory at the two arcs of the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PartTheory
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SplitRetractClass
import Canon.Lemmas.FurtherTheory.CircleValue.Proofs.Insertion
import Canon.Lemmas.FurtherTheory.CircleValue.Proofs.WhiskerEnd

/-!
# The arcs of the bounding circle

A framed theory takes adjoint 1-morphisms at the two arcs of the bounding circle, and the 1-morphism
at the circle is their composite.

* `FurtherTheory.exists_arcs_theory`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord HigherFusion TensorCat
open HigherFusion.PairingSpan BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherTheory

set_option maxHeartbeats 400000 in
-- elaboration unfolds the levels of the mapping objects
/-- Near the values of a theory at the two arcs of the bounding circle are adjoint 1-morphisms with
a witness of their composite over the value at the circle and a unit at which insertion is an
equivalence. -/
theorem exists_arcs_theory {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) (Z : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj) :
    ∃ (T : (D.obj (2 : ℕ)).Obj) (O : (D.obj (0 : ℕ)).Obj)
      (c : ((D.obj (1 : ℕ)).homSpace (unitObj O) (foldObj T)).Obj)
      (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
      (w : ((D.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).Obj)
      (τ : (arrowSpan (n := 0) (hD.2 (1 : ℕ)) (unitObj O) (foldObj T) (unitObj O)).Point c a w)
      (η : hoCat (((D.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).homSpace
        ((D.obj (1 : ℕ)).idHom (unitObj O)) w)),
      CobordismLow.DimensionOne.IsUniversalArrow (LevelTheory.baseTheory D)
          (LevelTheory.baseHom T O a) ∧
        CobordismLow.IsDualizable (LevelTheory.isSymmetricMonoidalComplete_baseTheory D hD).1
          ((hoCat.map ((LevelTheory.baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
            (hoCat.mk (LevelTheory.baseObj (D.obj (2 : ℕ)) T))).as ∧
        IsEquivalentObj (D.obj (1 : ℕ)) (secondPart T)
          ((PBordFrGamma.evalPoint 3 D).app (op ⦋0⦌) Z) ∧
        SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) (foldObj T) (unitObj O)) a) =
          SSet.π₀.mk ((symmMonoidalFun.evalAt D (op _) Arm.mirrorArcCell).app (op ⦋0⦌) Z) ∧
        SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) (unitObj O) (unitObj O)) w) =
          SSet.π₀.mk ((symmMonoidalFun.evalAt D (op _) boundingCircle).app (op ⦋0⦌) Z) ∧
        IsUnitArrow (n := 0) (hD.2 (1 : ℕ)) τ η ∧
        (insertion (n := 0) (hD.2 (1 : ℕ)) τ η).IsEquivalence := by
  refine (Arm.exists_universalArrow_theory hD Z).elim fun T q => q.elim fun O q =>
    q.elim fun a₀ h₀ => ?_
  refine (Arm.exists_adjunction_boundingCircle hD Z a₀ h₀.2.2.2).elim fun c₀ q =>
    q.elim fun w₀ h₁ => ?_
  refine h₁.1.elim fun c₁ q => q.elim fun a₁ h₂ => h₂.2.2.elim fun A => ?_
  refine (exists_insertion (n := 0) (hD.2 (1 : ℕ)) A).elim fun c q => q.elim fun a q =>
    q.elim fun w q => q.elim fun τ q => q.elim fun η h₃ => h₃.1.elim fun ic => h₃.2.1.elim
      fun ia => ?_
  refine (nonempty_iso_of_homMk_eq (n := 1) (hD.2 (1 : ℕ)) h₂.2.1).elim fun ia' => ?_
  refine (nonempty_iso_composite (n := 0) (hD.2 (1 : ℕ)) τ ic ia
    ((congrArg₂ (· ≫ ·) h₂.1 h₂.2.1).trans h₁.2.1)).elim fun iw => ?_
  exact ⟨T, O, c, a, w, τ, η, isUniversalArrow_of_iso hD (ia ≪≫ ia').symm h₀.1, h₀.2.1,
    h₀.2.2.1,
    (π₀_mk_homSpaceArrow_eq (hD.2 (1 : ℕ)) (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace (hD.2 (1 : ℕ)) _ _) (ia ≪≫ ia'))).trans h₀.2.2.2,
    (π₀_mk_homSpaceArrow_eq (hD.2 (1 : ℕ)) (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace (hD.2 (1 : ℕ)) _ _) iw)).trans h₁.2.2, h₃.2.2.1, h₃.2.2.2⟩

end FurtherTheory

end
