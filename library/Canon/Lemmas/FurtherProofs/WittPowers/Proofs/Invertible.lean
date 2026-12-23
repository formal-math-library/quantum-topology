import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.FiniteEquivalence
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Membership
import Canon.BraidedDualizability.Invertible
import Canon.BraidedDualizability.Invertible.Proofs.Cells
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Invertible.Main
import Canon.PrTensor.Presentation.Proofs.DualLabels.Labels
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces

/-!
# Non-degenerate braided fusion categories are invertible objects

In every model of `BrFus` the object of a braided fusion category with trivial Müger centre is
invertible for the monoidal product: the inverse is the braiding reverse, and the category and its
monoidal opposite are inverse to each other as 1-morphisms between the product and the vector
spaces.
-/

open CategoryTheory HigherCat PrTensor BraidedDualizability Canon.Bridge.PrTensorCells

namespace FurtherProofs.WittPowers

variable {k : Type} [Field k] {S : SubBrTens k} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}

/-- An object of a sub-4-category with an inverse there labels an invertible object. -/
theorem isInvertibleObj_of_isInvertibleObject (P : BrTensPresentation S B) {X : S.Obj}
    (h : IsInvertibleObject S X) : IsInvertibleObj B (P.obj X) := by
  obtain ⟨Y, T, ⟨π⟩, C, D, E, F, ⟨c⟩, hE, ⟨d⟩, hF⟩ := h
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  have key {Z Z' : S.Obj} {C : S.One Z Z'} {D : S.One Z' Z} {E : S.One Z Z}
      (c : CentralAlg.Composite C.1 D.1 E.1)
      (hE : IsEquivalentOne S E ⟨CentralAlg.regular Z.1, S.one_regular Z.2⟩) :
      (hoCat.homMk (P.one C) ≫ hoCat.homMk (P.one D) : hoCat.mk (P.obj Z) ⟶ _) = 𝟙 _ :=
    (hoPointsFunctor P.monoidal 1).map_injective
      (((hoPointsFunctor P.monoidal 1).map_comp _ _).trans ((Objects.arrLabel_composite P c).trans
        ((Objects.arrLabel_eq_of_isEquivalentOne P hE).trans
          ((Objects.arrLabel_regular P _).trans ((hoPointsFunctor P.monoidal 1).map_id _).symm))))
  obtain ⟨-, t, a, b, p, -⟩ := P.matchesProduct.1
  obtain ⟨-, e, -⟩ := id P.obj_vect
  let τ := (⟨(X, Y, T), π⟩ : Σ q : S.Obj × S.Obj × S.Obj, BrTensCat.Product q.1.1 q.2.1.1 q.2.2.1)
  exact ⟨P.obj Y, (t τ).as, e, isEquivalentObj_of_hoCat_iso P.complete (a τ),
    isEquivalentObj_of_hoCat_iso P.complete (b τ),
    (Invertible.isEquivalentObj_unit_iff P.symmetricMonoidal P.complete P.obj_vect e _).2
      (isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
        (isEquivalentObj_of_hoCat_iso P.complete (p τ)) (isEquivalentObj_of_hoCat_iso P.complete
          ⟨hoCat.homMk (P.one C), hoCat.homMk (P.one D), key c hE, key d hF⟩))⟩

/-- 1-morphisms of `BrFus` equivalent in `BrTens` are equivalent in `BrFus`. -/
theorem isEquivalentOne_of_areEquivalent (hS : S.IsBrFus) {X Y : S.Obj} {C D : S.One X Y}
    (h : (alg C.1).AreEquivalent (alg D.1)) : IsEquivalentOne S C D := by
  obtain ⟨f⟩ := h
  obtain ⟨p⟩ := nonempty_centeredComposite_centeredBack f.hom_inv
  obtain ⟨q⟩ := nonempty_centeredComposite_centeredBack f.inv_hom
  rw [centeredBack_identityBimodule] at p q
  have hC := (hS.2.2.1 C.1).1 C.2
  have hD := (hS.2.2.1 D.1).1 D.2
  exact ⟨⟨centeredBack f.hom, (hS.2.2.2.1 _).2
      (FFT.isFiniteSemisimple_of_invertible p.toComposite q.toComposite hC hD)⟩,
    ⟨centeredBack f.inv, (hS.2.2.2.1 (C := D) (D := C) _).2
      (FFT.isFiniteSemisimple_of_invertible q.toComposite p.toComposite hD hC)⟩,
    ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩, ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩,
    ⟨p⟩, ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular C.2),
      S.three_id (S.two_regular C.2)⟩,
    ⟨q⟩, ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular D.2),
      S.three_id (S.two_regular D.2)⟩⟩

/-- A non-degenerate braided fusion category is invertible in `BrFus`. -/
theorem isInvertibleObject_of_isNondegenerate [IsAlgClosed k] [CharZero k] (hS : S.IsBrFus)
    (X : S.Obj) (hA : (br X.1).IsBraidedFusion) (hN : (br X.1).IsNondegenerate) :
    IsInvertibleObject S X := by
  obtain ⟨⟨P, ⟨π⟩, -⟩, -⟩ := hA.exists_product hA.rev
  obtain ⟨cs, θ, -, -⟩ := π.exists_evaluationCentral
    (Canon.CentralAlgebra.id (br X.1) : Canon.CentralAlgebra (br X.1) (br X.1).rev.rev)
  let V : S.Obj := ⟨BrTensCat.vect k, S.obj_vect⟩
  let Y : S.Obj := ⟨brBack (br X.1).rev, (DualLabels.hasBopCells_of_isBrFus hS).obj_bop X.2⟩
  let Q : S.Obj := ⟨brBack P, S.obj_product (brProductBack π) X.2 Y.2⟩
  let C : Canon.CentralAlgebra (br Q.1) (br V.1) :=
    ⟨(Canon.CentralAlgebra.id (br X.1)).toTensorCat, cs⟩
  have hC : C.IsMultifusion := by
    obtain ⟨iA, hfA⟩ := id hA
    exact ⟨iA, hfA.toIsIndMultifusionCategory⟩
  obtain ⟨E, ⟨γ⟩⟩ := Canon.CentralAlgebraComposition.exists_composition C C.mopInv
  obtain ⟨F, ⟨δ⟩⟩ := Canon.CentralAlgebraComposition.exists_composition C.mopInv C
  let eC := (algBackIso (A := Q.1) (B := V.1) C).symm
  let eD := (algBackIso (A := V.1) (B := Q.1) C.mopInv).symm
  let eE := (algBackIso (A := Q.1) (B := Q.1) E).symm
  let eF := (algBackIso (A := V.1) (B := V.1) F).symm
  let c := compositeBack (eE.compositionTarget (eD.compositionSnd (eC.compositionFst γ)))
  let d := compositeBack (eF.compositionTarget (eC.compositionSnd (eD.compositionFst δ)))
  have h₁ := one_algBack hS (X := Q) (Y := V) hC
  have h₂ := one_algBack hS (X := V) (Y := Q) hC.mopInv
  exact ⟨Y, Q, ⟨brProductBack π⟩, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, S.one_composite c h₁ h₂⟩,
    ⟨_, S.one_composite d h₂ h₁⟩, ⟨c⟩, isEquivalentOne_of_areEquivalent hS
      ((regularIso Q.1).areEquivalent_right
        (eE.areEquivalent_left (π.areEquivalent_id_product cs hA hN θ γ))),
    ⟨d⟩, isEquivalentOne_of_areEquivalent hS ((regularIso V.1).areEquivalent_right
      (eF.areEquivalent_left (π.areEquivalent_id_vect cs hA hN θ δ)))⟩

/-- In a model of `BrFus` the ind-completion of a non-degenerate braided fusion category is an
invertible object. -/
theorem exists_isInvertibleObj [IsAlgClosed k] [CharZero k] {C : Type 1} [Category.{0} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [TensorCat.IsFusion k C]
    (hS : S.IsBrFus) (P : BrTensPresentation S B) (h : TensorCat.HasTrivialMugerCenter C)
    (X : BrTensCat k) (I : C ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k]
    (hI : IsIndCompletion I) : ∃ hX : S.obj X, IsInvertibleObj B (P.obj ⟨X, hX⟩) :=
  have hA := Invertible.isBraidedFusion X I hI
  have hX := (hS.2.1 X).2 ((Closure.isObj_iff X).2 hA)
  ⟨hX, isInvertibleObj_of_isInvertibleObject P (isInvertibleObject_of_isNondegenerate hS ⟨X, hX⟩ hA
    ((Invertible.mugerCenter_iff X I hI).2 h))⟩

end FurtherProofs.WittPowers
