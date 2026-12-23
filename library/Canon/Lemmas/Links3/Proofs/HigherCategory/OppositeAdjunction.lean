import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly

/-!
# Units and counits of adjunctions of central algebras

The right adjoint of a central algebra `F` is the same tensor category with the opposite tensor
product.  In the proofs on the Morita theory of braided tensor categories a pairing of `F` with `G`
identifies `G` with this opposite, and the unit and the counit of the adjunction of `F` and `G` are
the category of `F`, on which the two composites of `F` and `G` act by multiplication from both
sides.  They are the unit and the counit of an official adjunction.

## Main results

* `exists_centralAdjunction_unit_counit`: the official adjunction with this unit and counit.
-/

universe u

namespace Published3.Links.OppositeAdjunction

open BraidedDualizability Canon.Bridge.PrTensorCells CategoryTheory MonoidalCategory
open PrTensor Canon.CentralAlgebraComposition Canon.CentralAlgebra.MopPairing

attribute [local instance] endofunctorMonoidalCategory CentralAlg.Composite.monoidal brBraided
  carrier_monoidalPreadditive carrier_monoidalLinear

variable {k : Type u} [Field k] {X Y : BrTensCat k} {F : CentralAlg X Y} {G : CentralAlg Y X}

/-- The functor of a pairing is monoidal. -/
noncomputable local instance (h : Canon.CentralAlgebra.MopPairing (alg F) (alg G)) :
    h.functor.Monoidal :=
  h.monoidal

variable (F) in
/-- The action of a tensor category on itself from both sides is monoidal. -/
noncomputable local instance : (alg F).toTensorCat.twoSidedTensor.Monoidal :=
  Canon.TensorCat.twoSidedTensorMonoidal _

variable (F) in
/-- The action of a tensor category on itself from both sides is monoidal. -/
noncomputable local instance : (alg F).toTensorCat.twoSidedTensorMop.Monoidal :=
  Canon.TensorCat.twoSidedTensorMopMonoidal _

/-- **Units and counits.**  Let `h` be a pairing of the translations of the central algebras `F` and
`G` by an equivalence, and let `P` and `Q` be their composites in the two orders.  Let `K` be an
action of `P` on `F` from the right and `K'` one of `Q` from the left that extend the
multiplications by pairs, also where the pairs are balanced.  Then there is an official adjunction
of `F` and `G` with the composites `P` and `Q` whose unit and counit correspond to those that the
proofs obtain from `K` and `K'`. -/
theorem exists_centralAdjunction_unit_counit
    (h : Canon.CentralAlgebra.MopPairing (alg F) (alg G)) [h.functor.IsEquivalence]
    {P : CentralAlg X X} (cP : CentralAlg.Composite F G P)
    (K : (alg P).carrier ⥤ Canon.CocontinuousLinearFunctor k (alg F).carrier (alg F).carrier)
    [K.Monoidal] (α : (algComposition cP).proj ⋙ K ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
    (hK : ∀ m, Canon.IsCocontinuousLinear k ((rightEndofunctor K).flip.obj m))
    (hα : ∀ b, K.map ((algComposition cP).middle.hom.app b) ≫
        α.hom.app (𝟙_ (alg F).carrier, ((alg G).central.left.obj b).1) =
      α.hom.app (((alg F).central.right.obj b).1, 𝟙_ (alg G).carrier) ≫ h.middle.hom.app b)
    {Q : CentralAlg Y Y} (cQ : CentralAlg.Composite G F Q)
    (K' : (alg Q).carrier ⥤
      (Canon.CocontinuousLinearFunctor k (alg F).carrier (alg F).carrier)ᴹᵒᵖ)
    [K'.Monoidal] (α' : (algComposition cQ).proj ⋙ K' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom]
    (hK' : ∀ m, Canon.IsCocontinuousLinear k
      ((K' ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))
    (hα' : ∀ a, K'.map ((algComposition cQ).middle.hom.app a) ≫
        α'.hom.app (𝟙_ (alg G).carrier, ((alg F).central.left.obj a).1) =
      α'.hom.app (((alg G).central.right.obj a).1, 𝟙_ (alg F).carrier) ≫
        h.comiddle.hom.app a) :
    ∃ a : CentralAdjunction (⊤ : SubBrTens k) (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) ⟨F, trivial⟩
        ⟨G, trivial⟩,
      (a.GF.1 = P ∧ HEq a.compGF cP ∧ HEq a.unit.1 (centeredBack (C := CentralAlg.regular X)
        (D := P) ((regularIso X).source (h.unit K α hK)))) ∧
      a.FG.1 = Q ∧ HEq a.compFG cQ ∧ HEq a.counit.1 (centeredBack (C := Q)
        (D := CentralAlg.regular Y) ((regularIso Y).target (h.counit K' α' hK'))) := by
  obtain ⟨T, ⟨cT⟩⟩ := exists_algComposite P F
  obtain ⟨R, ⟨cR⟩⟩ := exists_algComposite Q G
  obtain ⟨γT, hT⟩ := exists_areAssociated (algComposition cP) (algComposition cT)
    (algComposition cQ)
  obtain ⟨γR, hR⟩ := exists_areAssociated (algComposition cQ) (algComposition cR)
    (algComposition cP)
  let U := h.unit K α hK
  let V := h.counit K' α' hK'
  obtain ⟨UF, ⟨nU⟩⟩ := Canon.CenteredBimodule.exists_horizontalComposition
    (leftUnit (alg F)) (algComposition cT) U (alg F).identityBimodule
  obtain ⟨FV, ⟨nV⟩⟩ := Canon.CenteredBimodule.exists_horizontalComposition
    γT (rightUnit (alg F)) (alg F).identityBimodule V
  obtain ⟨GU, ⟨mU⟩⟩ := Canon.CenteredBimodule.exists_horizontalComposition
    (rightUnit (alg G)) γR (alg G).identityBimodule U
  obtain ⟨VG, ⟨mV⟩⟩ := Canon.CenteredBimodule.exists_horizontalComposition
    (algComposition cR) (leftUnit (alg G)) V (alg G).identityBimodule
  have hF := h.isComposite_leftWhiskerings K α hK K' α' hK' hα hα' hT
    (isLeftUnitor_leftUnit (alg F)) (isRightUnitor_rightUnit (alg F)) nU nV
  have hG := h.isComposite_rightWhiskerings K α hK K' α' hK' hα hα' hR
    (isRightUnitor_rightUnit (alg G)) (isLeftUnitor_leftUnit (alg G)) mU mV
  let eX := regularIso X
  let eY := regularIso Y
  let lF := compositeBack (C := CentralAlg.regular X) (D := F) (T := F)
    (eX.compositionFst (leftUnit (alg F)))
  let rF := compositeBack (C := F) (D := CentralAlg.regular Y) (T := F)
    (eY.compositionSnd (rightUnit (alg F)))
  let lG := compositeBack (C := CentralAlg.regular Y) (D := G) (T := G)
    (eY.compositionFst (leftUnit (alg G)))
  let rG := compositeBack (C := G) (D := CentralAlg.regular X) (T := G)
    (eX.compositionSnd (rightUnit (alg G)))
  rw [← algComposition_compositeBack γT] at hT
  rw [← algComposition_compositeBack γR] at hR
  have pU := hcompBack (cC := lF) (cD := cT) (algComposition_compositeBack _) rfl
    (eX.horizontalSourceFst nU)
  have pV := hcompBack (cC := compositeBack γT) (cD := rF) (algComposition_compositeBack _)
    (algComposition_compositeBack _) (eY.horizontalTargetSnd nV)
  have qU := hcompBack (cC := rG) (cD := compositeBack γR) (algComposition_compositeBack _)
    (algComposition_compositeBack _) (eX.horizontalSourceSnd mU)
  have qV := hcompBack (cC := cR) (cD := lG) rfl (algComposition_compositeBack _)
    (eY.horizontalTargetFst mV)
  have hF' := nonempty_centeredComposite_centeredBack hF
  have hG' := nonempty_centeredComposite_centeredBack hG
  simp only [centeredBack_identityBimodule] at pU pV qU qV hF' hG'
  refine ⟨{
    GF := ⟨P, trivial⟩
    compGF := cP
    FG := ⟨Q, trivial⟩
    compFG := cQ
    unit := ⟨_, trivial⟩
    counit := ⟨_, trivial⟩
    left_zigzag := ⟨⟨T, trivial⟩, cT, compositeBack γT, lF, rF, ⟨_, trivial⟩, ⟨_, trivial⟩,
      ⟨_, trivial⟩, isAssociatedComposite_of_areAssociated _ _ _ _ hT,
      isLeftUnitComposite_of_algComposition _ (algComposition_compositeBack _),
      isRightUnitComposite_of_algComposition _ (algComposition_compositeBack _),
      ⟨pU⟩, ⟨pV⟩, hF', ⟨Bicategory.Equivalence.id _, trivial, trivial⟩⟩
    right_zigzag := ⟨⟨R, trivial⟩, compositeBack γR, cR, rG, lG, ⟨_, trivial⟩, ⟨_, trivial⟩,
      ⟨_, trivial⟩, isAssociatedComposite_of_areAssociated _ _ _ _ hR,
      isRightUnitComposite_of_algComposition _ (algComposition_compositeBack _),
      isLeftUnitComposite_of_algComposition _ (algComposition_compositeBack _),
      ⟨qU⟩, ⟨qV⟩, hG', ⟨Bicategory.Equivalence.id _, trivial, trivial⟩⟩ },
    ⟨rfl, HEq.rfl, HEq.rfl⟩, rfl, HEq.rfl, HEq.rfl⟩

end Published3.Links.OppositeAdjunction
