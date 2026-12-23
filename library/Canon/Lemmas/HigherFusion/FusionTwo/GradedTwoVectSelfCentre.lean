/-
The lift of untwisted graded 2-vector spaces to their Drinfeld centre by the braiding.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectCentre
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift

/-!
# The braiding as a lift to the Drinfeld centre

Every object of the symmetric `2Vect_G` passes every other one by the exchange of summands, and
this makes the identity a central homomorphism.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

variable (k G) in
/-- The identity as a monoidal homomorphism. -/
abbrev idHomomorphism : MonoidalHomomorphism (untwisted k G) (untwisted k G) :=
  MonoidalHomomorphism.ofData (SymBicatId.monoidalId (untwisted k G).tensorUnit)
    (SymBicatId.monoidalId_hta1 (untwisted k G)) (SymBicatId.monoidalId_hta2 (untwisted k G))

/-- The braiding with a fixed object, as a strong transformation. -/
def swapTrans (a : GradedTwoVect k G) :
    tensorLeftBy (untwisted k G).toTensorAssociator a ⟶
      tensorRightBy (untwisted k G).toTensorAssociator a where
  app x := (swapBraiding k G).bApp a x
  naturality g := (swapBraiding k G).bNat (𝟙 a) g
  naturality_naturality {x y f g} η :=
    (swapBraiding k G).hom.naturality_naturality
      (show ((𝟙 a) ×ₘ f : ((a, x) : GradedTwoVect k G × GradedTwoVect k G) ⟶ (a, y)) ⟶
        (𝟙 a) ×ₘ g from 𝟙 _ ×ₘ η)
  naturality_id x := by
    change _ ≫ (swapBraiding k G).bApp a x ◁ (tensor₂ (𝟙 (𝟙 x)) (𝟙 (𝟙 a)) ≫
        ((tensorAssociator k G).tensorIdIso x a).hom) =
      (tensor₂ (𝟙 (𝟙 a)) (𝟙 (𝟙 x)) ≫ ((tensorAssociator k G).tensorIdIso a x).hom) ▷
        (swapBraiding k G).bApp a x ≫ (λ_ _).hom ≫ (ρ_ _).inv
    simp only [id_eq_monoHom, tensorIdIso_eq, bNat_eq, monoIso_hom, monoIso_inv, leftUnitor_eq,
      rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    exact monoHom_congr_of_injective
      (injective_src_comp Function.injective_id Function.injective_id) (fun _ => by simp)
  naturality_comp {x y z} f g := by
    change _ ≫ (swapBraiding k G).bApp a x ◁
        (rightComp (S := tensorAssociator k G) f g a).hom =
      (leftComp (S := tensorAssociator k G) a f g).hom ▷ (swapBraiding k G).bApp a z ≫
      (α_ ((tensorAssociator k G).tensorHom (𝟙 a) f) ((tensorAssociator k G).tensorHom (𝟙 a) g)
          ((swapBraiding k G).bApp a z)).hom ≫
        (tensorAssociator k G).tensorHom (𝟙 a) f ◁ ((swapBraiding k G).bNat (𝟙 a) g).hom ≫
          (α_ ((tensorAssociator k G).tensorHom (𝟙 a) f) ((swapBraiding k G).bApp a y)
              ((tensorAssociator k G).tensorHom g (𝟙 a))).inv ≫
            ((swapBraiding k G).bNat (𝟙 a) f).hom ▷ (tensorAssociator k G).tensorHom g (𝟙 a) ≫
              (α_ ((swapBraiding k G).bApp a x) ((tensorAssociator k G).tensorHom f (𝟙 a))
                ((tensorAssociator k G).tensorHom g (𝟙 a))).hom
    simp only [rightComp_eq, leftComp_eq, Iso.trans_hom, Iso.symm_hom, tensorHomIso_hom,
      Iso.refl_hom, id_eq_monoHom, tensorator_eq, bNat_eq, monoIso_hom, monoIso_inv,
      associator_eq, leftUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
      monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

/-- An object with the exchange of summands, as an object of the Drinfeld centre. -/
def swapHalfBraiding (a : GradedTwoVect k G) : TwoHalfBraiding (untwisted k G) a where
  braid := swapTrans a
  isEquivalence x := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := (swapBraiding k G).bApp a x) (g := (swapBraiding k G).bInvApp a x)
    { hom := (swapBraiding k G).unit.hom.as.app (a, x)
      inv := (swapBraiding k G).unit.inv.as.app (a, x)
      hom_inv_id := congrArg (fun m => m.as.app (a, x)) (swapBraiding k G).unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app (a, x)) (swapBraiding k G).unit.inv_hom_id }
    ((swapBraiding k G).bCounitIso a x), rfl⟩
  monoidality x y := (hexagonators k G).hexR a x y
  monoidality_naturality {x y x' y'} g g' := (hexagonators k G).hexR_naturality (𝟙 a) g g'
  cocycle x y z := by
    change cocycleA (S := tensorAssociator k G) (h := fun w => (swapBraiding k G).bApp a w)
        (onePentagonator k G) (fun g => (swapBraiding k G).bNat (𝟙 a) g)
        (fun w w' => (hexagonators k G).hexR a w w') x y z =
      cocycleB (S := tensorAssociator k G) (h := fun w => (swapBraiding k G).bApp a w)
        (onePentagonator k G) (fun w w' => (hexagonators k G).hexR a w w') x y z
    unfold cocycleA cocycleB
    refine @eq_of_isPlain _ _ _ _ _ _ _ ?_ _ _ ?_ ?_
    · repeat' first
        | exact Function.injective_id
        | apply injective_src_tensorHom
        | apply injective_src_comp
    all_goals repeat' with_reducible
      refine @isPlain_bicategoricalComp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
    all_goals infer_instance

variable {a b c : GradedTwoVect k G}

/-- The cells over a 1-morphism, the naturality squares of the braiding. -/
def swapCell (f : a ⟶ b) : CellOver (tensorAssociator k G) (swapHalfBraiding a).app
    (swapHalfBraiding b).app f := fun x => (swapBraiding k G).bNat f (𝟙 x)

theorem swapCell_natural (f : a ⟶ b) :
    CellNatural (swapHalfBraiding a).squares (swapHalfBraiding b).squares (swapCell f) := by
  intro x x' g
  change (tensorAssociator k G).tensorHom (𝟙 a) g ◁ ((swapBraiding k G).bNat f (𝟙 x')).hom ≫
      (pasteNat ((swapBraiding k G).bNat (𝟙 a) g)
        ((tensorAssociator k G).tensorInterchange g f)).hom =
    (pasteNat ((tensorAssociator k G).tensorInterchange f g).symm
        ((swapBraiding k G).bNat (𝟙 b) g)).hom ≫
      ((swapBraiding k G).bNat f (𝟙 x)).hom ▷ (tensorAssociator k G).tensorHom g (𝟙 b)
  simp only [pasteNat, TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom,
    tensorHomIso_inv, tensorator_eq, bNat_eq, monoIso_hom, monoIso_inv, associator_eq,
    leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp]
  refine monoHom_congr (fun p => Meet.ext (Meet.ext ?_ (Prod.ext ?_ ?_))
    (Prod.ext ?_ ?_)) (fun _ => by simp)
  all_goals first
    | rfl
    | exact Prod.ext (congrArg (fun z : a.ι × x'.ι => z.1) p.meet) rfl

theorem swapCell_monoidal (f : a ⟶ b) :
    CellMonoidal (swapHalfBraiding a).monoidality (swapHalfBraiding b).monoidality
      (swapCell f) := by
  intro x y
  change (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f (𝟙 x)) (𝟙 y) ◁
        ((hexagonators k G).hexR b x y).hom ≫
      (pasteNat ((tensorAssociator k G).tensorNat ((swapBraiding k G).bNat f (𝟙 x)) (idNat (𝟙 y)))
        (pasteNat ((tensorAssociator k G).assocNat (𝟙 x) f (𝟙 y))
          ((tensorAssociator k G).tensorNat (idNat (𝟙 x))
            ((swapBraiding k G).bNat f (𝟙 y))))).hom =
    (pasteNat ((tensorAssociator k G).assocNat f (𝟙 x) (𝟙 y))
        (pasteNat
          (whiskerRightIso ((tensorAssociator k G).tensorHomIso (Iso.refl f)
              ((tensorAssociator k G).tensorIdIso x y))
              ((swapBraiding k G).bApp b ((tensorAssociator k G).tensorObj x y)) ≪≫
            (swapBraiding k G).bNat f (𝟙 ((tensorAssociator k G).tensorObj x y)) ≪≫
            whiskerLeftIso ((swapBraiding k G).bApp a ((tensorAssociator k G).tensorObj x y))
              ((tensorAssociator k G).tensorHomIso ((tensorAssociator k G).tensorIdIso x y).symm
                (Iso.refl f)))
          ((tensorAssociator k G).assocNat (𝟙 x) (𝟙 y) f))).hom ≫
      ((hexagonators k G).hexR a x y).hom ▷
        (tensorAssociator k G).tensorHom (𝟙 x) ((tensorAssociator k G).tensorHom (𝟙 y) f)
  have hh : (hexagonators k G).hexR = fun A B C =>
      relabel (hexREquiv A B C) (hexREquiv_src A B C) (hexREquiv_tgt A B C) := rfl
  simp only [hh, pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, id_eq_monoHom, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorIdIso_eq, tensorator_eq, assocNat_eq, bNat_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

instance isPlain_swapCell (f : a ⟶ b) (x : GradedTwoVect k G) : IsPlain (swapCell f x).hom :=
  isPlain_bNat f (𝟙 x)

theorem swapCell_map₂ {f g : a ⟶ b} (η : f ⟶ g) :
    CellCompatible (swapCell f) (swapCell g) η := fun x =>
  (swapBraiding k G).hom.naturality_naturality
    (show (f ×ₘ 𝟙 x : ((a, x) : GradedTwoVect k G × GradedTwoVect k G) ⟶ (b, x)) ⟶ g ×ₘ 𝟙 x
      from η ×ₘ 𝟙 _)

theorem swapCell_id (a : GradedTwoVect k G) :
    CellCompatible (swapCell (𝟙 a)) (idCell (swapHalfBraiding a).app) (𝟙 (𝟙 a)) := by
  intro x
  change rightMap₂ (S := tensorAssociator k G) (𝟙 (𝟙 a)) x ▷ (swapBraiding k G).bApp a x ≫
      (whiskerRightIso ((tensorAssociator k G).tensorIdIso a x) ((swapBraiding k G).bApp a x) ≪≫
        λ_ _ ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso _ ((tensorAssociator k G).tensorIdIso x a).symm).hom =
    ((swapBraiding k G).bNat (𝟙 a) (𝟙 x)).hom ≫
      (swapBraiding k G).bApp a x ◁ leftMap₂ (S := tensorAssociator k G) x (𝟙 (𝟙 a))
  simp only [rightMap₂_eq, leftMap₂_eq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, id_eq_monoHom, tensorIdIso_eq, bNat_eq, monoIso_hom, monoIso_inv,
    leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp]
  exact monoHom_congr_of_injective
    (injective_src_comp Function.injective_id Function.injective_id) (fun _ => by simp)

theorem swapCell_comp (f : a ⟶ b) (g : b ⟶ c) :
    CellCompatible (swapCell (f ≫ g)) (compCell (swapCell f) (swapCell g)) (𝟙 (f ≫ g)) := by
  intro x
  change rightMap₂ (S := tensorAssociator k G) (𝟙 (f ≫ g)) x ▷ (swapBraiding k G).bApp c x ≫
      (whiskerRightIso (rightComp (S := tensorAssociator k G) f g x) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((swapBraiding k G).bNat g (𝟙 x)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((swapBraiding k G).bNat f (𝟙 x)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (leftComp (S := tensorAssociator k G) x f g).symm).hom =
    ((swapBraiding k G).bNat (f ≫ g) (𝟙 x)).hom ≫
      (swapBraiding k G).bApp a x ◁ leftMap₂ (S := tensorAssociator k G) x (𝟙 (f ≫ g))
  simp only [rightMap₂_eq, leftMap₂_eq, rightComp_eq, leftComp_eq, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, tensorHomIso_hom, tensorHomIso_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, id_eq_monoHom, tensorator_eq, bNat_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight,
    tensor₂_monoHom, monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

theorem swapHalfBraiding_app (a x : GradedTwoVect k G) :
    (swapHalfBraiding a).app x = (swapBraiding k G).bApp a x :=
  rfl

/-! ### The comparison of tensor products -/

/-- The composite half-braiding of a tensor product, with an identity. -/
abbrev tensorLiftTarget (a b x : GradedTwoVect k G) :=
  ((tensorAssociator k G).assocApp a b x ≫
      (tensorAssociator k G).tensorHom (𝟙 a) ((swapBraiding k G).bApp b x) ≫
      (tensorAssociator k G).assocInvApp a x b ≫
      (tensorAssociator k G).tensorHom ((swapBraiding k G).bApp a x) (𝟙 b) ≫
      (tensorAssociator k G).assocApp x a b) ≫
    (tensorAssociator k G).tensorHom (𝟙 x) (𝟙 ((tensorAssociator k G).tensorObj a b))

/-- The braiding of a tensor product, after an identity. -/
abbrev tensorLiftSource (a b x : GradedTwoVect k G) :=
  (tensorAssociator k G).tensorHom (𝟙 ((tensorAssociator k G).tensorObj a b)) (𝟙 x) ≫
    (swapBraiding k G).bApp ((tensorAssociator k G).tensorObj a b) x

theorem injective_tensorLiftTarget (a b x : GradedTwoVect k G) :
    Function.Injective (tensorLiftTarget a b x).src := by
  repeat' first
    | exact Function.injective_id
    | apply injective_src_tensorHom
    | apply injective_src_comp

/-- The bijection of bases of the braiding of a tensor product and the composite half-braiding. -/
def tensorLiftEquiv (a b x : GradedTwoVect k G) :
    (tensorLiftSource a b x).basis ≃ (tensorLiftTarget a b x).basis where
  toFun p := Meet.mk
    (Meet.mk p.fst (Meet.mk (p.fst.1.1, (p.fst.1.2, p.fst.2))
      (Meet.mk (p.fst.1.1, (p.fst.2, p.fst.1.2))
        (Meet.mk ((p.fst.1.1, p.fst.2), p.fst.1.2) ((p.fst.2, p.fst.1.1), p.fst.1.2) rfl) rfl) rfl)
      rfl)
    (p.fst.2, p.fst.1) rfl
  invFun q := Meet.mk q.fst.fst q.fst.fst rfl
  left_inv p := Meet.ext rfl p.meet
  right_inv _ := injective_tensorLiftTarget a b x rfl

theorem tensorLiftEquiv_src (a b x : GradedTwoVect k G) : ∀ p,
    (tensorLiftTarget a b x).src (tensorLiftEquiv a b x p) = (tensorLiftSource a b x).src p :=
  fun _ => rfl

theorem tensorLiftEquiv_tgt (a b x : GradedTwoVect k G) : ∀ p,
    (tensorLiftTarget a b x).tgt (tensorLiftEquiv a b x p) = (tensorLiftSource a b x).tgt p :=
  fun p => congrArg (Equiv.prodComm _ _) p.meet

/-- The cells that make the comparison of tensor products lie in the centre. -/
def swapTensorLift (a b : GradedTwoVect k G) :
    CellOver (tensorAssociator k G)
      (tensorFamily (swapHalfBraiding a).app (swapHalfBraiding b).app)
      (swapHalfBraiding ((tensorAssociator k G).tensorObj a b)).app
      (𝟙 ((tensorAssociator k G).tensorObj a b)) := fun x =>
  relabel (tensorLiftEquiv a b x) (tensorLiftEquiv_src a b x) (tensorLiftEquiv_tgt a b x)

theorem swapTensorLift_natural (a b : GradedTwoVect k G) :
    CellNatural (tensorFamilySquares (swapHalfBraiding a).squares (swapHalfBraiding b).squares)
      (swapHalfBraiding ((tensorAssociator k G).tensorObj a b)).squares (swapTensorLift a b) := by
  intro x x' g
  change (tensorAssociator k G).tensorHom (𝟙 ((tensorAssociator k G).tensorObj a b)) g ◁
        (relabel (tensorLiftEquiv a b x') (tensorLiftEquiv_src a b x')
          (tensorLiftEquiv_tgt a b x')).hom ≫
      (pasteNat (tensorFamilySquares (S := tensorAssociator k G)
          (h := fun w => (swapBraiding k G).bApp a w) (k := fun w => (swapBraiding k G).bApp b w)
          (fun g => (swapBraiding k G).bNat (𝟙 a) g) (fun g => (swapBraiding k G).bNat (𝟙 b) g) g)
        ((tensorAssociator k G).tensorInterchange g (𝟙 _))).hom =
    (pasteNat ((tensorAssociator k G).tensorInterchange (𝟙 _) g).symm
        ((swapBraiding k G).bNat (𝟙 ((tensorAssociator k G).tensorObj a b)) g)).hom ≫
      (relabel (tensorLiftEquiv a b x) (tensorLiftEquiv_src a b x)
          (tensorLiftEquiv_tgt a b x)).hom ▷
        (tensorAssociator k G).tensorHom g (𝟙 ((tensorAssociator k G).tensorObj a b))
  unfold tensorFamilySquares tensorFamily
  beta_reduce
  simp only [pasteNat, TensorAssociator.tensorNat, idNat,
    TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, id_eq_monoHom, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorHomIso_inv, tensorIdIso_eq, tensorator_eq, assocNat_eq,
    assocInvNat_eq, bNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq,
    rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  refine monoHom_congr (fun p => ?_) (fun _ => by simp)
  refine Meet.ext ?_ (Prod.ext ?_ ?_)
  · refine injective_tensorLiftTarget a b x (Prod.ext (Prod.ext ?_ ?_) ?_)
    all_goals first
      | rfl
      | exact congrArg (fun z : (a.ι × b.ι) × x'.ι => z.1.1) p.meet
      | exact (congrArg (fun z : (a.ι × b.ι) × x'.ι => z.1.1) p.meet).symm
      | exact congrArg (fun z : (a.ι × b.ι) × x'.ι => z.1.2) p.meet
  all_goals rfl

instance isPlain_swapTensorLift (a b x : GradedTwoVect k G) :
    IsPlain (swapTensorLift a b x).hom :=
  isPlain_monoIso _ _ _

-- Plainness is inferred cell by cell through the pasting of a dozen coherence cells.
set_option maxHeartbeats 1600000 in
theorem swapTensorLift_monoidal (a b : GradedTwoVect k G) :
    CellMonoidal (tensorMonoidality (onePentagonator k G) (swapHalfBraiding a).monoidality
        (swapHalfBraiding b).monoidality)
      (swapHalfBraiding ((tensorAssociator k G).tensorObj a b)).monoidality
      (swapTensorLift a b) := by
  intro x y
  change (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom (𝟙 _) (𝟙 x)) (𝟙 y) ◁
        ((hexagonators k G).hexR ((tensorAssociator k G).tensorObj a b) x y).hom ≫
      (pasteNat ((tensorAssociator k G).tensorNat (swapTensorLift a b x) (idNat (𝟙 y)))
        (pasteNat ((tensorAssociator k G).assocNat (𝟙 x) (𝟙 _) (𝟙 y))
          ((tensorAssociator k G).tensorNat (idNat (𝟙 x)) (swapTensorLift a b y)))).hom =
    (pasteNat ((tensorAssociator k G).assocNat (𝟙 _) (𝟙 x) (𝟙 y))
        (pasteNat (cellAtTensor (swapTensorLift a b) x y)
          ((tensorAssociator k G).assocNat (𝟙 x) (𝟙 y) (𝟙 _)))).hom ≫
      (tensorMonoidality (S := tensorAssociator k G) (onePentagonator k G)
          (h := fun w => (swapBraiding k G).bApp a w) (k := fun w => (swapBraiding k G).bApp b w)
          (fun w w' => (hexagonators k G).hexR a w w')
          (fun w w' => (hexagonators k G).hexR b w w') x y).hom ▷
        (tensorAssociator k G).tensorHom (𝟙 x) ((tensorAssociator k G).tensorHom (𝟙 y) (𝟙 _))
  unfold tensorMonoidality interchangePast gatherRight gatherLeft middleAssociators
    pentagonLeftIso pentagonRightIso cellAtTensor tensorFamily TensorAssociator.tensorNat idNat
    pasteNat
  dsimp only [swapHalfBraiding_app]
  refine @eq_of_isPlain _ _ _ _ _ _ _ ?_ _ _ ?_ ?_
  · repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  all_goals repeat' first
    | infer_instance
    | refine @isPlain_comp _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @isPlain_trans _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @isPlain_symm _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerLeftIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerRightIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerLeft _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerRight _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_tensorHomIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | apply isPlain_swapTensorLift

theorem swapTensorLift_hom (a b x : GradedTwoVect k G) :
    (swapTensorLift a b x).hom =
      monoHom (f := tensorLiftSource a b x) (g := tensorLiftTarget a b x)
        (tensorLiftEquiv a b x) (fun _ => 1) (tensorLiftEquiv_src a b x)
        (tensorLiftEquiv_tgt a b x) :=
  monoHom_congr (hs := tensorLiftEquiv_src a b x) (ht := tensorLiftEquiv_tgt a b x) (fun _ => rfl)
    (fun _ => Units.val_one)

theorem swapTensorLift_square {b b' d d' : GradedTwoVect k G} (f : b ⟶ d) (g : b' ⟶ d') :
    CellCompatible (compCell (tensorCell (swapCell f) (swapCell g)) (swapTensorLift d d'))
      (compCell (swapTensorLift b b') (swapCell ((tensorAssociator k G).tensorHom f g)))
      ((ρ_ ((tensorAssociator k G).tensorHom f g)).hom ≫
        (λ_ ((tensorAssociator k G).tensorHom f g)).inv) := by
  intro x
  unfold compCell
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, swapTensorLift_hom]
  unfold tensorCell TensorAssociator.tensorNat idNat pasteNat swapCell tensorFamily
  dsimp only [swapHalfBraiding_app]
  simp only [rightMap₂_eq, leftMap₂_eq, rightComp_eq, leftComp_eq, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, id_eq_monoHom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, tensorator_eq, assocNat_eq,
    assocInvNat_eq, bNat_eq,
    monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

-- Plainness is inferred cell by cell through the pasting of the associator's cell.
set_option maxHeartbeats 3200000 in
theorem swapTensorLift_assoc (a b d : GradedTwoVect k G) :
    CellCompatible
      (compCell (tensorCell (swapTensorLift a b) (idCell (swapHalfBraiding d).app))
        (compCell (swapTensorLift ((tensorAssociator k G).tensorObj a b) d)
          (swapCell ((tensorAssociator k G).assocApp a b d))))
      (compCell (associatorCell (onePentagonator k G) (swapHalfBraiding a).app
          (swapHalfBraiding b).app (swapHalfBraiding d).app)
        (compCell (tensorCell (idCell (swapHalfBraiding a).app) (swapTensorLift b d))
          (swapTensorLift a ((tensorAssociator k G).tensorObj b d))))
      (SymBicatId.omega (S := tensorAssociator k G) a b d).hom := by
  intro x
  unfold compCell tensorCell idCell associatorCell pentagonLeftIso pentagonRightIso
    SymBicatId.omega TensorAssociator.tensorNat idNat pasteNat tensorFamily
  dsimp only [swapHalfBraiding_app]
  refine @eq_of_isPlain _ _ _ _ _ _ _ ?_ _ _ ?_ ?_
  · repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  all_goals repeat' first
    | infer_instance
    | refine @isPlain_comp _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @isPlain_trans _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @isPlain_symm _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerLeftIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerRightIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerLeft _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerRight _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_tensorHomIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | apply isPlain_swapTensorLift
    | exact isPlain_tensorIdIso _ _
    | exact isPlain_leftUnitor _
    | exact isPlain_rightUnitor _
    | exact isPlain_associator _ _ _
    | exact isPlain_swapCell _ _

theorem swapU_naturality {b b' d d' : GradedTwoVect k G} (f : b ⟶ d) (g : b' ⟶ d') :
    (tensorAssociator k G).tensorHom f g ◁
        (ρ_ ((swapBraiding k G).bApp d d') ≪≫ (λ_ ((swapBraiding k G).bApp d d')).symm).hom ≫
      (pasteNat (ρ_ ((tensorAssociator k G).tensorHom f g) ≪≫
          (λ_ ((tensorAssociator k G).tensorHom f g)).symm)
        ((swapBraiding k G).bNat f g)).hom =
    (pasteNat (crossSquare (S := tensorAssociator k G)
          (h := fun w => (swapBraiding k G).bApp b w) (h' := fun w => (swapBraiding k G).bApp d w)
          (fun g => (swapBraiding k G).bNat (𝟙 b) g) (swapCell f) g)
        (ρ_ ((tensorAssociator k G).tensorHom g f) ≪≫
          (λ_ ((tensorAssociator k G).tensorHom g f)).symm)).hom ≫
      (ρ_ ((swapBraiding k G).bApp b b') ≪≫ (λ_ ((swapBraiding k G).bApp b b')).symm).hom ▷
        (tensorAssociator k G).tensorHom g f := by
  unfold crossSquare pasteNat swapCell
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorator_eq, bNat_eq, monoIso_hom, monoIso_inv, associator_eq,
    leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

-- Plainness is inferred cell by cell through the pasting of the braiding's cell.
set_option maxHeartbeats 3200000 in
theorem swapU_comm (b b' : GradedTwoVect k G) :
    CellCompatible
      (compCell (braidingCell (swapHalfBraiding b).squares (swapHalfBraiding b).monoidality
        (swapHalfBraiding b').app) (swapTensorLift b' b))
      (compCell (swapTensorLift b b') (swapCell ((swapBraiding k G).bApp b b')))
      (ρ_ ((swapBraiding k G).bApp b b') ≪≫ (λ_ ((swapBraiding k G).bApp b b')).symm).hom := by
  intro x
  change rightMap₂ (S := tensorAssociator k G)
        (ρ_ ((swapBraiding k G).bApp b b') ≪≫ (λ_ ((swapBraiding k G).bApp b b')).symm).hom x ▷
          (swapHalfBraiding ((tensorAssociator k G).tensorObj b' b)).app x ≫
      (compCell (swapTensorLift b b') (swapCell ((swapBraiding k G).bApp b b')) x).hom =
    (compCell (braidingCell (S := tensorAssociator k G)
          (h := fun w => (swapBraiding k G).bApp b w)
          (fun g => (swapBraiding k G).bNat (𝟙 b) g)
          (fun w w' => (hexagonators k G).hexR b w w')
          (fun w => (swapBraiding k G).bApp b' w))
        (swapTensorLift b' b) x).hom ≫
      tensorFamily (S := tensorAssociator k G) (fun w => (swapBraiding k G).bApp b w)
          (fun w => (swapBraiding k G).bApp b' w) x ◁
        leftMap₂ (S := tensorAssociator k G) x
          (ρ_ ((swapBraiding k G).bApp b b') ≪≫ (λ_ ((swapBraiding k G).bApp b b')).symm).hom
  unfold compCell braidingCell tensorFamily
  dsimp only [swapHalfBraiding_app]
  refine @eq_of_isPlain _ _ _ _ _ _ _ ?_ _ _ ?_ ?_
  · repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  all_goals repeat' first
    | infer_instance
    | exact isPlain_leftComp _ _ _
    | exact isPlain_rightComp _ _ _
    | exact @isPlain_symm _ _ _ _ _ _ _ _ (isPlain_leftComp _ _ _)
    | exact @isPlain_inv _ _ _ _ _ _ _ _ (isPlain_leftComp _ _ _)
    | refine @isPlain_comp _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @isPlain_trans _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @isPlain_symm _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerLeftIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerRightIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerLeft _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerRight _ _ _ _ _ _ _ _ _ _ ?_
    | apply isPlain_swapTensorLift
    | apply isPlain_swapCell
    | exact isPlain_bNat _ _
    | exact isPlain_hexR _ _ _
    | exact isPlain_associator _ _ _
    | exact isPlain_leftUnitor _
    | exact isPlain_rightUnitor _
    | exact @isPlain_inv _ _ _ _ _ _ _ _ (isPlain_tensor_mapComp' _ _)
    | exact isPlain_tensor_mapComp' _ _
    | refine @isPlain_leftMap₂ _ _ _ _ _ _ _ _ _ _ ?_

/-- The comparison of the half-braidings with the braiding, by unit constraints. -/
def swapU (b b' : GradedTwoVect k G) :
    CentralBraidingCell (braided k G) (idHomomorphism k G) swapHalfBraiding b b' :=
  ρ_ ((swapBraiding k G).bApp b b') ≪≫ (λ_ ((swapBraiding k G).bApp b b')).symm

instance isPlain_idHomomorphism_omega (A B D : GradedTwoVect k G) :
    IsPlain ((idHomomorphism k G).ω A B D).hom := by
  change IsPlain (SymBicatId.omega (S := tensorAssociator k G) A B D).hom
  unfold SymBicatId.omega
  infer_instance

instance isPlain_idHomomorphism_tensorComparisonNat {A A' B B' : GradedTwoVect k G} (f : A ⟶ A')
    (g : B ⟶ B') : IsPlain (tensorComparisonNat (idHomomorphism k G).χ.hom f g).hom :=
  @isPlain_trans _ _ _ _ _ _ _ _ (ρ_ ((tensorAssociator k G).tensorHom f g))
    (λ_ ((tensorAssociator k G).tensorHom f g)).symm _ _

-- Plainness is inferred cell by cell through both sides of the hexagon axiom.
set_option maxHeartbeats 3200000 in
theorem swap_hexagon₁ :
    RespectsFirstHexagon (braided k G) (idHomomorphism k G) swapHalfBraiding swapU := by
  intro A B D
  unfold centralHexagonA centralHexagonB swapU Pseudofunctor.mapComp₃ TensorAssociator.tensorNat
  dsimp only [idHomomorphism, MonoidalHomomorphism.ofData, SymBicatId.monoidalId, SymBicatId.chi,
    SymBicatId.chiHom, SymBicatId.lhs, SymBicatId.rhs, braided, untwisted, monoidal,
    swapHalfBraiding_app, Pseudofunctor.id, Pseudofunctor.comp, Pseudofunctor.prod,
    PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.comp,
    PrelaxFunctorStruct.comp,
    Prefunctor.comp, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso,
    tensorComparisonNat, SymBicatId.omega]
  refine @eq_of_isPlain _ _ _ _ _ _ _ ?_ _ _ ?_ ?_
  · repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  all_goals repeat' first
    | infer_instance
    | refine @isPlain_trans _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @isPlain_symm _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerLeftIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerRightIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_tensorHomIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | exact isPlain_bNat _ _
    | exact isPlain_hexR _ _ _
    | exact isPlain_refl _

-- Plainness is inferred cell by cell through both sides of the second hexagon axiom.
set_option maxHeartbeats 3200000 in
theorem swap_hexagon₂ :
    RespectsSecondHexagon (braided k G) (idHomomorphism k G) swapHalfBraiding swapU
      swapTensorLift := by
  intro A B D
  unfold centralHexagonC centralHexagonD TensorComparison.ωStar hexagonCell swapU
    Pseudofunctor.mapComp₃ TensorAssociator.tensorNat tensorFamily
  dsimp only [idHomomorphism, MonoidalHomomorphism.ofData, SymBicatId.monoidalId, SymBicatId.chi,
    SymBicatId.chiHom, SymBicatId.lhs, SymBicatId.rhs, braided, untwisted, monoidal,
    swapHalfBraiding_app, Pseudofunctor.id, Pseudofunctor.comp, Pseudofunctor.prod,
    PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.comp,
    PrelaxFunctorStruct.comp,
    Prefunctor.comp, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso,
    tensorComparisonNat, SymBicatId.omega]
  refine @eq_of_isPlain _ _ _ _ _ _ _ ?_ _ _ ?_ ?_
  · repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  all_goals repeat' first
    | infer_instance
    | refine @isPlain_trans _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @isPlain_symm _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerLeftIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_whiskerRightIso _ _ _ _ _ _ _ _ _ _ ?_
    | refine @isPlain_tensorHomIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | exact isPlain_bNat _ _
    | exact isPlain_hexR _ _ _
    | exact isPlain_hexS _ _ _
    | exact isPlain_refl _
    | exact isPlain_swapTensorLift _ _ _
    | exact isPlain_assocCounitIso _ _ _
    | exact isPlain_assocUnitIso _ _ _
    | exact isPlain_tensorIdIso _ _
    | exact isPlain_associator _ _ _
    | exact isPlain_leftUnitor _
    | exact isPlain_rightUnitor _

variable (k G) in
/-- The identity of `2Vect_G`, lifted to its Drinfeld centre by the exchange of summands. -/
def swapCentral : CentralHomomorphism (braided k G) (untwisted k G) where
  toMonoidalHomomorphism := idHomomorphism k G
  halfBraiding := swapHalfBraiding
  cell f := swapCell f
  cell_natural f := swapCell_natural f
  cell_monoidal f := swapCell_monoidal f
  cell_map₂ η := swapCell_map₂ η
  cell_id a := swapCell_id a
  cell_comp f g := swapCell_comp f g
  tensorLift := swapTensorLift
  tensorLift_natural := swapTensorLift_natural
  tensorLift_monoidal := swapTensorLift_monoidal
  tensorLift_square f g := swapTensorLift_square f g
  tensorLift_assoc := swapTensorLift_assoc
  liftsUnit := LiftLaws.liftsUnit ⟨swapCell_natural, swapCell_monoidal, swapCell_map₂, swapCell_id,
    swapCell_comp, swapTensorLift_natural, swapTensorLift_monoidal, swapTensorLift_square,
    swapTensorLift_assoc⟩
  u := swapU
  u_naturality {_ _ _ _} f g := by
    have h : (idHomomorphism k G).toPseudofunctor.mapSquare ((swapBraiding k G).bNat f g) =
        (swapBraiding k G).bNat f g := Iso.ext ((Category.id_comp _).trans (Category.comp_id _))
    refine Eq.trans ?_ (swapU_naturality f g)
    exact congrArg (fun e => (tensorAssociator k G).tensorHom f g ◁ _ ≫ (pasteNat _ e).hom) h
  u_comm := swapU_comm
  hexagon₁ := swap_hexagon₁
  hexagon₂ := swap_hexagon₂

end HigherFusion.GradedTwoVect

end
