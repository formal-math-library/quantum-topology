/-
Free generators in the composites of a pairing with a product of a free bimodule category.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeComposite
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeExternal
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective

/-!
# Free generators along a pairing

Let `T` present `E` as the product of `X` and `Y` and let `K` be a bimodule category between `E`
and `Vect` with an object on which each of `X` and `Y` acts simply transitively. Composing `K`
with the product of a regular bimodule category and a free one again gives a free module
category: this is one half of a zigzag evaluated at a regular module.

* `FusionFieldTheory.Dualizable.exists_actionRight_pairing_fst`,
  `FusionFieldTheory.Dualizable.exists_actionRight_pairing_snd`: pairings to `Vect`.
* `FusionFieldTheory.Dualizable.exists_actionLeft_copairing_fst`,
  `FusionFieldTheory.Dualizable.exists_actionLeft_copairing_snd`: pairings from `Vect`.
* `FusionFieldTheory.Dualizable.exists_actionRight_of_external_unit_fst` and its three variants:
  a unit factor does not affect freeness.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- At the unit object the two regular actions of a tensor category agree. -/
noncomputable def regularActionIso (C : FinTensorCat.{w, w, w + 1} k) :
    MonoidalLeftAction.actionRight C.carrier
        ((𝟙_ C.carrier : C.carrier) : (FinBimodCat.regular C).carrier) ≅
      MonoidalRightAction.actionLeft C.carrier
        ((𝟙_ C.carrier : C.carrier) : (FinBimodCat.regular C).carrier) :=
  rightUnitorNatIso C.carrier ≪≫ (leftUnitorNatIso C.carrier).symm

/-- The regular module category is free on the unit on the right. -/
theorem isEquivalence_actionLeft_regular (C : FinTensorCat.{w, w, w + 1} k) :
    (MonoidalRightAction.actionLeft C.carrier
      ((𝟙_ C.carrier : C.carrier) : (FinBimodCat.regular C).carrier)).IsEquivalence :=
  Functor.isEquivalence_of_iso (leftUnitorNatIso C.carrier).symm

variable {A B : FinTensorCat.{w, w, w + 1} k}

/-- An equivalence of bimodule categories carries free generators on the left to such. -/
theorem exists_actionRight_of_equivalence {M N : FinBimodCat k A B}
    (e : Bicategory.Equivalence M N) (m : M.carrier)
    [(MonoidalLeftAction.actionRight A.carrier m).IsEquivalence] :
    ∃ n : N.carrier, (MonoidalLeftAction.actionRight A.carrier n).IsEquivalence := by
  have := FinBimodCat.isEquivalence_of_equivalence e
  exact ⟨e.hom.toFunctor.obj m,
    Functor.isEquivalence_of_iso (actionRightImageIso e.hom.toFunctor m).symm⟩

/-- An equivalence of bimodule categories carries free generators on the right to such. -/
theorem exists_actionLeft_of_equivalence {M N : FinBimodCat k A B}
    (e : Bicategory.Equivalence M N) (m : M.carrier)
    [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence] :
    ∃ n : N.carrier, (MonoidalRightAction.actionLeft B.carrier n).IsEquivalence := by
  have := FinBimodCat.isEquivalence_of_equivalence e
  exact ⟨e.hom.toFunctor.obj m,
    Functor.isEquivalence_of_iso (actionLeftImageIso e.hom.toFunctor m).symm⟩

section Unit

variable {A' B' : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B}
  {R : FinBimodCat k A' B'}

/-- A bimodule category is free on the left when its product with the unit one is, the unit
being the second factor. -/
theorem exists_actionRight_of_external_unit_snd {TA : FinTensorCat.Product A (FinTensorCat.vect k)
    A'}
    {TB : FinTensorCat.Product B (FinTensorCat.vect k) B'}
    (Z : FinBimodCat.ExternalProduct M (FinBimodCat.regular (FinTensorCat.vect k)) TA TB R) (r :
        R.carrier)
    [(MonoidalLeftAction.actionRight A'.carrier r).IsEquivalence] :
    ∃ m : M.carrier, (MonoidalLeftAction.actionRight A.carrier m).IsEquivalence := by
  let o : (FinBimodCat.regular (FinTensorCat.vect k)).carrier := 𝟙_ (FinTensorCat.vect k).carrier
  let F := Z.functor.flip.obj o
  have : F.IsEquivalence := isEquivalence_flip_obj_unit Z.isDeligneTensorProduct
  have : ((Functor.curry.obj TA.functor).flip.obj (𝟙_ (FinTensorCat.vect k).carrier)).IsEquivalence
      :=
    isEquivalence_flip_obj_unit TA.isDeligneTensorProduct
  have i : (Functor.curry.obj TA.functor).flip.obj (𝟙_ (FinTensorCat.vect k).carrier) ⋙
        MonoidalLeftAction.actionRight A'.carrier (F.obj (F.objPreimage r)) ≅
      MonoidalLeftAction.actionRight A.carrier (F.objPreimage r) ⋙ F :=
    ((flipFunctor _ _ _).mapIso
      (externalLeftIso Z (F.objPreimage r) o).symm).app (𝟙_ (FinTensorCat.vect k).carrier) ≪≫
      Functor.isoWhiskerLeft _ (Z.functor.flip.mapIso
        (MonoidalLeftAction.actionUnitIso (C := (FinTensorCat.vect k).carrier) o))
  refine ⟨F.objPreimage r, ?_⟩
  have : (MonoidalLeftAction.actionRight A'.carrier (F.obj (F.objPreimage r))).IsEquivalence :=
    Functor.isEquivalence_of_iso
      ((MonoidalLeftAction.curriedAction A'.carrier R.carrier).flip.mapIso
        (F.objObjPreimageIso r).symm)
  have : (MonoidalLeftAction.actionRight A.carrier (F.objPreimage r) ⋙ F).IsEquivalence :=
    Functor.isEquivalence_of_iso i
  exact Functor.isEquivalence_of_comp_right _ F

/-- A bimodule category is free on the left when its product with the unit one is, the unit
being the first factor. -/
theorem exists_actionRight_of_external_unit_fst {TA : FinTensorCat.Product (FinTensorCat.vect k) A
    A'}
    {TB : FinTensorCat.Product (FinTensorCat.vect k) B B'}
    (Z : FinBimodCat.ExternalProduct (FinBimodCat.regular (FinTensorCat.vect k)) M TA TB R) (r :
        R.carrier)
    [(MonoidalLeftAction.actionRight A'.carrier r).IsEquivalence] :
    ∃ m : M.carrier, (MonoidalLeftAction.actionRight A.carrier m).IsEquivalence :=
  exists_actionRight_of_external_unit_snd Z.swap r

/-- A bimodule category is free on the right when its product with the unit one is, the unit
being the second factor. -/
theorem exists_actionLeft_of_external_unit_snd {TA : FinTensorCat.Product A (FinTensorCat.vect k)
    A'}
    {TB : FinTensorCat.Product B (FinTensorCat.vect k) B'}
    (Z : FinBimodCat.ExternalProduct M (FinBimodCat.regular (FinTensorCat.vect k)) TA TB R) (r :
        R.carrier)
    [(MonoidalRightAction.actionLeft B'.carrier r).IsEquivalence] :
    ∃ m : M.carrier, (MonoidalRightAction.actionLeft B.carrier m).IsEquivalence := by
  let o : (FinBimodCat.regular (FinTensorCat.vect k)).carrier := 𝟙_ (FinTensorCat.vect k).carrier
  let F := Z.functor.flip.obj o
  have : F.IsEquivalence := isEquivalence_flip_obj_unit Z.isDeligneTensorProduct
  have : ((Functor.curry.obj TB.functor).flip.obj (𝟙_ (FinTensorCat.vect k).carrier)).IsEquivalence
      :=
    isEquivalence_flip_obj_unit TB.isDeligneTensorProduct
  have i : (Functor.curry.obj TB.functor).flip.obj (𝟙_ (FinTensorCat.vect k).carrier) ⋙
        MonoidalRightAction.actionLeft B'.carrier (F.obj (F.objPreimage r)) ≅
      MonoidalRightAction.actionLeft B.carrier (F.objPreimage r) ⋙ F :=
    ((flipFunctor _ _ _).mapIso
      (externalRightIso Z (F.objPreimage r) o).symm).app (𝟙_ (FinTensorCat.vect k).carrier) ≪≫
      Functor.isoWhiskerLeft _ (Z.functor.flip.mapIso
        (MonoidalRightAction.actionUnitIso (C := (FinTensorCat.vect k).carrier) o))
  refine ⟨F.objPreimage r, ?_⟩
  have : (MonoidalRightAction.actionLeft B'.carrier (F.obj (F.objPreimage r))).IsEquivalence :=
    Functor.isEquivalence_of_iso
      ((MonoidalRightAction.curriedAction B'.carrier R.carrier).flip.mapIso
        (F.objObjPreimageIso r).symm)
  have : (MonoidalRightAction.actionLeft B.carrier (F.objPreimage r) ⋙ F).IsEquivalence :=
    Functor.isEquivalence_of_iso i
  exact Functor.isEquivalence_of_comp_right _ F

/-- A bimodule category is free on the right when its product with the unit one is, the unit
being the first factor. -/
theorem exists_actionLeft_of_external_unit_fst {TA : FinTensorCat.Product (FinTensorCat.vect k) A
    A'}
    {TB : FinTensorCat.Product (FinTensorCat.vect k) B B'}
    (Z : FinBimodCat.ExternalProduct (FinBimodCat.regular (FinTensorCat.vect k)) M TA TB R) (r :
        R.carrier)
    [(MonoidalRightAction.actionLeft B'.carrier r).IsEquivalence] :
    ∃ m : M.carrier, (MonoidalRightAction.actionLeft B.carrier m).IsEquivalence :=
  exists_actionLeft_of_external_unit_snd Z.swap r

variable {X Y E : FinTensorCat.{w, w, w + 1} k}

/-- The product of the regular bimodule category of `Y` and a module category free on the right
composes with a pairing on `Y ⊠ X` to a module category free on the left. -/
theorem exists_actionRight_pairing_fst {T : FinTensorCat.Product Y X E}
    {TA : FinTensorCat.Product Y (FinTensorCat.vect k) A'} {U : FinBimodCat k (FinTensorCat.vect k)
        X} (u : U.carrier)
    [(MonoidalRightAction.actionLeft X.carrier u).IsEquivalence] {R : FinBimodCat k A' E}
    (Z : FinBimodCat.ExternalProduct (FinBimodCat.regular Y) U TA T R) {K : FinBimodCat k E
        (FinTensorCat.vect k)}
    (n : K.carrier)
    (h : ((Functor.curry.obj T.functor).flip.obj (𝟙_ X.carrier) ⋙
      MonoidalLeftAction.actionRight E.carrier n).IsEquivalence)
    {L : FinBimodCat k A' (FinTensorCat.vect k)} (c : FinBimodCat.Composite R K L) :
    ∃ l : L.carrier, (MonoidalLeftAction.actionRight A'.carrier l).IsEquivalence := by
  let o : (FinBimodCat.regular Y).carrier := 𝟙_ Y.carrier
  have : (MonoidalRightAction.actionLeft Y.carrier o).IsEquivalence :=
    isEquivalence_actionLeft_regular Y
  have := isEquivalence_actionLeft_external Z o u
  have : ((Functor.curry.obj TA.functor).flip.obj (𝟙_ (FinTensorCat.vect k).carrier)).IsEquivalence
      :=
    isEquivalence_flip_obj_unit TA.isDeligneTensorProduct
  exact ⟨_, isEquivalence_actionRight_composite c ((Z.functor.obj o).obj u) n
    ((Functor.curry.obj TA.functor).flip.obj (𝟙_ (FinTensorCat.vect k).carrier))
    ((Functor.curry.obj T.functor).flip.obj (𝟙_ X.carrier))
    (((flipFunctor _ _ _).mapIso (externalLeftIso Z o u).symm).app (𝟙_ (FinTensorCat.vect
        k).carrier) ≪≫
      Functor.isoWhiskerRight (regularActionIso Y) (Z.functor.flip.obj (𝟙_ (FinTensorCat.vect
          k).carrier ⊙ₗ u)) ≪≫
      Functor.isoWhiskerLeft _ (Z.functor.flip.mapIso
        (MonoidalLeftAction.actionUnitIso (C := (FinTensorCat.vect k).carrier) u ≪≫
          (MonoidalRightAction.actionUnitIso (C := X.carrier) u).symm)) ≪≫
      ((flipFunctor _ _ _).mapIso (externalRightIso Z o u)).app (𝟙_ X.carrier)) h⟩

/-- The product of a module category free on the right and the regular bimodule category of `X`
composes with a pairing on `Y ⊠ X` to a module category free on the left. -/
theorem exists_actionRight_pairing_snd {T : FinTensorCat.Product Y X E}
    {TA : FinTensorCat.Product (FinTensorCat.vect k) X A'} {U : FinBimodCat k (FinTensorCat.vect k)
        Y} (u : U.carrier)
    [(MonoidalRightAction.actionLeft Y.carrier u).IsEquivalence] {R : FinBimodCat k A' E}
    (Z : FinBimodCat.ExternalProduct U (FinBimodCat.regular X) TA T R) {K : FinBimodCat k E
        (FinTensorCat.vect k)}
    (n : K.carrier)
    (h : ((Functor.curry.obj T.functor).obj (𝟙_ Y.carrier) ⋙
      MonoidalLeftAction.actionRight E.carrier n).IsEquivalence)
    {L : FinBimodCat k A' (FinTensorCat.vect k)} (c : FinBimodCat.Composite R K L) :
    ∃ l : L.carrier, (MonoidalLeftAction.actionRight A'.carrier l).IsEquivalence :=
  exists_actionRight_pairing_fst u Z.swap n h c

/-- A copairing on `X ⊠ Y` composes with the product of the regular bimodule category of `X` and
a module category free on the left to a module category free on the right. -/
theorem exists_actionLeft_copairing_fst {T : FinTensorCat.Product X Y E}
    {TB : FinTensorCat.Product X (FinTensorCat.vect k) B'} {G : FinBimodCat k Y (FinTensorCat.vect
        k)} (g : G.carrier)
    [(MonoidalLeftAction.actionRight Y.carrier g).IsEquivalence] {R : FinBimodCat k E B'}
    (Z : FinBimodCat.ExternalProduct (FinBimodCat.regular X) G T TB R) {K : FinBimodCat k
        (FinTensorCat.vect k) E}
    (m : K.carrier)
    (h : ((Functor.curry.obj T.functor).flip.obj (𝟙_ Y.carrier) ⋙
      MonoidalRightAction.actionLeft E.carrier m).IsEquivalence)
    {Q : FinBimodCat k (FinTensorCat.vect k) B'} (c : FinBimodCat.Composite K R Q) :
    ∃ q : Q.carrier, (MonoidalRightAction.actionLeft B'.carrier q).IsEquivalence := by
  let o : (FinBimodCat.regular X).carrier := 𝟙_ X.carrier
  have : (MonoidalLeftAction.actionRight X.carrier o).IsEquivalence :=
    FusionFieldTheory.isEquivalence_actionRight_regular X
  have := FusionFieldTheory.isEquivalence_actionRight_externalProduct Z o g
  have : ((Functor.curry.obj TB.functor).flip.obj (𝟙_ (FinTensorCat.vect k).carrier)).IsEquivalence
      :=
    isEquivalence_flip_obj_unit TB.isDeligneTensorProduct
  exact ⟨_, isEquivalence_actionLeft_composite c m ((Z.functor.obj o).obj g)
    ((Functor.curry.obj TB.functor).flip.obj (𝟙_ (FinTensorCat.vect k).carrier))
    ((Functor.curry.obj T.functor).flip.obj (𝟙_ Y.carrier))
    (((flipFunctor _ _ _).mapIso (externalRightIso Z o g).symm).app (𝟙_ (FinTensorCat.vect
        k).carrier) ≪≫
      Functor.isoWhiskerRight (regularActionIso X).symm
        (Z.functor.flip.obj (g ⊙ᵣ 𝟙_ (FinTensorCat.vect k).carrier)) ≪≫
      Functor.isoWhiskerLeft _ (Z.functor.flip.mapIso
        (MonoidalRightAction.actionUnitIso (C := (FinTensorCat.vect k).carrier) g ≪≫
          (MonoidalLeftAction.actionUnitIso (C := Y.carrier) g).symm)) ≪≫
      ((flipFunctor _ _ _).mapIso (externalLeftIso Z o g)).app (𝟙_ Y.carrier)) h⟩

/-- A copairing on `X ⊠ Y` composes with the product of a module category free on the left and
the regular bimodule category of `Y` to a module category free on the right. -/
theorem exists_actionLeft_copairing_snd {T : FinTensorCat.Product X Y E}
    {TB : FinTensorCat.Product (FinTensorCat.vect k) Y B'} {G : FinBimodCat k X (FinTensorCat.vect
        k)} (g : G.carrier)
    [(MonoidalLeftAction.actionRight X.carrier g).IsEquivalence] {R : FinBimodCat k E B'}
    (Z : FinBimodCat.ExternalProduct G (FinBimodCat.regular Y) T TB R) {K : FinBimodCat k
        (FinTensorCat.vect k) E}
    (m : K.carrier)
    (h : ((Functor.curry.obj T.functor).obj (𝟙_ X.carrier) ⋙
      MonoidalRightAction.actionLeft E.carrier m).IsEquivalence)
    {Q : FinBimodCat k (FinTensorCat.vect k) B'} (c : FinBimodCat.Composite K R Q) :
    ∃ q : Q.carrier, (MonoidalRightAction.actionLeft B'.carrier q).IsEquivalence :=
  exists_actionLeft_copairing_fst g Z.swap m h c

end Unit

end FusionFieldTheory.Dualizable
