import Canon.Lemmas.TensorCat.Suspension.TwoUnitors
import Canon.TensorCat.Suspension.Basic

/-!
# The constraints of chosen products and the lineators

The reassociation and the unitors of chosen products of module categories commute with the
lineators in each variable, hence with the isomorphisms moving an acting object from one variable
to the next.

## Main results

* `FurtherTheory.Suspension.boxAssoc_lin_fst`, `boxAssoc_bal_fst`, `boxAssoc_bal_snd`: the
  reassociation.
* `FurtherTheory.Suspension.boxLeft_lin`, `boxLeft_bal`, `boxRight_lin`, `boxRight_bal`: the
  unitors.
* `FurtherTheory.Suspension.boxAssocIso`, `boxLeftIso`, `boxRightIso`: the reassociation and the
  unitors as isomorphisms of functors of several variables.
* `FurtherTheory.Suspension.hasProductConstraints`: the associator, the unit and the unitors of the
  monoidal bicategory of chosen products are those of its product.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear
open TensorCat.Suspension TensorCat.Suspension.Products CategoryTheory.SemisimpleModuleCat
open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherTheory.Suspension

section Associator

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  (P : Products.{w, v, u} k A) {X Y Z : SemisimpleModuleCat.{v, u} k A}

/-- The lineator of the first variable of a chosen product. -/
abbrev linFst (X Y : SemisimpleModuleCat.{v, u} k A) (x : X.carrier) (y : Y.carrier) (c : A) :
    P.pure (x ⊙ᵣ c) y ≅ P.pure x y ⊙ᵣ c :=
  (P.pairing X Y).lin (.inl ()) (x, y) c

/-- The lineator of the second variable of a chosen product. -/
abbrev linSnd (X Y : SemisimpleModuleCat.{v, u} k A) (x : X.carrier) (y : Y.carrier) (c : A) :
    P.pure x (y ⊙ᵣ c) ≅ P.pure x y ⊙ᵣ c :=
  (P.pairing X Y).lin (.inr ()) (x, y) c

/-- The isomorphism moving an acting object into the second variable of a chosen product. -/
abbrev moveHom (X Y : SemisimpleModuleCat.{v, u} k A) (x : X.carrier) (c : A) (y : Y.carrier) :
    P.pure (x ⊙ᵣ c) y ⟶ P.pure x (y ⊙ᵣ c) :=
  (linFst P X Y x y c).hom ≫ (linSnd P X Y x y c).inv

/-- Moving and then taking out of the second variable is taking out of the first. -/
theorem moveHom_linSnd (x : X.carrier) (c : A) (y : Y.carrier) :
    moveHom P X Y x c y ≫ (linSnd P X Y x y c).hom = (linFst P X Y x y c).hom := by
  simp [moveHom]

/-- The reassociation commutes with the lineators of the first variable. -/
theorem boxAssoc_lin_fst (x : X.carrier) (y : Y.carrier) (z : Z.carrier) (c : A) :
    (P.assocHom X Y Z).functor.map (P.pureHom (linFst P X Y x y c).hom (𝟙 z) ≫
          (linFst P (P.obj X Y) Z (P.pure x y) z c).hom) ≫
        δᵣ (P.assocHom X Y Z).functor _ c ≫ (P.boxAssoc x y z).hom ⊵ᵣ c =
      (P.boxAssoc (x ⊙ᵣ c) y z).hom ≫ (linFst P X (P.obj Y Z) x (P.pure y z) c).hom := by
  have h : (P.boxAssoc (x ⊙ᵣ c) y z).hom ≫
        P.pureHom (𝟙 (x ⊙ᵣ c)) (P.pureHom (𝟙 y) (𝟙 z)) ≫
        P.pureHom (𝟙 (x ⊙ᵣ c)) (P.pureHom (𝟙 y) (𝟙 z)) ≫
            (linFst P X (P.obj Y Z) x (P.pure y z) c).hom =
      ((P.assocHom X Y Z).functor.map
          (P.pureHom (P.pureHom (𝟙 (x ⊙ᵣ c)) (𝟙 y) ≫ (linFst P X Y x y c).hom) (𝟙 z) ≫
            (linFst P (P.obj X Y) Z (P.pure x y) z c).hom) ≫
          δᵣ (P.assocHom X Y Z).functor _ c) ≫ (P.boxAssoc x y z).hom ⊵ᵣ c :=
    (P.assocHomIso X Y Z).hom.comm (.inl (.inl ())) ((x, y), z) c
  simp only [pureHom_id, Category.id_comp, Category.assoc] at h
  exact h.symm

/-- The reassociation commutes with the lineators of the middle variable. -/
theorem boxAssoc_lin_snd (x : X.carrier) (y : Y.carrier) (z : Z.carrier) (c : A) :
    (P.assocHom X Y Z).functor.map (P.pureHom (linSnd P X Y x y c).hom (𝟙 z) ≫
          (linFst P (P.obj X Y) Z (P.pure x y) z c).hom) ≫
        δᵣ (P.assocHom X Y Z).functor _ c ≫ (P.boxAssoc x y z).hom ⊵ᵣ c =
      (P.boxAssoc x (y ⊙ᵣ c) z).hom ≫ P.pureHom (𝟙 x) (linFst P Y Z y z c).hom ≫
        (linSnd P X (P.obj Y Z) x (P.pure y z) c).hom := by
  have h : (P.boxAssoc x (y ⊙ᵣ c) z).hom ≫
        P.pureHom (𝟙 x) (P.pureHom (𝟙 (y ⊙ᵣ c)) (𝟙 z)) ≫
        P.pureHom (𝟙 x) (P.pureHom (𝟙 (y ⊙ᵣ c)) (𝟙 z) ≫ (linFst P Y Z y z c).hom) ≫
          (linSnd P X (P.obj Y Z) x (P.pure y z) c).hom =
      ((P.assocHom X Y Z).functor.map
          (P.pureHom (P.pureHom (𝟙 x) (𝟙 (y ⊙ᵣ c)) ≫ (linSnd P X Y x y c).hom) (𝟙 z) ≫
            (linFst P (P.obj X Y) Z (P.pure x y) z c).hom) ≫
          δᵣ (P.assocHom X Y Z).functor _ c) ≫ (P.boxAssoc x y z).hom ⊵ᵣ c :=
    (P.assocHomIso X Y Z).hom.comm (.inl (.inr ())) ((x, y), z) c
  simp only [pureHom_id, Category.id_comp, Category.assoc] at h
  exact h.symm

/-- The reassociation commutes with the lineators of the last variable. -/
theorem boxAssoc_lin_last (x : X.carrier) (y : Y.carrier) (z : Z.carrier) (c : A) :
    (P.assocHom X Y Z).functor.map (linSnd P (P.obj X Y) Z (P.pure x y) z c).hom ≫
        δᵣ (P.assocHom X Y Z).functor _ c ≫ (P.boxAssoc x y z).hom ⊵ᵣ c =
      (P.boxAssoc x y (z ⊙ᵣ c)).hom ≫ P.pureHom (𝟙 x) (linSnd P Y Z y z c).hom ≫
        (linSnd P X (P.obj Y Z) x (P.pure y z) c).hom := by
  have h : (P.boxAssoc x y (z ⊙ᵣ c)).hom ≫
        P.pureHom (𝟙 x) (P.pureHom (𝟙 y) (𝟙 (z ⊙ᵣ c))) ≫
        P.pureHom (𝟙 x) (P.pureHom (𝟙 y) (𝟙 (z ⊙ᵣ c)) ≫ (linSnd P Y Z y z c).hom) ≫
          (linSnd P X (P.obj Y Z) x (P.pure y z) c).hom =
      ((P.assocHom X Y Z).functor.map
          (P.pureHom (𝟙 (P.pure x y)) (𝟙 (z ⊙ᵣ c)) ≫
            (linSnd P (P.obj X Y) Z (P.pure x y) z c).hom) ≫
          δᵣ (P.assocHom X Y Z).functor _ c) ≫ (P.boxAssoc x y z).hom ⊵ᵣ c :=
    (P.assocHomIso X Y Z).hom.comm (.inr ()) ((x, y), z) c
  simp only [pureHom_id, Category.id_comp, Category.assoc] at h
  exact h.symm

/-- The reassociation commutes with moving an acting object from the first variable into the
second. -/
theorem boxAssoc_bal_fst (x : X.carrier) (c : A) (y : Y.carrier) (z : Z.carrier) :
    (P.assocHom X Y Z).functor.map (P.pureHom (moveHom P X Y x c y) (𝟙 z)) ≫
        (P.boxAssoc x (y ⊙ᵣ c) z).hom ≫ P.pureHom (𝟙 x) (linFst P Y Z y z c).hom =
      (P.boxAssoc (x ⊙ᵣ c) y z).hom ≫ moveHom P X (P.obj Y Z) x c (P.pure y z) := by
  rw [← cancel_mono (linSnd P X (P.obj Y Z) x (P.pure y z) c).hom]
  simp only [Category.assoc, moveHom, Iso.inv_hom_id, Category.comp_id]
  rw [← boxAssoc_lin_fst, ← boxAssoc_lin_snd, ← Functor.map_comp_assoc]
  simp only [pureHom_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The reassociation commutes with moving an acting object from the middle variable into the
last. -/
theorem boxAssoc_bal_snd (x : X.carrier) (c : A) (y : Y.carrier) (z : Z.carrier) :
    (P.assocHom X Y Z).functor.map (P.pureHom (linFst P X Y x y c).hom (𝟙 z) ≫
          moveHom P (P.obj X Y) Z (P.pure x y) c z) ≫ (P.boxAssoc x y (z ⊙ᵣ c)).hom =
      (P.assocHom X Y Z).functor.map (P.pureHom (moveHom P X Y x c y) (𝟙 z)) ≫
        (P.boxAssoc x (y ⊙ᵣ c) z).hom ≫ P.pureHom (𝟙 x) (moveHom P Y Z y c z) := by
  rw [← cancel_mono (P.pureIso (Iso.refl x) (linSnd P Y Z y z c) ≪≫
    linSnd P X (P.obj Y Z) x (P.pure y z) c).hom]
  simp only [Iso.trans_hom, pureIso_hom, Iso.refl_hom, Category.assoc, pureHom_comp_assoc,
    Category.comp_id, moveHom, Iso.inv_hom_id]
  rw [← boxAssoc_lin_last, ← boxAssoc_lin_snd, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [pureHom_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Associator

section Unitors

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [TensorCat.IsFiniteAbelian k A]
  [TensorCat.IsSemisimple A] [BraidedCategory A]
  (P : Products.{w, v, u} k A) {X T : SemisimpleModuleCat.{v, u} k A}

/-- In a crossed pairing with the regular module category the comparison with the slice at the
unit passes an acting object across the regular variable by the exchange. -/
theorem regularIso_lin_inl {q : Pairing X (regular k A) T} (h : q.Crossed) (x : X.carrier)
    (a : A) (c : A) :
    (q.regularIso (x ⊙ᵣ c) a).hom ≫ (q.lin (.inl ()) (x, 𝟙_ A) c).hom ⊵ᵣ a ≫
        (swap (q.functor.obj (x, 𝟙_ A)) c a).hom =
      (q.lin (.inl ()) (x, a) c).hom ≫ (q.regularIso x a).hom ⊵ᵣ c := by
  have hn : q.functor.map (X := (x ⊙ᵣ c, a)) (Y := (x ⊙ᵣ c, 𝟙_ A ⊗ a))
      ((𝟙 x) ⊵ᵣ c, (λ_ a).inv) ≫ (q.lin (.inl ()) (x, 𝟙_ A ⊗ a) c).hom =
      (q.lin (.inl ()) (x, a) c).hom ≫
        q.functor.map (X := (x, a)) (Y := (x, 𝟙_ A ⊗ a)) (𝟙 x, (λ_ a).inv) ⊵ᵣ c :=
    q.lin_natural (.inl ()) (i := (x, a)) (i' := (x, 𝟙_ A ⊗ a)) (𝟙 x, (λ_ a).inv) c
  rw [id_actionHomLeft] at hn
  simp only [Multi.regularIso, Iso.trans_hom, Functor.mapIso_hom, comp_actionHomLeft,
    Category.assoc]
  refine (congrArg (_ ≫ ·) (h () () x (𝟙_ A) c a)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))

/-- The left unitor commutes with the lineator of the regular variable. -/
theorem boxLeft_lin (b a : A) (x : X.carrier) :
    (P.leftHom X).functor.map (linFst P (regular k A) X b x a).hom ≫
        δᵣ (P.leftHom X).functor _ a ≫ (P.boxLeft b x).hom ⊵ᵣ a =
      (P.boxLeft (b ⊗ a) x).hom ≫ (αᵣ x b a).hom := by
  have h : ((P.leftHom X).functor.map (linFst P (regular k A) X b x a).hom ≫
        δᵣ (P.leftHom X).functor _ a) ≫
        ((Multi.pushObj (P.leftHom X) (P.pairing (regular k A) X)).flip.regularIso x b).hom ⊵ᵣ a =
      ((Multi.pushObj (P.leftHom X) (P.pairing (regular k A) X)).flip.regularIso x (b ⊗ a)).hom ≫
        (αᵣ ((P.leftHom X).functor.obj (P.pure (X := regular k A) (𝟙_ A) x)) b a).hom :=
    (Multi.pushObj (P.leftHom X) (P.pairing (regular k A) X)).flip.regularIso_tensor x b a
  simp only [Products.boxLeft, Iso.trans_hom, Functor.mapIso_hom, comp_actionHomLeft,
    Category.assoc] at h ⊢
  rw [reassoc_of% h]
  refine congrArg (_ ≫ ·) ?_
  change _ ≫ ((P.boxLeftOne x).hom ⊵ᵣ b) ⊵ᵣ a = (P.boxLeftOne x).hom ⊵ᵣ (b ⊗ a) ≫ _
  simp

/-- The right unitor commutes with the lineator of the regular variable. -/
theorem boxRight_lin_regular (x : X.carrier) (b a : A) :
    (P.rightHom X).functor.map (linSnd P X (regular k A) x b a).hom ≫
        δᵣ (P.rightHom X).functor _ a ≫ (P.boxRight x b).hom ⊵ᵣ a =
      (P.boxRight x (b ⊗ a)).hom ≫ (αᵣ x b a).hom := by
  have h : ((P.rightHom X).functor.map (linSnd P X (regular k A) x b a).hom ≫
        δᵣ (P.rightHom X).functor _ a) ≫
        ((Multi.pushObj (P.rightHom X) (P.pairing X (regular k A))).regularIso x b).hom ⊵ᵣ a =
      ((Multi.pushObj (P.rightHom X) (P.pairing X (regular k A))).regularIso x (b ⊗ a)).hom ≫
        (αᵣ ((P.rightHom X).functor.obj (P.pure (Y := regular k A) x (𝟙_ A))) b a).hom :=
    (Multi.pushObj (P.rightHom X) (P.pairing X (regular k A))).regularIso_tensor x b a
  simp only [Products.boxRight, Iso.trans_hom, Functor.mapIso_hom, comp_actionHomLeft,
    Category.assoc] at h ⊢
  rw [reassoc_of% h]
  refine congrArg (_ ≫ ·) ?_
  change _ ≫ ((P.boxRightOne x).hom ⊵ᵣ b) ⊵ᵣ a = (P.boxRightOne x).hom ⊵ᵣ (b ⊗ a) ≫ _
  simp

/-- The right unitor commutes with the lineator of the variable of the module category. -/
theorem boxRight_lin (x : X.carrier) (b a : A) :
    (P.rightHom X).functor.map (linFst P X (regular k A) x b a).hom ≫
        δᵣ (P.rightHom X).functor _ a ≫ (P.boxRight x b).hom ⊵ᵣ a =
      (P.boxRight (x ⊙ᵣ a) b).hom ≫ (swap x a b).hom := by
  have h := regularIso_lin_inl (((P.isUniversal X (regular k A)).crossed).pushObj (P.rightHom X))
    x b a
  have h₁ : (P.boxRightOne (x ⊙ᵣ a)).hom ≫ 𝟙 _ =
      ((P.rightHom X).functor.map (linFst P X (regular k A) x (𝟙_ A) a).hom ≫
        δᵣ (P.rightHom X).functor _ a) ≫ (P.boxRightOne x).hom ⊵ᵣ a :=
    (P.rightHomIso X).hom.comm () x a
  rw [Category.comp_id] at h₁
  simp only [Products.boxRight, Iso.trans_hom, Functor.mapIso_hom, comp_actionHomLeft,
    Category.assoc]
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans ?_
  refine ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans h.symm)).trans ?_)
  rw [h₁]
  simp only [curriedAction, comp_actionHomLeft, Category.assoc]
  rw [swap_naturality]
  refine congrArg (_ ≫ ·) ?_
  change ((P.rightHom X).functor.map (linFst P X (regular k A) x (𝟙_ A) a).hom ≫
      δᵣ (P.rightHom X).functor _ a) ⊵ᵣ b ≫ _ = _
  rw [comp_actionHomLeft, Category.assoc]
  rfl

/-- The left unitor commutes with the lineator of the variable of the module category. -/
theorem boxLeft_lin_module (b a : A) (x : X.carrier) :
    (P.leftHom X).functor.map (linSnd P (regular k A) X b x a).hom ≫
        δᵣ (P.leftHom X).functor _ a ≫ (P.boxLeft b x).hom ⊵ᵣ a =
      (P.boxLeft b (x ⊙ᵣ a)).hom ≫ (swap x b a).inv := by
  have h := @regularIso_lin_inl k _ A _ _ _ _ _ _ _ _ (reverseBraiding A) X X
    (Multi.pushObj (P.leftHom X) (P.pairing (regular k A) X)).flip
    (((P.isUniversal (regular k A) X).crossed.pushObj (P.leftHom X)).flip) x b a
  rw [swap_reverseBraiding] at h
  have h₁ : (P.boxLeftOne (x ⊙ᵣ a)).hom ≫ 𝟙 _ =
      ((P.leftHom X).functor.map (linSnd P (regular k A) X (𝟙_ A) x a).hom ≫
        δᵣ (P.leftHom X).functor _ a) ≫ (P.boxLeftOne x).hom ⊵ᵣ a :=
    (P.leftHomIso X).hom.comm () x a
  rw [Category.comp_id] at h₁
  simp only [Products.boxLeft, Iso.trans_hom, Functor.mapIso_hom, comp_actionHomLeft,
    Category.assoc]
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans ?_
  refine ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans h.symm)).trans ?_)
  rw [h₁]
  simp only [curriedAction, comp_actionHomLeft, Category.assoc, Iso.symm_hom]
  rw [← cancel_mono (swap x b a).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, swap_naturality,
    Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  change ((P.leftHom X).functor.map (linSnd P (regular k A) X (𝟙_ A) x a).hom ≫
      δᵣ (P.leftHom X).functor _ a) ⊵ᵣ b ≫ _ = _
  rw [comp_actionHomLeft, Category.assoc]

/-- The left unitor commutes with moving an acting object from the regular variable into the
other. -/
theorem boxLeft_bal (b c : A) (x : X.carrier) :
    (P.leftHom X).functor.map (moveHom P (regular k A) X b c x) ≫ (P.boxLeft b (x ⊙ᵣ c)).hom =
      (P.boxLeft (b ⊗ c) x).hom ≫ x ⊴ᵣ (β_ c b).inv ≫ (αᵣ x c b).hom := by
  rw [← cancel_mono (swap x b c).inv]
  simp only [Category.assoc]
  rw [← boxLeft_lin_module, ← Functor.map_comp_assoc, moveHom_linSnd, boxLeft_lin, swap_inv,
    Iso.hom_inv_id_assoc]
  simp [← actionHomRight_comp_assoc]

/-- The right unitor commutes with moving an acting object from the other variable into the
regular one. -/
theorem boxRight_bal (x : X.carrier) (b c : A) :
    (P.rightHom X).functor.map (moveHom P X (regular k A) x c b) ≫ (P.boxRight x (b ⊗ c)).hom =
      (P.boxRight (x ⊙ᵣ c) b).hom ≫ (αᵣ x c b).inv ≫ x ⊴ᵣ (β_ b c).inv := by
  rw [← cancel_mono (αᵣ x b c).hom]
  simp only [Category.assoc]
  rw [← boxRight_lin_regular, ← Functor.map_comp_assoc, moveHom_linSnd, boxRight_lin, swap_hom]

/-- At the unit the left unitor is its comparison at `1 ⊠ x`. -/
theorem boxLeft_one (x : X.carrier) :
    (P.boxLeft (𝟙_ A) x).hom ≫ (ρᵣ x).hom = (P.boxLeftOne x).hom := by
  simp only [Products.boxLeft, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change _ ≫ (P.boxLeftOne x).hom ⊵ᵣ 𝟙_ A ≫ _ = _
  rw [← actionUnitIso_hom_naturality]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ (P.boxLeftOne x).hom)
      ((Multi.pushObj (P.leftHom X) (P.pairing (regular k A) X)).flip.regularIso_one x)).trans
      (Category.id_comp _))

/-- At the unit the right unitor is its comparison at `x ⊠ 1`. -/
theorem boxRight_one (x : X.carrier) :
    (P.boxRight x (𝟙_ A)).hom ≫ (ρᵣ x).hom = (P.boxRightOne x).hom := by
  simp only [Products.boxRight, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change _ ≫ (P.boxRightOne x).hom ⊵ᵣ 𝟙_ A ≫ _ = _
  rw [← actionUnitIso_hom_naturality]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ (P.boxRightOne x).hom)
      ((Multi.pushObj (P.rightHom X) (P.pairing X (regular k A))).regularIso_one x)).trans
      (Category.id_comp _))

/-- The naturality cell of the left unitor at the value at the unit. -/
theorem boxLeft_map {Y : SemisimpleModuleCat.{v, u} k A} (F : X ⟶ Y) (x : X.carrier) :
    (P.leftNatIso F).hom.1.app (P.pure (X := regular k A) (𝟙_ A) x) ≫
        F.functor.map ((P.boxLeft (𝟙_ A) x).hom ≫ (ρᵣ x).hom) =
      (P.leftHom Y).functor.map (P.boxMap (𝟙 (regular k A)) F (𝟙_ A) x).hom ≫
        (P.boxLeft (𝟙_ A) (F.functor.obj x)).hom ≫ (ρᵣ (F.functor.obj x)).hom := by
  rw [boxLeft_one, boxLeft_one]
  exact P.leftNatIso_app F x

/-- The naturality cell of the right unitor at the value at the unit. -/
theorem boxRight_map {Y : SemisimpleModuleCat.{v, u} k A} (F : X ⟶ Y) (x : X.carrier) :
    (P.rightNatIso F).hom.1.app (P.pure (Y := regular k A) x (𝟙_ A)) ≫
        F.functor.map ((P.boxRight x (𝟙_ A)).hom ≫ (ρᵣ x).hom) =
      (P.rightHom Y).functor.map (P.boxMap F (𝟙 (regular k A)) x (𝟙_ A)).hom ≫
        (P.boxRight (F.functor.obj x) (𝟙_ A)).hom ≫ (ρᵣ (F.functor.obj x)).hom := by
  rw [boxRight_one, boxRight_one]
  exact P.rightNatIso_app F x

end Unitors

section Opposite

/-! ### Over a monoidal opposite

A left module category over `B` is a right one over `Bᴹᵒᵖ`. -/

open MonoidalOpposite

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  [BraidedCategory B] [Preadditive Bᴹᵒᵖ] [Linear k Bᴹᵒᵖ] [MonoidalPreadditive Bᴹᵒᵖ]
  [MonoidalLinear k Bᴹᵒᵖ] (P : Products.{w, v, u} k Bᴹᵒᵖ)

/-- The reassociation as an isomorphism of functors of three variables. -/
def boxAssocIso (X Y Z : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    (Functor.postcompose₃.obj (P.assocHom X Y Z).functor).obj
        (bifunctorComp₁₂ (Functor.curry.obj (P.pairing X Y).functor)
          (Functor.curry.obj (P.pairing (P.obj X Y) Z).functor)) ≅
      bifunctorComp₂₃ (Functor.curry.obj (P.pairing X (P.obj Y Z)).functor)
        (Functor.curry.obj (P.pairing Y Z).functor) :=
  NatIso.ofComponents (fun x => NatIso.ofComponents (fun y =>
    NatIso.ofComponents (fun z => P.boxAssoc x y z) fun h => by
      have e := P.boxAssoc_natural (𝟙 x) (𝟙 y) h
      rwa [pureHom_id] at e) fun g => by
      ext z
      exact P.boxAssoc_natural (𝟙 x) g (𝟙 z)) fun f => by
      ext y z
      have e := P.boxAssoc_natural f (𝟙 y) (𝟙 z)
      rwa [pureHom_id] at e

/-- The reassociation commutes with the action through the first variable. -/
theorem boxAssoc_lineator (X Y Z : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (a : B) (x : X.carrier)
    (y : Y.carrier) (z : Z.carrier) :
    (P.assocHom X Y Z).functor.map (P.pureHom (linFst P X Y x y (mop a)).hom (𝟙 z) ≫
          (linFst P (P.obj X Y) Z (P.pure x y) z (mop a)).hom) ≫
        δᵣ (P.assocHom X Y Z).functor _ (mop a) ≫ (P.boxAssoc x y z).hom ⊵ᵣ mop a =
      (P.boxAssoc (x ⊙ᵣ mop a) y z).hom ≫
        (linFst P X (P.obj Y Z) x (P.pure y z) (mop a)).hom :=
  boxAssoc_lin_fst P x y z (mop a)

/-- The reassociation commutes with moving an object of `B` from the first variable into the
second. -/
theorem boxAssoc_balancing_left (X Y Z : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (x : X.carrier)
    (b : B) (y : Y.carrier) (z : Z.carrier) :
    (P.assocHom X Y Z).functor.map (P.pureHom (moveHom P X Y x (mop b) y) (𝟙 z)) ≫
        (P.boxAssoc x (y ⊙ᵣ mop b) z).hom ≫ P.pureHom (𝟙 x) (linFst P Y Z y z (mop b)).hom =
      (P.boxAssoc (x ⊙ᵣ mop b) y z).hom ≫ moveHom P X (P.obj Y Z) x (mop b) (P.pure y z) :=
  boxAssoc_bal_fst P x (mop b) y z

/-- The reassociation commutes with moving an object of `B` from the middle variable into the
last. -/
theorem boxAssoc_balancing_right (X Y Z : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (x : X.carrier)
    (b : B) (y : Y.carrier) (z : Z.carrier) :
    (P.assocHom X Y Z).functor.map (P.pureHom (linFst P X Y x y (mop b)).hom (𝟙 z) ≫
          moveHom P (P.obj X Y) Z (P.pure x y) (mop b) z) ≫ (P.boxAssoc x y (z ⊙ᵣ mop b)).hom =
      (P.assocHom X Y Z).functor.map (P.pureHom (moveHom P X Y x (mop b) y) (𝟙 z)) ≫
        (P.boxAssoc x (y ⊙ᵣ mop b) z).hom ≫ P.pureHom (𝟙 x) (moveHom P Y Z y (mop b) z) :=
  boxAssoc_bal_snd P x (mop b) y z

variable [TensorCat.IsFiniteAbelian k Bᴹᵒᵖ] [TensorCat.IsSemisimple Bᴹᵒᵖ]

/-- The left unitor as an isomorphism of functors of two variables. -/
def boxLeftIso (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    (Functor.postcompose₂.obj (P.leftHom X).functor).obj
        (mopFunctor B ⋙ Functor.curry.obj (P.pairing (regular k Bᴹᵒᵖ) X).functor) ≅
      mopFunctor B ⋙ curriedAction Bᴹᵒᵖ X.carrier :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun x => P.boxLeft (mop b) x) fun g => by
      have e := P.boxLeft_natural (𝟙 (mop b)) g
      rwa [actionHomRight_id, Category.comp_id] at e) fun f => by
      ext x
      have e := P.boxLeft_natural f.mop (𝟙 x)
      rwa [id_actionHomLeft, Category.id_comp] at e

/-- The right unitor as an isomorphism of functors of two variables. -/
def boxRightIso (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    (Functor.postcompose₂.obj (P.rightHom X).functor).obj
        (mopFunctor B ⋙ (Functor.curry.obj (P.pairing X (regular k Bᴹᵒᵖ)).functor).flip) ≅
      mopFunctor B ⋙ curriedAction Bᴹᵒᵖ X.carrier :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun x => P.boxRight x (mop b)) fun g => by
      have e := P.boxRight_natural g (𝟙 (mop b))
      rwa [actionHomRight_id, Category.comp_id] at e) fun f => by
      ext x
      have e := P.boxRight_natural (𝟙 x) f.mop
      rwa [id_actionHomLeft, Category.id_comp] at e

/-- The left unitor commutes with the action through the regular variable. -/
theorem boxLeft_lineator (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (a b : B) (x : X.carrier) :
    (P.leftHom X).functor.map
          (P.pureHom (X := regular k Bᴹᵒᵖ) (𝟙 (mop b ⊗ mop a)) (𝟙 x) ≫
            (linFst P (regular k Bᴹᵒᵖ) X (mop b) x (mop a)).hom) ≫
        δᵣ (P.leftHom X).functor _ (mop a) ≫ (P.boxLeft (mop b) x).hom ⊵ᵣ mop a =
      (P.boxLeft (mop b ⊗ mop a) x).hom ≫ (αᵣ x (mop b) (mop a)).hom := by
  refine Eq.trans (congrArg (fun t => (P.leftHom X).functor.map t ≫ _)
    ((congrArg (· ≫ _) (P.pureHom_id _ _)).trans (Category.id_comp _))) ?_
  exact boxLeft_lin P (mop b) (mop a) x

/-- The left unitor commutes with moving an object of `B` out of the regular variable. -/
theorem boxLeft_balancing (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (b c : B) (x : X.carrier) :
    (P.leftHom X).functor.map
          (P.pureHom (X := regular k Bᴹᵒᵖ) (𝟙 (mop b ⊗ mop c)) (𝟙 x) ≫
            moveHom P (regular k Bᴹᵒᵖ) X (mop b) (mop c) x) ≫
        (P.boxLeft (mop b) (x ⊙ᵣ mop c)).hom =
      (P.boxLeft (mop b ⊗ mop c) x).hom ≫ x ⊴ᵣ (β_ (mop c) (mop b)).inv ≫
        (αᵣ x (mop c) (mop b)).hom := by
  refine Eq.trans (congrArg (fun t => (P.leftHom X).functor.map t ≫ _)
    ((congrArg (· ≫ _) (P.pureHom_id _ _)).trans (Category.id_comp _))) ?_
  exact boxLeft_bal P (mop b) (mop c) x

/-- The right unitor commutes with the action through the other variable. -/
theorem boxRight_lineator (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (a : B) (x : X.carrier)
    (b : B) :
    (P.rightHom X).functor.map (linFst P X (regular k Bᴹᵒᵖ) x (mop b) (mop a)).hom ≫
        δᵣ (P.rightHom X).functor _ (mop a) ≫ (P.boxRight x (mop b)).hom ⊵ᵣ mop a =
      (P.boxRight (x ⊙ᵣ mop a) (mop b)).hom ≫ (αᵣ x (mop a) (mop b)).inv ≫
        x ⊴ᵣ (β_ (mop b) (mop a)).inv ≫ (αᵣ x (mop b) (mop a)).hom := by
  rw [boxRight_lin, swap_hom]

/-- The right unitor commutes with moving an object of `B` into the regular variable. -/
theorem boxRight_balancing (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (x : X.carrier) (b c : B) :
    (P.rightHom X).functor.map
          (moveHom P X (regular k Bᴹᵒᵖ) x (mop c) (mop b) ≫
            P.pureHom (Y := regular k Bᴹᵒᵖ) (𝟙 x) (𝟙 (mop b ⊗ mop c))) ≫
        (P.boxRight x (mop b ⊗ mop c)).hom =
      (P.boxRight (x ⊙ᵣ mop c) (mop b)).hom ≫ (αᵣ x (mop c) (mop b)).inv ≫
        x ⊴ᵣ (β_ (mop b) (mop c)).inv := by
  refine Eq.trans (congrArg (fun t => (P.rightHom X).functor.map t ≫ _)
    ((congrArg (_ ≫ ·) (P.pureHom_id _ _)).trans (Category.comp_id _))) ?_
  exact boxRight_bal P x (mop b) (mop c)

end Opposite

section Constraints

open MonoidalOpposite TensorCat Bicategory
open scoped MonoidalLeftAction CategoryTheory.Prod

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

section

variable {M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)}
  {box : ∀ X Y : SemisimpleModuleCat k Bᴹᵒᵖ, X.carrier ⥤ Y.carrier ⥤ (M.tensorObj X Y).carrier}
  {lineator : ∀ {X Y : SemisimpleModuleCat k Bᴹᵒᵖ} (a : B) (x : X.carrier) (y : Y.carrier),
    ((box X Y).obj (a ⊙ₗ x)).obj y ⟶ a ⊙ₗ ((box X Y).obj x).obj y}
  {balancing : ∀ {X Y : SemisimpleModuleCat k Bᴹᵒᵖ} (x : X.carrier) (b : B) (y : Y.carrier),
    ((box X Y).obj (b ⊙ₗ x)).obj y ⟶ ((box X Y).obj x).obj (b ⊙ₗ y)}
  {boxMap : ∀ {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
    (x : X.carrier) (y : Y.carrier), (M.tensorHom F G).functor.obj (((box X Y).obj x).obj y) ⟶
      ((box X' Y').obj (F.functor.obj x)).obj (G.functor.obj y)}

/-- `TensorCat.HasProductConstraints` over the reversed braiding with implicit arguments, which
instance search unfolds. -/
def HasConstraints : Prop :=
  @HasProductConstraints k _ B _ _ _ _ (reverseBraiding B) _ _ M box lineator balancing boxMap

instance [h : Fact (HasConstraints (M := M) (lineator := lineator) (balancing := balancing)
    (boxMap := boxMap))] :
    Fact (@HasProductConstraints k _ B _ _ _ _ (reverseBraiding B) _ _ M box lineator balancing
      boxMap) :=
  h

end

variable [IsFiniteAbelian k Bᴹᵒᵖ] [IsSemisimple Bᴹᵒᵖ] (P : Products.{w, v, u} k Bᴹᵒᵖ)

/-- The associator, the unit and the unitors of the monoidal bicategory of chosen products are
those of its product, over the reversed braiding. -/
instance hasProductConstraints : Fact (HasConstraints (M := P.monoidalBicategory)
    (box := fun X Y => Functor.curry.obj (P.pairing X Y).functor)
    (lineator := fun {X Y} a x y => (linFst P X Y x y (mop a)).hom)
    (balancing := fun {X Y} x b y => moveHom P X Y x (mop b) y)
    (boxMap := fun F G x y => (P.boxMap F G x y).hom)) where
  out :=
    ⟨⟨boxAssocIso P, boxAssoc_lineator P _ _ _, boxAssoc_balancing_left P _ _ _,
      boxAssoc_balancing_right P _ _ _, fun F G K x y z => P.assocNatIso_app F G K x y z⟩,
      mopEquiv B,
      { μₗ := fun _ _ => 𝟙 _
        δₗ := fun _ _ => 𝟙 _
        μₗ_comp_δₗ := fun _ _ => Category.comp_id _
        δₗ_comp_μₗ := fun _ _ => Category.comp_id _ },
      fun _ _ _ => rfl,
      ⟨boxLeftIso P, boxLeft_lineator P _, boxLeft_balancing P _, boxLeft_map P⟩,
      boxRightIso P, boxRight_lineator P _, boxRight_balancing P _, boxRight_map P⟩

end Constraints

end FurtherTheory.Suspension

end
