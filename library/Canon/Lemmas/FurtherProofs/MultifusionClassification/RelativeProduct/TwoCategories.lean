/-
The 2-categories of a relative tensor product of two linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.PureTensors

/-!
# The 2-categories of a relative tensor product

Pairs of objects, pairs of 1-morphisms and 2-morphisms of pure tensors form a linear 2-category,
`homCore`.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X D : CentralCat.{w, u} k ι E}
  {i j l m : ι} {O P Q R S : Pair X D i j}

open PureTensor

theorem PureTensor.Moves.refl {p q : PairHom P Q} (a : PureTensor p q) : a.Moves a :=
  ⟨𝟙 _, by rw [actMap_id, map_one, mul_one], by rw [actMap_id, map_one, one_mul]⟩

namespace PairHom

theorem id_comp (p : PairHom P Q) : (PairHom.id P).comp p = p :=
  congrArg₂ mk (Bicategory.Strict.id_comp p.fst) (Bicategory.Strict.id_comp p.snd)

theorem comp_id (p : PairHom P Q) : p.comp (PairHom.id Q) = p :=
  congrArg₂ mk (Bicategory.Strict.comp_id p.fst) (Bicategory.Strict.comp_id p.snd)

theorem comp_assoc (p : PairHom O P) (q : PairHom P Q) (r : PairHom Q R) :
    (p.comp q).comp r = p.comp (q.comp r) :=
  congrArg₂ mk (Bicategory.Strict.assoc p.fst q.fst r.fst)
    (Bicategory.Strict.assoc p.snd q.snd r.snd)

end PairHom

variable [IsAlgClosed k] [IsMultifusion k E]

noncomputable instance category (P Q : Pair X D i j) : Category.{u} (PairHom P Q) where
  Hom p q := TwoHom p q
  id p := (ofPair (𝟙 p.fst) (𝟙 p.snd)).toHom
  comp α β := ((ofHom α).comp (ofHom β)).toHom
  id_comp α := (((moves_ofHom _).comp (Moves.refl (ofHom α))).toHom_eq.symm.trans
    (id_comp (ofHom α)).toHom_eq).trans (toHom_ofHom α)
  comp_id α := (((Moves.refl (ofHom α)).comp (moves_ofHom _)).toHom_eq.symm.trans
    (comp_id (ofHom α)).toHom_eq).trans (toHom_ofHom α)
  assoc α β γ := ((moves_ofHom _).comp (Moves.refl (ofHom γ))).toHom_eq.symm.trans
    ((comp_assoc (ofHom α) (ofHom β) (ofHom γ)).toHom_eq.symm.trans
      ((Moves.refl (ofHom α)).comp (moves_ofHom _)).toHom_eq)

/-- The 2-morphism of a composite of pure tensors. -/
theorem toHom_comp {p q r : PairHom P Q} (a : PureTensor p q) (b : PureTensor q r) :
    (a.comp b).toHom = (show p ⟶ q from a.toHom) ≫ (show q ⟶ r from b.toHom) :=
  ((moves_ofHom a).comp (moves_ofHom b)).toHom_eq

/-- Pure tensors with equal ends that are related by moving a morphism have the same 2-morphism. -/
theorem toHom_heq {P' Q' : Pair X D i j} {p q : PairHom P Q} {p' q' : PairHom P' Q'}
    {a : PureTensor p q} {a' : PureTensor p' q'} (hP : P = P') (hQ : Q = Q') (hp : p ≍ p')
    (hq : q ≍ q') (h : a.Moves a') : a.toHom ≍ a'.toHom := by
  subst hP hQ; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq
  exact heq_of_eq h.toHom_eq

section Linear

variable {B : LinearTwoCat.{w, u} k} {x y z : B} {f h h' : x ⟶ z} {g g' : x ⟶ y} (p : y ⟶ z)

omit [IsAlgClosed k] in
theorem comp_add_whiskerRight (α : f ⟶ g ≫ p) (β β' : g ⟶ g') (κ : g' ≫ p ⟶ h) (κ' : h ⟶ h') :
    (α ≫ (β + β') ▷ p ≫ κ) ≫ κ' = (α ≫ β ▷ p ≫ κ) ≫ κ' + (α ≫ β' ▷ p ≫ κ) ≫ κ' := by
  rw [LocallyLinear.add_whiskerRight (k := k)]
  simp only [Preadditive.add_comp, Preadditive.comp_add]

omit [IsAlgClosed k] in
theorem comp_smul_whiskerRight (α : f ⟶ g ≫ p) (c : k) (β : g ⟶ g') (κ : g' ≫ p ⟶ h)
    (κ' : h ⟶ h') : (α ≫ (c • β) ▷ p ≫ κ) ≫ κ' = c • ((α ≫ β ▷ p ≫ κ) ≫ κ') := by
  rw [LocallyLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul]

omit [IsAlgClosed k] in
theorem add_whiskerRight_comp (β β' : g ⟶ g') (κ : g' ≫ p ⟶ h) (κ' : h ⟶ h') :
    ((β + β') ▷ p ≫ κ) ≫ κ' = (β ▷ p ≫ κ) ≫ κ' + (β' ▷ p ≫ κ) ≫ κ' := by
  rw [LocallyLinear.add_whiskerRight (k := k)]
  simp only [Preadditive.add_comp]

omit [IsAlgClosed k] in
theorem smul_whiskerRight_comp (c : k) (β : g ⟶ g') (κ : g' ≫ p ⟶ h) (κ' : h ⟶ h') :
    ((c • β) ▷ p ≫ κ) ≫ κ' = c • ((β ▷ p ≫ κ) ≫ κ') := by
  rw [LocallyLinear.smul_whiskerRight]
  simp only [Linear.smul_comp]

omit [IsAlgClosed k] in
theorem whiskerLeft_add_comp {q q' : y ⟶ z} (f : x ⟶ y) (β β' : q ⟶ q') (κ : f ≫ q' ⟶ h)
    (κ' : h ⟶ h') : (f ◁ (β + β') ≫ κ) ≫ κ' = (f ◁ β ≫ κ) ≫ κ' + (f ◁ β' ≫ κ) ≫ κ' := by
  rw [LocallyLinear.whiskerLeft_add (k := k)]
  simp only [Preadditive.add_comp]

omit [IsAlgClosed k] in
theorem whiskerLeft_smul_comp {q q' : y ⟶ z} (f : x ⟶ y) (c : k) (β : q ⟶ q') (κ : f ≫ q' ⟶ h)
    (κ' : h ⟶ h') : (f ◁ (c • β) ≫ κ) ≫ κ' = c • ((f ◁ β ≫ κ) ≫ κ') := by
  rw [LocallyLinear.whiskerLeft_smul]
  simp only [Linear.smul_comp]

end Linear

noncomputable instance (P Q : Pair X D i j) : Preadditive (PairHom P Q) where
  homGroup p q := inferInstanceAs (AddCommGroup (TwoHom p q))
  add_comp p _ r α α' _ := (congrArg (· ≫ r.fst ◁ (centralAct X Q.fst).map _)
    (Preadditive.add_comp p.fst _ _ α α' _)).trans (Preadditive.add_comp p.fst _ _ _ _ _)
  comp_add _ _ _ α β β' := comp_add_whiskerRight _ α β β' _ _

noncomputable instance (P Q : Pair X D i j) : Linear k (PairHom P Q) where
  homModule p q := inferInstanceAs (Module k (TwoHom p q))
  smul_comp p _ r c α _ := (congrArg (· ≫ r.fst ◁ (centralAct X Q.fst).map _)
    (Linear.smul_comp p.fst _ _ c α _)).trans (Linear.smul_comp p.fst _ _ _ _ _)
  comp_smul _ _ _ α c β := comp_smul_whiskerRight _ α c β _ _

variable (X D i j)

/-- The 2-category of morphisms from `i` to `j` of the relative tensor product. -/
noncomputable def homCore : GrayCategories.TwoCatCore.{w, u} k where
  Obj := Pair X D i j
  Hom := PairHom
  category := category
  homFinite P Q := ⟨fun p _ =>
    (LocallyLinear.homFinite (k := k) P.fst Q.fst).finiteDimensional_hom p.fst _⟩
  one := PairHom.id
  mul := PairHom.comp
  one_mul := PairHom.id_comp
  mul_one := PairHom.comp_id
  mul_assoc := PairHom.comp_assoc
  left f _ _ κ := ((ofHom κ).whiskerLeft f).toHom
  right θ g := ((ofHom θ).whiskerRight g).toHom
  left_id f g := ((moves_ofHom _).whiskerLeft f).toHom_eq.symm.trans
    ((whiskerLeft_ofPair f (𝟙 g.fst) (𝟙 g.snd)).toHom_eq.trans (congrArg₂
      (fun a b => (ofPair (p := f.comp g) (q := f.comp g) a b).toHom)
      (Bicategory.whiskerLeft_id _ _) (Bicategory.whiskerLeft_id _ _)))
  left_comp f _ _ _ κ κ' := ((moves_ofHom _).whiskerLeft f).toHom_eq.symm.trans
    ((whiskerLeft_comp f (ofHom κ) (ofHom κ')).toHom_eq.trans (toHom_comp _ _))
  right_id f g := ((moves_ofHom _).whiskerRight g).toHom_eq.symm.trans
    ((whiskerRight_ofPair (𝟙 f.fst) (𝟙 f.snd) g).toHom_eq.trans (congrArg₂
      (fun a b => (ofPair (p := f.comp g) (q := f.comp g) a b).toHom)
      (Bicategory.id_whiskerRight _ _) (Bicategory.id_whiskerRight _ _)))
  right_comp θ θ' g := ((moves_ofHom _).whiskerRight g).toHom_eq.symm.trans
    ((whiskerRight_comp (ofHom θ) (ofHom θ') g).toHom_eq.trans (toHom_comp _ _))
  left_add f _ _ κ κ' := whiskerLeft_add_comp f.fst κ κ' _ _
  left_smul f _ _ c κ := whiskerLeft_smul_comp f.fst c κ _ _
  right_add θ θ' g := add_whiskerRight_comp g.fst θ θ' _ _
  right_smul c θ g := smul_whiskerRight_comp g.fst c θ _ _
  exchange θ κ := (toHom_comp _ _).symm.trans
    ((whisker_exchange (ofHom θ) (ofHom κ)).toHom_eq.trans (toHom_comp _ _))
  one_left θ := (toHom_heq rfl rfl (heq_of_eq (PairHom.id_comp _)) (heq_of_eq (PairHom.id_comp _))
    (whiskerLeft_id (ofHom θ))).trans (heq_of_eq (toHom_ofHom θ))
  right_one θ := (toHom_heq rfl rfl (heq_of_eq (PairHom.comp_id _)) (heq_of_eq (PairHom.comp_id _))
    (whiskerRight_id (ofHom θ))).trans (heq_of_eq (toHom_ofHom θ))
  mul_left f g _ _ κ := (toHom_heq rfl rfl (heq_of_eq (PairHom.comp_assoc _ _ _))
    (heq_of_eq (PairHom.comp_assoc _ _ _)) (comp_whiskerLeft f g (ofHom κ))).trans
      (heq_of_eq ((moves_ofHom _).whiskerLeft f).toHom_eq)
  right_mul θ g h := (toHom_heq rfl rfl (heq_of_eq (PairHom.comp_assoc _ _ _).symm)
    (heq_of_eq (PairHom.comp_assoc _ _ _).symm) (whiskerRight_whiskerRight (ofHom θ) g h)).trans
      (heq_of_eq ((moves_ofHom _).whiskerRight h).toHom_eq)
  left_right f _ _ κ h := (heq_of_eq ((moves_ofHom _).whiskerRight h).toHom_eq.symm).trans
    ((toHom_heq rfl rfl (heq_of_eq (PairHom.comp_assoc _ _ _))
      (heq_of_eq (PairHom.comp_assoc _ _ _)) (whiskerLeft_whiskerRight f (ofHom κ) h)).trans
        (heq_of_eq ((moves_ofHom _).whiskerLeft f).toHom_eq))

end FurtherProofs.RelativeProduct
