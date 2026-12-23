/-
The naturality cells of the multiplication.
-/
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Coherence
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Multiplication
import Canon.Lemmas.HigherFusion.Suspension.Inclusion

/-!
# The interchange as naturality of the multiplication

For objects `x` and `y` of a braided `A`, the multiplication `a ⊠ b ↦ b ⊗ a` carries the product
of the module functors `x ⊗ -` and `y ⊗ -` to `(y ⊗ x) ⊗ -`, by the interchange
`(y ⊗ b) ⊗ (x ⊗ a) ⟶ (y ⊗ x) ⊗ (b ⊗ a)`.

## Main definitions and results

* `HigherFusion.Suspension.interchangeIso`: the interchange as an isomorphism of pairings.
* `HigherFusion.Suspension.mulNatIso`: the naturality cell, with `mulNatIso_app` its value at
  every `a ⊠ b`.
* `HigherFusion.Suspension.mulNatIso_naturality`, `HigherFusion.Suspension.mulNatIso_id`,
  `HigherFusion.Suspension.mulNatIso_comp`: its laws.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction
open TensorCat TensorCat.Suspension
open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [IsFiniteAbelian k A] [IsSemisimple A]

/-- The second lineator of the multiplication pairing is the braiding. -/
theorem leftAct_lin_inr (a b c : A) :
    ((leftAct (regular k A)).lin (.inr ()) (a, b) c).hom =
      (α_ b c a).hom ≫ b ◁ (β_ c a).hom ≫ (α_ b a c).inv := by
  change (@swap _ _ _ (reverseBraiding A) A _ (regular k A).action b c a).hom = _
  rw [swap_reverseBraiding]
  exact swap_inv (D := A) b a c

variable (k) in
/-- The shape map of the module functors `x ⊗ -` and `y ⊗ -`. -/
abbrev mulLeftShape (x y : A) :=
  (ShapeMap.ofHom (mulLeftHom k x)).prodMap (ShapeMap.ofHom (mulLeftHom k y))

variable (k) in
/-- The interchange as an isomorphism of pairings. -/
def interchangeIso (x y : A) :
    (leftAct (regular k A)).reindex (mulLeftShape k x y) ≅
      Multi.pushObj (mulLeftHom k (y ⊗ x)) (leftAct (regular k A)) :=
  Multi.isoMk
    (NatIso.ofComponents
      (fun i => ⟨tensorμ y (i.2 : A) x i.1, tensorδ y (i.2 : A) x i.1,
        tensorμ_tensorδ .., tensorδ_tensorμ ..⟩)
      fun {i j} f => by
        change ((y ◁ f.2) ▷ (x ⊗ i.1) ≫ (y ⊗ j.2) ◁ (x ◁ f.1)) ≫ tensorμ y j.2 x j.1 =
          tensorμ y i.2 x i.1 ≫ (y ⊗ x) ◁ (f.2 ▷ i.1 ≫ j.2 ◁ f.1)
        have h := tensorμ_natural (𝟙 y) f.2 (𝟙 x) f.1
        simpa [MonoidalCategory.tensorHom_def] using h)
    fun s i c => by
      rcases s with s | s
      · change tensorμ y i.2 x (i.1 ⊗ c) ≫
            (y ⊗ x) ◁ (α_ i.2 i.1 c).inv ≫ (α_ (y ⊗ x) (i.2 ⊗ i.1) c).inv =
          (((𝟙 (y ⊗ i.2)) ▷ (x ⊗ (i.1 ⊗ c)) ≫ (y ⊗ i.2) ◁ (α_ x i.1 c).inv) ≫
            (α_ (y ⊗ i.2) (x ⊗ i.1) c).inv) ≫ tensorμ y i.2 x i.1 ▷ c
        rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]
        exact interchange_left y i.2 x i.1 c
      · change tensorμ y (i.2 ⊗ c) x i.1 ≫
            (y ⊗ x) ◁ ((leftAct (regular k A)).lin (.inr ()) (i.1, i.2) c).hom ≫
              (α_ (y ⊗ x) (i.2 ⊗ i.1) c).inv =
          (((α_ y i.2 c).inv ▷ (x ⊗ i.1) ≫ ((y ⊗ i.2) ⊗ c) ◁ 𝟙 (x ⊗ i.1)) ≫
            ((leftAct (regular k A)).lin (.inr ()) (x ⊗ i.1, y ⊗ i.2) c).hom) ≫
              tensorμ y i.2 x i.1 ▷ c
        rw [leftAct_lin_inr, leftAct_lin_inr, MonoidalCategory.whiskerLeft_id, Category.comp_id,
          Category.assoc]
        exact interchange_right y i.2 x i.1 c

variable (P : Products.{w, v, u} k A)

/-- The naturality cell of the multiplication at `x ⊗ -` and `y ⊗ -`. -/
def mulNatIso (x y : A) :
    P.tensorHom (mulLeftHom k x) (mulLeftHom k y) ≫ mulHom P ≅
      mulHom P ≫ mulLeftHom k (y ⊗ x) :=
  (P.isUniversal _ _).dense.liftIso
    (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (mulHom P) (P.tensorHomIso (mulLeftHom k x) (mulLeftHom k y)) ≪≫
      Multi.pushReindex (mulHom P) (mulLeftShape k x y)
        (P.pairing (regular k A) (regular k A)) ≪≫
      Multi.reindexIso (mulLeftShape k x y) (mulIso P) ≪≫ interchangeIso k x y ≪≫
      Multi.pushIso (mulLeftHom k (y ⊗ x)) (mulIso P).symm ≪≫ (Multi.pushComp _ _ _).symm)

/-- The cell at `a ⊠ b` is the interchange. -/
@[reassoc]
theorem mulNatIso_app (x y a b : A) :
    (mulNatIso P x y).hom.1.app (P.pure (X := regular k A) (Y := regular k A) a b) ≫
        (y ⊗ x) ◁ (mulBox P a b).hom =
      (mulHom P).functor.map (P.boxMap (mulLeftHom k x) (mulLeftHom k y) a b).hom ≫
        (mulBox P (x ⊗ a) (y ⊗ b)).hom ≫ tensorμ y b x a := by
  refine (congrArg (· ≫ _) ((P.isUniversal (regular k A) (regular k A)).dense.lift_app _
    ((a, b) : (regular k A).carrier × (regular k A).carrier))).trans ?_
  change (𝟙 _ ≫ (mulHom P).functor.map (P.boxMap (mulLeftHom k x) (mulLeftHom k y) a b).hom ≫
      𝟙 _ ≫ (mulBox P (x ⊗ a) (y ⊗ b)).hom ≫ tensorμ y b x a ≫
      (y ⊗ x) ◁ (mulBox P a b).inv ≫ 𝟙 _) ≫ (y ⊗ x) ◁ (mulBox P a b).hom = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]

/-- The cells are natural in the acting objects. -/
theorem mulNatIso_naturality {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    P.tensorHom₂ (mulLeftMap k f) (mulLeftMap k g) ▷ mulHom P ≫ (mulNatIso P x' y').hom =
      (mulNatIso P x y).hom ≫ mulHom P ◁ mulLeftMap k (g ⊗ₘ f) := by
  refine P.ext₂ fun a b => ?_
  rw [← cancel_mono ((y' ⊗ x') ◁ (mulBox P a b).hom)]
  change ((mulHom P).functor.map ((P.tensorHom₂ (mulLeftMap k f) (mulLeftMap k g)).1.app
          (P.pure (X := regular k A) (Y := regular k A) a b)) ≫
        (mulNatIso P x' y').hom.1.app (P.pure (X := regular k A) (Y := regular k A) a b)) ≫
      (y' ⊗ x') ◁ (mulBox P a b).hom =
    ((mulNatIso P x y).hom.1.app (P.pure (X := regular k A) (Y := regular k A) a b) ≫
        (g ⊗ₘ f) ▷ (mulHom P).functor.obj (P.pure (X := regular k A) (Y := regular k A) a b)) ≫
      (y' ⊗ x') ◁ (mulBox P a b).hom
  rw [Category.assoc, Category.assoc, mulNatIso_app, ← MonoidalCategory.whisker_exchange,
    mulNatIso_app_assoc, ← Functor.map_comp_assoc, Products.tensorHom₂_app]
  erw [Functor.map_comp, Category.assoc, mulBox_natural_assoc]
  rw [← interchange_natural f g b a, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rfl

/-- The cell at unit objects is the coherence isomorphism. -/
theorem mulNatIso_id :
    (mulNatIso P (𝟙_ A) (𝟙_ A)).hom ≫
        mulHom P ◁ (mulLeftMap k (λ_ (𝟙_ A)).hom ≫ (mulLeftOne k).hom) =
      (P.tensorHom₂ (mulLeftOne k).hom (mulLeftOne k).hom ≫ (P.tensorId _ _).hom) ▷ mulHom P ≫
        (Bicategory.leftUnitor (mulHom P)).hom ≫ (Bicategory.rightUnitor (mulHom P)).inv := by
  refine P.ext₂ fun a b => ?_
  rw [← cancel_mono (mulBox P a b).hom]
  change ((mulNatIso P (𝟙_ A) (𝟙_ A)).hom.1.app (P.pure (X := regular k A) (Y := regular k A) a b) ≫
        ((λ_ (𝟙_ A)).hom ▷
            (mulHom P).functor.obj (P.pure (X := regular k A) (Y := regular k A) a b) ≫
          (λ_ ((mulHom P).functor.obj
            (P.pure (X := regular k A) (Y := regular k A) a b) : A)).hom)) ≫
      (mulBox P a b).hom =
    ((mulHom P).functor.map
          ((P.tensorHom₂ (mulLeftOne k).hom (mulLeftOne k).hom).1.app
              (P.pure (X := regular k A) (Y := regular k A) a b) ≫
            (P.tensorId (regular k A) (regular k A)).hom.1.app
              (P.pure (X := regular k A) (Y := regular k A) a b)) ≫ 𝟙 _ ≫ 𝟙 _) ≫
      (mulBox P a b).hom
  simp only [Category.assoc, Category.id_comp]
  rw [← MonoidalCategory.leftUnitor_naturality, ← MonoidalCategory.whisker_exchange_assoc,
      mulNatIso_app_assoc,
    interchange_one]
  erw [Products.tensorId_app, Products.tensorHom₂_app, Functor.map_comp, Category.assoc,
    mulBox_natural]
  rw [MonoidalCategory.tensorHom_def]
  rfl

/-- The multiplication after two products of module functors, at a pure object. -/
theorem mulNatIso_app_app (x x' y y' a b : A) :
    (mulNatIso P x' y').hom.1.app ((P.tensorHom (mulLeftHom k x) (mulLeftHom k y)).functor.obj
          (P.pure (X := regular k A) (Y := regular k A) a b)) ≫
        (y' ⊗ x') ◁ (mulNatIso P x y).hom.1.app
            (P.pure (X := regular k A) (Y := regular k A) a b) ≫
          (y' ⊗ x') ◁ (y ⊗ x) ◁ (mulBox P a b).hom =
      (mulHom P).functor.map
          ((P.tensorHom (mulLeftHom k x') (mulLeftHom k y')).functor.map
              (P.boxMap (mulLeftHom k x) (mulLeftHom k y) a b).hom ≫
            (P.boxMap (mulLeftHom k x') (mulLeftHom k y') (x ⊗ a : A) (y ⊗ b : A)).hom) ≫
        (mulBox P (x' ⊗ x ⊗ a) (y' ⊗ y ⊗ b)).hom ≫
          tensorμ y' (y ⊗ b) x' (x ⊗ a) ≫ (y' ⊗ x') ◁ tensorμ y b x a := by
  have hn : (mulHom P).functor.map ((P.tensorHom (mulLeftHom k x') (mulLeftHom k y')).functor.map
        (P.boxMap (mulLeftHom k x) (mulLeftHom k y) a b).hom) ≫
      (mulNatIso P x' y').hom.1.app
        (P.pure (X := regular k A) (Y := regular k A) (x ⊗ a) (y ⊗ b)) =
      (mulNatIso P x' y').hom.1.app ((P.tensorHom (mulLeftHom k x) (mulLeftHom k y)).functor.obj
          (P.pure (X := regular k A) (Y := regular k A) a b)) ≫
        (y' ⊗ x') ◁
          (mulHom P).functor.map (P.boxMap (mulLeftHom k x) (mulLeftHom k y) a b).hom :=
    (mulNatIso P x' y').hom.1.naturality _
  rw [← MonoidalCategory.whiskerLeft_comp, mulNatIso_app, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hn, mulNatIso_app_assoc,
    Functor.map_comp, Category.assoc]

set_option maxHeartbeats 400000 in
/-- The cell at composites is the composite of the cells, up to the interchange of the acting
objects. -/
theorem mulNatIso_comp (x x' y y' : A) :
    (mulNatIso P (x' ⊗ x) (y' ⊗ y)).hom ≫
        mulHom P ◁ (mulLeftMap k (tensorμ y' y x' x) ≫
          (mulLeftComp k (y ⊗ x) (y' ⊗ x')).hom) =
      (P.tensorHom₂ (mulLeftComp k x x').hom (mulLeftComp k y y').hom ≫
          (P.tensorComp (mulLeftHom k x) (mulLeftHom k x') (mulLeftHom k y)
            (mulLeftHom k y')).hom) ▷ mulHom P ≫
        (Bicategory.associator _ _ _).hom ≫
          P.tensorHom (mulLeftHom k x) (mulLeftHom k y) ◁ (mulNatIso P x' y').hom ≫
            (Bicategory.associator _ _ _).inv ≫
              (mulNatIso P x y).hom ▷ mulLeftHom k (y' ⊗ x') ≫
                (Bicategory.associator _ _ _).hom := by
  refine P.ext₂ fun a b => ?_
  rw [← cancel_mono ((y' ⊗ x') ◁ (y ⊗ x) ◁ (mulBox P a b).hom)]
  change ((mulNatIso P (x' ⊗ x) (y' ⊗ y)).hom.1.app
          (P.pure (X := regular k A) (Y := regular k A) a b) ≫
        (tensorμ y' y x' x ▷
            (mulHom P).functor.obj (P.pure (X := regular k A) (Y := regular k A) a b) ≫
          (α_ (y' ⊗ x') (y ⊗ x) ((mulHom P).functor.obj
            (P.pure (X := regular k A) (Y := regular k A) a b) : A)).hom)) ≫
      (y' ⊗ x') ◁ (y ⊗ x) ◁ (mulBox P a b).hom =
    ((mulHom P).functor.map
          ((P.tensorHom₂ (mulLeftComp k x x').hom (mulLeftComp k y y').hom).1.app
              (P.pure (X := regular k A) (Y := regular k A) a b) ≫
            (P.tensorComp (mulLeftHom k x) (mulLeftHom k x') (mulLeftHom k y)
              (mulLeftHom k y')).hom.1.app
                (P.pure (X := regular k A) (Y := regular k A) a b)) ≫ 𝟙 _ ≫
        (mulNatIso P x' y').hom.1.app ((P.tensorHom (mulLeftHom k x) (mulLeftHom k y)).functor.obj
          (P.pure (X := regular k A) (Y := regular k A) a b)) ≫ 𝟙 _ ≫
          (y' ⊗ x') ◁ (mulNatIso P x y).hom.1.app
            (P.pure (X := regular k A) (Y := regular k A) a b) ≫ 𝟙 _) ≫
      (y' ⊗ x') ◁ (y ⊗ x) ◁ (mulBox P a b).hom
  refine Eq.trans (b := (mulHom P).functor.map
        (P.boxMap (mulLeftHom k (x' ⊗ x)) (mulLeftHom k (y' ⊗ y)) a b).hom ≫
      (mulBox P ((x' ⊗ x) ⊗ a) ((y' ⊗ y) ⊗ b)).hom ≫ tensorμ (y' ⊗ y) b (x' ⊗ x) a ≫
        tensorμ y' y x' x ▷ (b ⊗ a) ≫ (α_ (y' ⊗ x') (y ⊗ x) (b ⊗ a)).hom) ?_ ?_
  · simp only [Category.assoc]
    rw [← MonoidalCategory.associator_naturality_right,
      ← MonoidalCategory.whisker_exchange_assoc, mulNatIso_app_assoc]
  · refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (_ ≫ ·) ((Category.id_comp _).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (mulNatIso_app_app P x x' y y' a b)))).symm
    have h₁ : ((P.tensorHom₂ (mulLeftComp k x x').hom (mulLeftComp k y y').hom).1.app
            (P.pure (X := regular k A) (Y := regular k A) a b) ≫
          (P.tensorComp (mulLeftHom k x) (mulLeftHom k x') (mulLeftHom k y)
            (mulLeftHom k y')).hom.1.app (P.pure (X := regular k A) (Y := regular k A) a b)) ≫
        (P.tensorHom (mulLeftHom k x') (mulLeftHom k y')).functor.map
            (P.boxMap (mulLeftHom k x) (mulLeftHom k y) a b).hom ≫
          (P.boxMap (mulLeftHom k x') (mulLeftHom k y') (x ⊗ a : A) (y ⊗ b : A)).hom =
        (P.boxMap (mulLeftHom k (x' ⊗ x)) (mulLeftHom k (y' ⊗ y)) a b).hom ≫
          P.pureHom (X := regular k A) (Y := regular k A) (α_ x' x a).hom (α_ y' y b).hom :=
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (P.tensorComp_app _ _ _ _ a b)).trans (P.tensorHom₂_app _ _ a b))
    refine Eq.trans ?_ ((congrArg (· ≫ _) ((congrArg (mulHom P).functor.map h₁).trans
      ((mulHom P).functor.map_comp _ _))).symm.trans ((congrArg (· ≫ _)
        ((mulHom P).functor.map_comp _ _)).trans (Category.assoc _ _ _)))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (mulBox_natural_assoc P (α_ x' x a).hom (α_ y' y b).hom _).symm
    refine congrArg (_ ≫ ·) ?_
    have h := interchange_comp y y' x x' b a
    rw [← cancel_mono (α_ (y' ⊗ x') (y ⊗ x) (b ⊗ a)).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h, ← MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp

end HigherFusion.Suspension

end
