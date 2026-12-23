/-
Splitting the action of a pair of 1-morphisms whose second member is a composite.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# Splitting the action at composites

In a module 2-category the action of `f` and a composite `y ≫ z` is the action of `f` and `y`
followed by that of `z`. Every cell involved lies over a cell of the product of the monoidal
2-category and the module, along the action, so that the laws of this splitting are equations in
the product.

* `FurtherProofs.EmergentFermions.actSplit`: the splitting.
* `FurtherProofs.EmergentFermions.actSplit_natural`,
  `FurtherProofs.EmergentFermions.actSplit_id`,
  `FurtherProofs.EmergentFermions.actSplit_comp`: it is natural and compatible with identities and
  composites.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open CategoryTheory.Pseudofunctor (OverCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- Over a 2-morphism there is at most one between 1-morphisms that end in an identity. -/
theorem overCell_unique_id {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {F : B ⥤ᵖ D} {z : D} {X Y : B} {e : z ⟶ F.obj X} {u u' : z ⟶ F.obj Y}
    {p p' : X ⟶ Y} {n : u ≫ 𝟙 _ ≅ e ≫ F.map p} {n' : u' ≫ 𝟙 _ ≅ e ≫ F.map p'} {t t' : u ⟶ u'}
    {s s' : p ⟶ p'} (h : F.OverCell n n' t s) (h' : F.OverCell n n' t' s') (hs : s = s') :
    t = t' := by
  subst hs
  exact (whiskerRight_iff t t').1 ((cancel_mono n'.hom).1 (h.trans h'.symm))

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c p q r : Q}

/-- The splitting of a composite, in the first factor of the product. -/
theorem core_splitFirst (f : a ⟶ b) (f' : b ⟶ c) :
    (𝟙 (f ≫ f') ≫ 𝟙 (f ≫ f')) ≫ (ρ_ f).inv ▷ f' ≫ (f ≫ 𝟙 b) ◁ (ρ_ f').inv =
      (ρ_ (f ≫ f')).inv ≫ ((𝟙 (f ≫ f') ≫ 𝟙 (f ≫ f')) ▷ 𝟙 c ≫
          (f ≫ f') ◁ ((λ_ (𝟙 c)).inv ≫ 𝟙 (𝟙 c ≫ 𝟙 c))) ≫
        (α_ f f' (𝟙 c ≫ 𝟙 c)).hom ≫ f ◁ ((α_ f' (𝟙 c) (𝟙 c)).inv ≫ (idNat f').hom ▷ 𝟙 c ≫
          (α_ (𝟙 b) f' (𝟙 c)).hom) ≫ (α_ f (𝟙 b) (f' ≫ 𝟙 c)).inv := by
  simp only [idNat, Iso.trans_hom, Iso.symm_hom, Category.comp_id, id_whiskerRight,
    Category.id_comp]
  bicategory

/-- The splitting of a composite, in the second factor of the product. -/
theorem core_splitSecond {h : a ⟶ c} {y : a ⟶ b} {w : b ⟶ c} (μ : h ≅ y ≫ w) {z : b ⟶ p}
    {y' : p ⟶ q} {v : c ⟶ q} (e : w ≫ v ≅ z ≫ y') (z' : q ⟶ r) :
    ((whiskerRightIso μ (v ≫ z') ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso y ((α_ _ _ _).symm ≪≫
          whiskerRightIso e z' ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm).hom ≫ 𝟙 _) ≫
        𝟙 (y ≫ z) ▷ (y' ≫ z') ≫ (y ≫ z) ◁ 𝟙 (y' ≫ z') =
      𝟙 (h ≫ v ≫ z') ≫ ((μ.hom ≫ 𝟙 (y ≫ w)) ▷ (v ≫ z') ≫
          (y ≫ w) ◁ (𝟙 (v ≫ z') ≫ 𝟙 (v ≫ z'))) ≫ (α_ _ _ _).hom ≫
        y ◁ ((α_ w v z').inv ≫ e.hom ▷ z' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
  simp

/-- The splitting of an identity, in the first factor of the product. -/
theorem core_idFirst (a : Q) : 𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) =
    (ρ_ (𝟙 a)).inv ≫ ((𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a)) ▷ 𝟙 a ≫ 𝟙 a ◁ 𝟙 (𝟙 a)) ≫ (λ_ (𝟙 a)).hom := by
  simp [unitors_equal]

/-- The splitting of an identity, in the second factor of the product. -/
theorem core_idSecond {y : a ⟶ a} (μ : y ⟶ 𝟙 a) : ((ρ_ y).hom ≫ μ) ≫ 𝟙 (𝟙 a) =
    𝟙 (y ≫ 𝟙 a) ≫ ((μ ≫ 𝟙 (𝟙 a)) ▷ 𝟙 a ≫ 𝟙 a ◁ 𝟙 (𝟙 a)) ≫ (λ_ (𝟙 a)).hom := by
  simp [unitors_equal]

/-- The splitting of a composite of three, in the first factor of the product. -/
theorem core_splitAssocFirst (a : Q) : (ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ ((λ_ (𝟙 a)).inv ≫ 𝟙 (𝟙 a ≫ 𝟙 a)) =
    𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).inv ≫ (𝟙 (𝟙 a) ≫ (λ_ (𝟙 a)).inv ≫ 𝟙 (𝟙 a ≫ 𝟙 a)) ▷ 𝟙 a ≫
      (α_ (𝟙 a) (𝟙 a) (𝟙 a)).hom := by
  simp only [Category.comp_id, Category.id_comp]
  bicategory

/-- The splitting of a composite of three, in the second factor of the product. -/
theorem core_splitAssocSecond {a b c d : Q} {h : a ⟶ c} {y : a ⟶ b} {z : b ⟶ c} (w : c ⟶ d)
    (μ : h ≅ y ≫ z) : 𝟙 (y ≫ z ≫ w) ≫ y ◁ (𝟙 (z ≫ w) ≫ 𝟙 (z ≫ w)) =
      ((α_ y z w).inv ≫ μ.inv ▷ w) ≫ 𝟙 (h ≫ w) ≫ (μ.hom ≫ 𝟙 (y ≫ z) ≫ 𝟙 (y ≫ z)) ▷ w ≫
        (α_ y z w).hom := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) {c c' c'' : C}
  {m m' m'' : M}

/-- The action of `f` and `y ≫ z` is that of `f` and `y` followed by that of `z`. -/
def actSplit (f : c ⟶ c') (y : m ⟶ m') (z : m' ⟶ m'') :
    A.actHom f (y ≫ z) ≅ A.actHom f y ≫ A.actHom (𝟙 c') z :=
  A.actHomIso (ρ_ f).symm (Iso.refl _) ≪≫ (A.actComp f (𝟙 c') y z).symm

/-- The splitting lies over a unitor. -/
theorem overCell_actSplit (f : c ⟶ c') (y : m ⟶ m') (z : m' ⟶ m'') :
    A.act.OverCell (X := (c, m)) (Y := (c', m'')) (idNat (A.actHom f (y ≫ z)))
      (A.act.compOver (idNat (A.actHom f y)) (idNat (A.actHom (𝟙 c') z)))
      (actSplit A f y z).hom ((ρ_ f).inv ×ₘ 𝟙 (y ≫ z)) :=
  ((A.act.overCell_map₂ (X := (c, m)) (Y := (c', m'')) ((ρ_ f).inv ×ₘ 𝟙 (y ≫ z))).comp
    (A.act.overCell_mapComp (X := (c, m)) (Y := (c', m')) (Z := (c', m'')) (f ×ₘ y)
      (𝟙 c' ×ₘ z))).of_eq rfl (congrArg A.act.map₂ (Category.comp_id _))

/-- The action on a square lies over the square. -/
theorem overCell_actNat {a b a' b' : C} {x y x' y' : M} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b}
    {f' : a' ⟶ b'} {q : x ⟶ x'} {q' : y ⟶ y'} {g : x ⟶ y} {g' : x' ⟶ y'}
    (σ : p ≫ f' ≅ f ≫ p') (τ : q ≫ g' ≅ g ≫ q') :
    A.act.OverCell (X := (a, x)) (Y := (b', y'))
      (A.act.compOver (idNat (A.actHom p q)) (idNat (A.actHom f' g')))
      (A.act.compOver (idNat (A.actHom f g)) (idNat (A.actHom p' q')))
      (A.actNat σ τ).hom (σ.hom ×ₘ τ.hom) :=
  LegsComm.of_eq ((OverCell.inv (t := A.act.mapComp (p ×ₘ q) (f' ×ₘ g')) (s := Iso.refl _)
      (A.act.overCell_mapComp _ _)).comp
    ((A.act.overCell_map₂ (X := (a, x)) (Y := (b', y')) (σ.hom ×ₘ τ.hom)).comp
      (A.act.overCell_mapComp _ _))) rfl
    (congrArg A.act.map₂ ((Category.id_comp _).trans (Category.comp_id _)))

/-- The splitting is natural. -/
theorem actSplit_natural {f f' : c ⟶ c'} {y y' : m ⟶ m'} {z z' : m' ⟶ m''} (η : f ⟶ f')
    (ξ : y ⟶ y') (ζ : z ⟶ z') :
    A.act.map₂ (η ×ₘ (ξ ▷ z ≫ y' ◁ ζ)) ≫ (actSplit A f' y' z').hom =
      (actSplit A f y z).hom ≫ A.act.map₂ (η ×ₘ ξ) ▷ A.actHom (𝟙 c') z ≫
        A.actHom f' y' ◁ A.act.map₂ (𝟙 (𝟙 c') ×ₘ ζ) :=
  overCell_unique_id (F := A.act) (X := (c, m)) (Y := (c', m''))
    ((A.act.overCell_map₂ (X := (c, m)) (Y := (c', m'')) (η ×ₘ (ξ ▷ z ≫ y' ◁ ζ))).comp
      (overCell_actSplit A f' y' z'))
    ((overCell_actSplit A f y z).comp
      ((OverCell.whiskerRight (A.act.overCell_map₂ (X := (c, m)) (Y := (c', m')) (η ×ₘ ξ)) _).comp
        (OverCell.whiskerLeft _ (A.act.overCell_map₂ (X := (c', m')) (Y := (c', m''))
          (𝟙 (𝟙 c') ×ₘ ζ))))) (Prod.ext (by simp) (by simp))

/-- The splitting of a composite, with an exchange of the middle 1-morphisms. -/
theorem actSplit_comp {p q r : M} (f : c ⟶ c') (f' : c' ⟶ c'') {h : m ⟶ m''} {y : m ⟶ m'}
    {w : m' ⟶ m''} (μ : h ≅ y ≫ w) {z : m' ⟶ p} {y' : p ⟶ q} {v : m'' ⟶ q} (e : w ≫ v ≅ z ≫ y')
    (z' : q ⟶ r) :
    (A.act.map₂ (𝟙 (f ≫ f') ×ₘ (whiskerRightIso μ (v ≫ z') ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso y
        ((α_ _ _ _).symm ≪≫ whiskerRightIso e z' ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm).hom) ≫
        (A.actComp f f' (y ≫ z) (y' ≫ z')).inv) ≫
      (actSplit A f y z).hom ▷ _ ≫ _ ◁ (actSplit A f' y' z').hom =
    (actSplit A (f ≫ f') h (v ≫ z')).hom ≫
      ((A.act.map₂ (𝟙 (f ≫ f') ×ₘ μ.hom) ≫ (A.actComp f f' y w).inv) ▷ _ ≫
        _ ◁ (A.mergeRight c'' v z').inv) ≫
      (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (A.actNat (idNat f') e).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv :=
  overCell_unique_id (F := A.act) (X := (c, m)) (Y := (c'', r))
    (((A.act.overCell_map₂ (X := (c, m)) (Y := (c'', r)) _).comp
      (A.act.overCell_mapComp (X := (c, m)) (Y := (c', p)) (Z := (c'', r)) (f ×ₘ (y ≫ z))
        (f' ×ₘ (y' ≫ z')))).comp
      ((OverCell.whiskerRight (overCell_actSplit A f y z) _).comp
        (OverCell.whiskerLeft _ (overCell_actSplit A f' y' z'))))
    ((overCell_actSplit A (f ≫ f') h (v ≫ z')).comp
      ((OverCell.whiskerRight ((A.act.overCell_map₂ (X := (c, m)) (Y := (c'', m''))
          (𝟙 (f ≫ f') ×ₘ μ.hom)).comp (A.act.overCell_mapComp (X := (c, m)) (Y := (c', m'))
            (Z := (c'', m'')) (f ×ₘ y) (f' ×ₘ w))) _ |>.comp
        (OverCell.whiskerLeft _ ((A.act.overCell_map₂ (X := (c'', m'')) (Y := (c'', r))
          ((λ_ (𝟙 c'')).inv ×ₘ 𝟙 (v ≫ z'))).comp (A.act.overCell_mapComp (X := (c'', m''))
            (Y := (c'', q)) (Z := (c'', r)) (𝟙 c'' ×ₘ v) (𝟙 c'' ×ₘ z'))))).comp
        ((OverCell.associator_hom _ _ _).comp
          ((OverCell.whiskerLeft _ ((OverCell.associator_inv _ _ _).comp
            ((OverCell.whiskerRight (overCell_actNat A (idNat f') e) _).comp
              (OverCell.associator_hom _ _ _)))).comp (OverCell.associator_inv _ _ _)))))
    (Prod.ext (core_splitFirst f f') (core_splitSecond μ e z'))

/-- The splitting of an identity. -/
theorem actSplit_id (c : C) {y : m ⟶ m} (μ : y ⟶ 𝟙 m) :
    A.act.map₂ (𝟙 (𝟙 c) ×ₘ ((ρ_ y).hom ≫ μ)) ≫ (A.actIdIso c m).hom =
      (actSplit A (𝟙 c) y (𝟙 m)).hom ≫
        ((A.act.map₂ (𝟙 (𝟙 c) ×ₘ μ) ≫ (A.actIdIso c m).hom) ▷ _ ≫ _ ◁ (A.actIdIso c m).hom) ≫
          (λ_ (𝟙 _)).hom :=
  overCell_unique_id (F := A.act) (X := (c, m)) (Y := (c, m))
    ((A.act.overCell_map₂ (X := (c, m)) (Y := (c, m)) (𝟙 (𝟙 c) ×ₘ ((ρ_ y).hom ≫ μ))).comp
      (A.act.overCell_mapId (c, m)))
    ((overCell_actSplit A (𝟙 c) y (𝟙 m)).comp
      (((OverCell.whiskerRight ((A.act.overCell_map₂ (X := (c, m)) (Y := (c, m))
        (𝟙 (𝟙 c) ×ₘ μ)).comp (A.act.overCell_mapId (c, m))) _).comp
          (OverCell.whiskerLeft _ (A.act.overCell_mapId (c, m)))).comp
        (OverCell.leftUnitor_hom (F := A.act) (A.act.idOver (𝟙 (A.act.obj (c, m)))))))
    (Prod.ext (core_idFirst c) (core_idSecond μ))

/-- The splitting at an identity is that of the action of one object. -/
theorem actSplit_identity (e : C) {a b c : M} (y : a ⟶ b) (z : b ⟶ c) :
    (actSplit A (𝟙 e) y z).hom = (A.mergeRight e y z).inv :=
  congrArg (fun i : 𝟙 e ⟶ 𝟙 e ≫ 𝟙 e => A.act.map₂ (a := (e, a)) (b := (e, c)) (i ×ₘ 𝟙 (y ≫ z)) ≫
    (A.actComp (𝟙 e) (𝟙 e) y z).inv) unitors_inv_equal.symm

/-- Splitting a composite of three in two ways. -/
theorem actSplit_assoc (e : C) {a b c d : M} {h : a ⟶ c} {y : a ⟶ b} {z : b ⟶ c} (w : c ⟶ d)
    (μ : h ≅ y ≫ z) :
    (actSplit A (𝟙 e) y (z ≫ w)).hom ≫ _ ◁ (A.mergeRight e z w).inv =
      A.act.map₂ (𝟙 (𝟙 e) ×ₘ ((α_ y z w).inv ≫ μ.inv ▷ w)) ≫ (actSplit A (𝟙 e) h w).hom ≫
        (A.act.map₂ (𝟙 (𝟙 e) ×ₘ μ.hom) ≫ (A.mergeRight e y z).inv) ▷ _ ≫ (α_ _ _ _).hom :=
  overCell_unique_id (F := A.act) (X := (e, a)) (Y := (e, d))
    ((overCell_actSplit A (𝟙 e) y (z ≫ w)).comp
      (OverCell.whiskerLeft _ ((A.act.overCell_map₂ (X := (e, b)) (Y := (e, d))
        ((λ_ (𝟙 e)).inv ×ₘ 𝟙 (z ≫ w))).comp (A.act.overCell_mapComp (X := (e, b)) (Y := (e, c))
          (Z := (e, d)) (𝟙 e ×ₘ z) (𝟙 e ×ₘ w)))))
    ((A.act.overCell_map₂ (X := (e, a)) (Y := (e, d))
        (𝟙 (𝟙 e) ×ₘ ((α_ y z w).inv ≫ μ.inv ▷ w))).comp
      ((overCell_actSplit A (𝟙 e) h w).comp
        ((OverCell.whiskerRight ((A.act.overCell_map₂ (X := (e, a)) (Y := (e, c))
          (𝟙 (𝟙 e) ×ₘ μ.hom)).comp ((A.act.overCell_map₂ (X := (e, a)) (Y := (e, c))
            ((λ_ (𝟙 e)).inv ×ₘ 𝟙 (y ≫ z))).comp (A.act.overCell_mapComp (X := (e, a)) (Y := (e, b))
              (Z := (e, c)) (𝟙 e ×ₘ y) (𝟙 e ×ₘ z)))) _).comp (OverCell.associator_hom _ _ _))))
    (Prod.ext (core_splitAssocFirst e) (core_splitAssocSecond w μ))

end FurtherProofs.EmergentFermions

end
