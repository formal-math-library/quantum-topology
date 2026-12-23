/-
The half-braiding of an endofunctor over the endofunctors at the actions of a monoidal 2-category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FamilyNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquareTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionCommutant
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SpanSquares

/-!
# Half-braidings at the actions

Let `M` be a module 2-category over `C` and let `Y` be a half-braided object among the endofunctors
of `M` over the endofunctors of `M` over `C`. The actions of the objects `c` of `C` are such
endofunctors, so that the half-braiding gives equivalences `Y (c ▷ m) ⟶ c ▷ Y m`. They are natural
in `c` and `m`.

* `FurtherProofs.EmergentFermions.natSquare_naturality`: the naturality squares of a half-braiding
  are natural in the object.
* `FurtherProofs.EmergentFermions.crossApp`, `FurtherProofs.EmergentFermions.crossObject`,
  `FurtherProofs.EmergentFermions.crossAction`: the half-braiding at the actions of objects, with
  its naturality in either variable.
* `FurtherProofs.EmergentFermions.crossTrans`: the transformation of two variables.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (SpanCell compSpan idSpan spanCell_compSpan_iff
  spanCell_idSpan_iff)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q] (T : R ⥤ᵖ Q)
  {a b c d : R}

/-- The image of a composite, before a 2-morphism. -/
theorem core_mapTwice {p q r : a ⟶ b} {z : T.obj a ⟶ T.obj b} {α : p ⟶ q} {β : q ⟶ r} {γ : p ⟶ r}
    (h : γ = α ≫ β) (ν : T.map r ⟶ z) : T.map₂ γ ≫ ν = T.map₂ α ≫ T.map₂ β ≫ ν := by
  rw [h, T.map₂_comp_assoc]

/-- The comparison of an identity with itself drops to an identity square. -/
theorem core_underUnit {z : Q} (h : T.obj a ⟶ z) :
    LegsComm (underUnit T (Iso.refl h)) (unitSquare h) (T.mapId a).hom (𝟙 (𝟙 z)) := by
  simp [LegsComm, underUnit, unitSquare]

/-- The image of a composite of three, between composition constraints. -/
theorem core_mapSquareTwice {p q : a ⟶ b} {x : a ⟶ c} {y : c ⟶ b} {x' : a ⟶ d} {y' : d ⟶ b}
    (α : x ≫ y ⟶ p) (β : p ⟶ q) (γ : q ⟶ x' ≫ y') :
    (T.mapComp x y).inv ≫ T.map₂ (α ≫ β ≫ γ) ≫ (T.mapComp x' y').hom =
      ((T.mapComp x y).inv ≫ T.map₂ α) ≫ T.map₂ β ≫ T.map₂ γ ≫ (T.mapComp x' y').hom := by
  simp

/-- A 2-morphism with an identity first. -/
theorem core_orderFirst {x y : a ⟶ b} (η : x ⟶ y) :
    (λ_ x).inv ≫ 𝟙 (𝟙 a) ▷ x ≫ 𝟙 a ◁ η ≫ (λ_ y).hom = η := by
  simp

/-- A 2-morphism with an identity last. -/
theorem core_orderSecond {x y : a ⟶ b} (η : x ⟶ y) :
    (ρ_ x).inv ≫ η ▷ 𝟙 b ≫ y ◁ 𝟙 (𝟙 b) ≫ (ρ_ y).hom = η := by
  simp

/-- An identity next to an identity. -/
theorem core_unitFirst (a : R) :
    (λ_ (𝟙 a)).inv ≫ 𝟙 (𝟙 a) ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a) = 𝟙 (𝟙 a) := by
  simp

/-- A 2-morphism to an identity, next to an identity. -/
theorem core_unitSecond {x : a ⟶ a} (η : x ⟶ 𝟙 a) :
    (ρ_ x).inv ≫ η ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a) = η := by
  simp [unitors_equal]

/-- The middle factors of a composite are exchanged, with identities first. -/
theorem core_orderComp (f : a ⟶ b) (g : b ⟶ c) :
    (λ_ (f ≫ g)).inv ≫ (ρ_ (𝟙 a)).inv ▷ (f ≫ g) ≫ (𝟙 a ≫ 𝟙 a) ◁ 𝟙 (f ≫ g) ≫
      (α_ (𝟙 a) (𝟙 a) (f ≫ g)).hom ≫ 𝟙 a ◁ ((α_ (𝟙 a) f g).inv ≫
        (λ_ f ≪≫ (ρ_ f).symm).hom ▷ g ≫ (α_ f (𝟙 b) g).hom) ≫ (α_ (𝟙 a) f (𝟙 b ≫ g)).inv ≫
      (λ_ f).hom ▷ (𝟙 b ≫ g) ≫ f ◁ (λ_ g).hom = 𝟙 (f ≫ g) := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  bicategory

/-- The middle factors of a composite are exchanged, with identities last. -/
theorem core_moduleComp {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (η : h ⟶ f ≫ g) :
    (ρ_ h).inv ≫ η ▷ 𝟙 c ≫ (f ≫ g) ◁ (λ_ (𝟙 c)).inv ≫
      (α_ f g (𝟙 c ≫ 𝟙 c)).hom ≫ f ◁ ((α_ g (𝟙 c) (𝟙 c)).inv ≫
        (ρ_ g ≪≫ (λ_ g).symm).hom ▷ 𝟙 c ≫ (α_ (𝟙 b) g (𝟙 c)).hom) ≫
      (α_ f (𝟙 b) (g ≫ 𝟙 c)).inv ≫ (ρ_ f).hom ▷ (g ≫ 𝟙 c) ≫ f ◁ (ρ_ g).hom = η := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  bicategory

end Plain

section Natural

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The naturality squares of a half-braiding are natural in the object. -/
theorem natSquare_naturality {a : LinearModuleEnd k A} (h : TwoHalfBraiding (OppEnd.monoidal k A) a)
    {Z Z' : LinearModuleEnd k A} (u : Z ⟶ Z') {m m' : M} (x : m ⟶ m') :
    SquareComm
      (pasteNat (a.1.toPseudofunctor.mapSquare (u.hom.trans.naturality x))
        ((h.app Z').hom.trans.naturality x))
      (pasteNat ((h.app Z).hom.trans.naturality x) (u.hom.trans.naturality (a.1.map x)))
      (natSquare k A h.squares u m).hom (natSquare k A h.squares u m').hom :=
  (((squareComm_readLeft k A a u x).inv _ _).whiskerRight _).comp
    (SquareComm.comp (C := M) ((h.squares u).hom.hom.1.as.naturality x)
      ((squareComm_readRight k A u a x).whiskerLeft _))

end Natural

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A))) {c c' c'' : C} {m m' m'' : M}

/-- The half-braiding at the action of an object, `Y (c ▷ m) ⟶ c ▷ Y m`. -/
abbrev crossApp (c : C) (m : M) :
    X.obj.1.obj (A.actObj c m) ⟶ A.actObj c (X.obj.1.obj m) :=
  (X.braiding.app ((comm k A).obj c)).hom.trans.app m

/-- It is natural in the object of the module. -/
abbrev crossObject (c : C) {m m' : M} (x : m ⟶ m') :
    X.obj.1.map ((A.actBy c).map x) ≫ crossApp X c m' ≅
      crossApp X c m ≫ (A.actBy c).map (X.obj.1.map x) :=
  (X.braiding.app ((comm k A).obj c)).hom.trans.naturality x

/-- It is natural in the acting object. -/
abbrev crossAction {c c' : C} (f : c ⟶ c') (m : M) :
    X.obj.1.map ((actTrans A f).app m) ≫ crossApp X c' m ≅
      crossApp X c m ≫ (actTrans A f).app (X.obj.1.obj m) :=
  natSquare k (evalModule k A) X.braiding.squares ((comm k A).map f) m

/-- An action of 1-morphisms acts on the module first and then on the acting object. -/
def actOrder {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    A.actHom f x ≅ (A.actBy c).map x ≫ (actTrans A f).app m' :=
  A.actHomIso (λ_ f).symm (ρ_ x).symm ≪≫ (A.actComp (𝟙 c) f x (𝟙 m')).symm

/-- The half-braiding at the actions is natural in both variables. -/
def crossNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    X.obj.1.map (A.actHom f x) ≫ crossApp X c' m' ≅
      crossApp X c m ≫ A.actHom f (X.obj.1.map x) :=
  whiskerRightIso (X.obj.1.map₂Iso (actOrder f x) ≪≫ X.obj.1.mapComp _ _) _ ≪≫
    sqVPaste (crossObject X c x) (crossAction X f m') ≪≫
    whiskerLeftIso _ (actOrder f (X.obj.1.map x)).symm

/-- The action followed by the endofunctor. -/
abbrev crossSource : C × M ⥤ᵖ M := A.act.comp X.obj.1.toPseudofunctor

/-- The squares of the half-braiding at the actions. -/
abbrev CrossSquare (p : (c, m) ⟶ (c', m')) (q : (c, X.obj.1.obj m) ⟶ (c', X.obj.1.obj m')) :
    Type w₂ :=
  (crossSource X).map p ≫ crossApp X c' m' ≅ crossApp X c m ≫ A.act.map q

/-- The naturality in the object of the module, at a pair of 1-morphisms. -/
abbrev objectSpan (c : C) (x : m ⟶ m') : CrossSquare X (𝟙 c ×ₘ x) (𝟙 c ×ₘ X.obj.1.map x) :=
  crossObject X c x

/-- The naturality in the acting object, at a pair of 1-morphisms. -/
abbrev actionSpan (f : c ⟶ c') (m : M) : CrossSquare X (f ×ₘ 𝟙 m) (f ×ₘ 𝟙 (X.obj.1.obj m)) :=
  crossAction X f m

/-- The naturality in both variables, at a pair of 1-morphisms. -/
abbrev crossSpan (f : c ⟶ c') (x : m ⟶ m') : CrossSquare X (f ×ₘ x) (f ×ₘ X.obj.1.map x) :=
  crossNat X f x

/-- The square at the identity of an object and an object of the module. -/
abbrev identitySpan (c : C) (m : M) : CrossSquare X (𝟙 (c, m)) (𝟙 (c, X.obj.1.obj m)) :=
  idSpan (crossSource X) A.act (X := (c, m)) (X' := (c, X.obj.1.obj m)) (crossApp X c m)

/-- The naturality in the object of the module is compatible with 2-morphisms. -/
theorem objectSpan_map₂ (c : C) {x x' : m ⟶ m'} (ξ : x ⟶ x') :
    SpanCell (crossSource X) A.act (objectSpan X c x) (objectSpan X c x') (𝟙 (𝟙 c) ×ₘ ξ)
      (𝟙 (𝟙 c) ×ₘ X.obj.1.map₂ ξ) :=
  (X.braiding.app ((comm k A).obj c)).hom.trans.naturality_naturality ξ

/-- The naturality in the object of the module at an identity. -/
theorem objectSpan_id (c : C) (m : M) :
    SpanCell (crossSource X) A.act (objectSpan X c (𝟙 m)) (identitySpan X c m) (𝟙 _)
      (𝟙 (𝟙 c) ×ₘ (X.obj.1.mapId m).hom) := by
  have h : LegsComm (crossObject X c (𝟙 m)) (unitSquare (crossApp X c m)) _ _ :=
    ((X.braiding.app ((comm k A).obj c)).hom.trans.naturality_id m).symm
  refine spanCell_idSpan_iff.2 (h.of_eq ?_ (congrArg (_ ≫ ·) (actBy_mapId A c _)))
  refine (congrArg (fun z => X.obj.1.map₂ z ≫ _) (actBy_mapId A c m)).trans ?_
  exact ((congrArg (· ≫ _) ((crossSource X).map₂_id _)).trans (Category.id_comp _)).symm

/-- The naturality in the object of the module at a composite. -/
theorem objectSpan_comp (c : C) (x : m ⟶ m') (y : m' ⟶ m'') :
    SpanCell (crossSource X) A.act (objectSpan X c (x ≫ y))
      (compSpan _ _ (objectSpan X c x) (objectSpan X c y)) ((ρ_ (𝟙 c)).inv ×ₘ 𝟙 (x ≫ y))
      ((ρ_ (𝟙 c)).inv ×ₘ (X.obj.1.mapComp x y).hom) := by
  have h : LegsComm (crossObject X c (x ≫ y)) (sqVPaste (crossObject X c x) (crossObject X c y))
      _ _ := ((X.braiding.app ((comm k A).obj c)).hom.trans.naturality_comp x y).symm
  refine spanCell_compSpan_iff.2 (h.of_eq
    (core_mapTwice (Q := M) X.obj.1.toPseudofunctor rfl _) (Eq.symm ?_))
  exact core_mapTwice (Q := M) A.act (a := (c, X.obj.1.obj m)) (b := (c, X.obj.1.obj m''))
    (α := 𝟙 (𝟙 c) ×ₘ (X.obj.1.mapComp x y).hom) (β := (ρ_ (𝟙 c)).inv ×ₘ 𝟙 _)
    (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm) _

/-- The naturality in the acting object is compatible with 2-morphisms. -/
theorem actionSpan_map₂ {f g : c ⟶ c'} (η : f ⟶ g) (m : M) :
    SpanCell (crossSource X) A.act (actionSpan X f m) (actionSpan X g m) (η ×ₘ 𝟙 (𝟙 m))
      (η ×ₘ 𝟙 (𝟙 (X.obj.1.obj m))) :=
  natSquare_map₂ k (evalModule k A) X.braiding ((comm k A).map₂ η) m

/-- The naturality in the acting object at an identity. -/
theorem actionSpan_id (c : C) (m : M) :
    SpanCell (crossSource X) A.act (actionSpan X (𝟙 c) m) (identitySpan X c m) (𝟙 _)
      (𝟙 _) := by
  have h := natSquare_map₂ k (evalModule k A) X.braiding ((comm k A).mapId c).hom m
  rw [natSquare_id] at h
  exact spanCell_idSpan_iff.2 ((h.comp (core_underUnit (Q := M) _ _)).of_eq
    (core_mapTwice (Q := M) X.obj.1.toPseudofunctor rfl _) (Category.comp_id _))

/-- The naturality in the acting object at a composite. -/
theorem actionSpan_comp (f : c ⟶ c') (g : c' ⟶ c'') (m : M) :
    SpanCell (crossSource X) A.act (actionSpan X (f ≫ g) m)
      (compSpan _ _ (actionSpan X f m) (actionSpan X g m)) (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 m)).inv)
      (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (X.obj.1.obj m))).inv) := by
  have h := (natSquare_map₂ k (evalModule k A) X.braiding ((comm k A).mapComp f g).hom m).comp
    (natSquare_comp k (evalModule k A) X.braiding ((comm k A).map f) ((comm k A).map g) m)
  exact spanCell_compSpan_iff.2 (h.of_eq
    (core_mapTwice (Q := M) X.obj.1.toPseudofunctor rfl _) (Category.comp_id _))

/-- The naturality in the two variables exchanges. -/
theorem spanCell_exchange (f : c ⟶ c') (x : m ⟶ m') :
    SpanCell (crossSource X) A.act (compSpan _ _ (objectSpan X c x) (actionSpan X f m'))
      (compSpan _ _ (actionSpan X f m) (objectSpan X c' x))
      ((λ_ f ≪≫ (ρ_ f).symm).hom ×ₘ (ρ_ x ≪≫ (λ_ x).symm).hom)
      ((λ_ f ≪≫ (ρ_ f).symm).hom ×ₘ (ρ_ (X.obj.1.map x) ≪≫ (λ_ (X.obj.1.map x)).symm).hom) :=
  SpanCell.of_legsComm ((LegsComm.of_transpose (crossAction X f m) (crossAction X f m')
    ((natSquare_naturality k (evalModule k A) X.braiding ((comm k A).map f) x).inv _ _)).of_eq
      (core_mapSquareTwice (Q := M) X.obj.1.toPseudofunctor _ _ _) rfl)

/-- The naturality in both variables, split. -/
theorem spanCell_order (f : c ⟶ c') (x : m ⟶ m') :
    SpanCell (crossSource X) A.act (crossSpan X f x)
      (compSpan _ _ (objectSpan X c x) (actionSpan X f m')) ((λ_ f).inv ×ₘ (ρ_ x).inv)
      ((λ_ f).inv ×ₘ (ρ_ (X.obj.1.map x)).inv) :=
  spanCell_compSpan_iff.2 (LegsComm.of_eq (LegsComm.inv _ _
    (OppEnd.core_legsConj (Q := M) (X.obj.1.map₂Iso (actOrder f x) ≪≫ X.obj.1.mapComp _ _).symm
      (actOrder f (X.obj.1.map x)).symm (sqVPaste (crossObject X c x) (crossAction X f m'))))
    (core_mapTwice (Q := M) X.obj.1.toPseudofunctor rfl _) rfl)

/-- The naturality in both variables, joined. -/
theorem spanCell_order_inv (f : c ⟶ c') (x : m ⟶ m') :
    SpanCell (crossSource X) A.act (compSpan _ _ (objectSpan X c x) (actionSpan X f m'))
      (crossSpan X f x) ((λ_ f).hom ×ₘ (ρ_ x).hom) ((λ_ f).hom ×ₘ (ρ_ (X.obj.1.map x)).hom) :=
  let s : (f ×ₘ x : (c, m) ⟶ (c', m')) ≅ (𝟙 c ×ₘ x) ≫ (f ×ₘ 𝟙 m') :=
    Iso.prod (λ_ f).symm (ρ_ x).symm
  let t : (f ×ₘ X.obj.1.map x : (c, X.obj.1.obj m) ⟶ (c', X.obj.1.obj m')) ≅
      (𝟙 c ×ₘ X.obj.1.map x) ≫ (f ×ₘ 𝟙 (X.obj.1.obj m')) :=
    Iso.prod (λ_ f).symm (ρ_ (X.obj.1.map x)).symm
  SpanCell.inv (s := s) (t := t) (spanCell_order X f x)

/-- The naturality in both variables is compatible with 2-morphisms. -/
theorem crossSpan_map₂ {f g : c ⟶ c'} (η : f ⟶ g) {x y : m ⟶ m'} (ξ : x ⟶ y) :
    SpanCell (crossSource X) A.act (crossSpan X f x) (crossSpan X g y) (η ×ₘ ξ)
      (η ×ₘ X.obj.1.map₂ ξ) :=
  ((spanCell_order X f x).comp (((objectSpan_map₂ X c ξ).whiskerRight _).comp
    ((SpanCell.whiskerLeft _ (actionSpan_map₂ X η m')).comp (spanCell_order_inv X g y)))).of_eq
    (Prod.ext (core_orderFirst η) (core_orderSecond ξ))
    (Prod.ext (core_orderFirst η) (core_orderSecond (X.obj.1.map₂ ξ)))

/-- The naturality in both variables at identities. -/
theorem crossSpan_id (c : C) (m : M) :
    SpanCell (crossSource X) A.act (crossSpan X (𝟙 c) (𝟙 m)) (identitySpan X c m) (𝟙 _)
      (𝟙 (𝟙 c) ×ₘ (X.obj.1.mapId m).hom) :=
  ((spanCell_order X (𝟙 c) (𝟙 m)).comp (((objectSpan_id X c m).whiskerRight _).comp
    ((SpanCell.leftUnitor_hom _).comp (actionSpan_id X c m)))).of_eq
    (Prod.ext (core_unitFirst c) (core_unitSecond (𝟙 (𝟙 m))))
    (Prod.ext (core_unitFirst c) (core_unitSecond (X.obj.1.mapId m).hom))

/-- The naturality in both variables at composites. -/
theorem crossSpan_comp (f : c ⟶ c') (g : c' ⟶ c'') (x : m ⟶ m') (y : m' ⟶ m'') :
    SpanCell (crossSource X) A.act (crossSpan X (f ≫ g) (x ≫ y))
      (compSpan _ _ (crossSpan X f x) (crossSpan X g y)) (𝟙 _)
      (𝟙 (f ≫ g) ×ₘ (X.obj.1.mapComp x y).hom) :=
  ((spanCell_order X (f ≫ g) (x ≫ y)).comp (((objectSpan_comp X c x y).whiskerRight _).comp
    ((SpanCell.whiskerLeft _ (actionSpan_comp X f g m'')).comp
      ((SpanCell.associator_hom _ _ _).comp
        ((SpanCell.whiskerLeft _ ((SpanCell.associator_inv _ _ _).comp
          (((spanCell_exchange X f y).whiskerRight _).comp (SpanCell.associator_hom _ _ _)))).comp
          ((SpanCell.associator_inv _ _ _).comp (((spanCell_order_inv X f x).whiskerRight _).comp
            (SpanCell.whiskerLeft _ (spanCell_order_inv X g y))))))))).of_eq
    (Prod.ext (core_orderComp f g) (core_moduleComp (𝟙 (x ≫ y))))
    (Prod.ext (core_orderComp f g) (core_moduleComp (X.obj.1.mapComp x y).hom))

/-- **The half-braiding at the actions**, as a transformation of two variables. -/
def crossTrans : A.act.comp X.obj.1.toPseudofunctor ⟶
    ((Pseudofunctor.id C).prod X.obj.1.toPseudofunctor).comp A.act where
  app p := crossApp X p.1 p.2
  naturality f := crossNat X f.1 f.2
  naturality_naturality η := crossSpan_map₂ X η.1 η.2
  naturality_id p := ((spanCell_idSpan_iff.1 (crossSpan_id X p.1 p.2)).of_eq
    ((congrArg (· ≫ _) ((crossSource X).map₂_id _)).trans (Category.id_comp _)) rfl).symm
  naturality_comp f g := ((spanCell_compSpan_iff.1 (crossSpan_comp X f.1 g.1 f.2 g.2)).of_eq
    ((congrArg (· ≫ _) ((crossSource X).map₂_id _)).trans (Category.id_comp _)) rfl).symm

end FurtherProofs.EmergentFermions

end
