import Canon.Lemmas.FurtherTheory.RelativeDeligneFunctor

/-!
# The relative Deligne product up to equivalence

Let `B` be a braided fusion category. A homomorphism of two variables on the module categories of
`B` that is equivalent to a relative Deligne product is one: the universal balanced functors are
carried along the equivalence.

## Main definitions

* `FurtherTheory.RelativeDeligne.pushed`: the values of an equivalent homomorphism as products.
* `FurtherTheory.RelativeDeligne.ofEquivalence`: an equivalent homomorphism is a relative Deligne
  product.
-/

universe w v u v₁ u₁

open CategoryTheory Bicategory TensorCat TensorCat.Suspension CategoryTheory.SemisimpleModuleCat
open MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.OplaxLeftLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherTheory.RelativeDeligne

section Push

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- Transport of a dense multilinear functor along an equivalence is dense. -/
theorem isDense_pushObj {Sh : ActionShape.{w, v, u} k A}
    {P Q : CategoryTheory.SemisimpleModuleCat.{v, u} k A} (e : Bicategory.Equivalence P Q)
    {Φ : Multi Sh P} (h : Φ.IsDense) : (Multi.pushObj e.hom Φ).IsDense := by
  have i (T : CategoryTheory.SemisimpleModuleCat.{v, u} k A) :
      precomp T e.hom ⋙ Φ.restrict T ≅ (Multi.pushObj e.hom Φ).restrict T :=
    NatIso.ofComponents (fun F => Multi.pushComp e.hom F Φ) fun {F G} η =>
      Multi.hom_ext fun i => (Category.comp_id _).trans (Category.id_comp _).symm
  have he (T : CategoryTheory.SemisimpleModuleCat.{v, u} k A) : (precomp T e.hom).IsEquivalence :=
    (e.precompEquivalence T).isEquivalence_functor
  refine ⟨fun T => ?_, fun T => ?_⟩
  · have := h.faithful T
    exact Functor.Faithful.of_iso (i T)
  · have := h.full T
    exact Functor.Full.of_iso (i T)

variable [BraidedCategory A]

/-- Transport of a universal pairing along an equivalence is universal. -/
theorem isUniversal_pushObj {X Y P Q : CategoryTheory.SemisimpleModuleCat.{v, u} k A}
    (e : Bicategory.Equivalence P Q) {p : Pairing X Y P} (h : p.IsUniversal) :
    Multi.IsUniversal (Multi.pushObj e.hom p) where
  crossed := h.crossed.pushObj e.hom
  dense := isDense_pushObj e h.dense
  lifts q hq := by
    obtain ⟨F, ⟨i⟩⟩ := h.lifts q hq
    exact ⟨e.inv ≫ F, ⟨(Multi.pushComp e.hom (e.inv ≫ F) p).symm ≪≫
      (p.restrict _).mapIso ((Bicategory.associator _ _ _).symm ≪≫
        whiskerRightIso e.unit.symm F ≪≫ Bicategory.leftUnitor F) ≪≫ i⟩⟩

end Push

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction braidedRightAction

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  (P : Products.{w, v, u} k Bᴹᵒᵖ)
  {T : Pseudofunctor (CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ ×
    CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)
      (CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)}
  (e : Bicategory.Equivalence P.tensor T)

/-- The component of `e` at two module categories. -/
def component (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) : P.obj X Y ⟶ T.obj (X, Y) :=
  e.hom.app (X, Y)

/-- The values of an equivalent homomorphism as chosen products. -/
def pushed : Products.{w, v, u} k Bᴹᵒᵖ where
  obj X Y := T.obj (X, Y)
  pairing X Y := Multi.pushObj (component P e X Y) (P.pairing X Y)
  isUniversal X Y := isUniversal_pushObj (appEquivalence e (X, Y)) (P.isUniversal X Y)

variable {X X' X'' Y Y' Y'' : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}

/-- The isomorphisms `T(F, G) (x ⊠ y) ≅ F x ⊠ G y` as one of pairings. -/
def pushedIso (F : X ⟶ X') (G : Y ⟶ Y') :
    Multi.pushObj (T.map (F ×ₘ G)) ((pushed P e).pairing X Y) ≅ (pushed P e).tensorTarget F G :=
  (Multi.pushComp _ _ _).symm ≪≫
    ((P.pairing X Y).restrict _).mapIso (e.hom.naturality (F ×ₘ G)).symm ≪≫
      Multi.pushComp _ _ _ ≪≫ (Multi.push (component P e X' Y')).mapIso (P.tensorHomIso F G) ≪≫
        Multi.pushReindex _ _ _

/-- The component of a 2-isomorphism. -/
def cellIso {F F' : X ⟶ Y} (α : F ≅ F') (x : X.carrier) : F.functor.obj x ≅ F'.functor.obj x where
  hom := α.hom.1.app x
  inv := α.inv.1.app x
  hom_inv_id := congrArg (fun t => t.1.app x) α.hom_inv_id
  inv_hom_id := congrArg (fun t => t.1.app x) α.inv_hom_id

/-- The square of `e` at two module functors. -/
def square (F : X ⟶ X') (G : Y ⟶ Y') :
    P.tensorHom F G ≫ component P e X' Y' ≅ component P e X Y ≫ T.map (F ×ₘ G) :=
  e.hom.naturality (F ×ₘ G)

/-- The square of `e` at `x ⊠ y`. -/
def squareIso (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) :
    (component P e X' Y').functor.obj ((P.tensorHom F G).functor.obj (P.pure x y)) ≅
      (T.map (F ×ₘ G)).functor.obj ((component P e X Y).functor.obj (P.pure x y)) :=
  cellIso (square P e F G) (P.pure x y)

/-- The isomorphism `T(F, G) (x ⊠ y) ≅ F x ⊠ G y`. -/
def pushedMap (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) :
    (T.map (F ×ₘ G)).functor.obj ((component P e X Y).functor.obj (P.pure x y)) ≅
      (component P e X' Y').functor.obj (P.pure (F.functor.obj x) (G.functor.obj y)) :=
  (squareIso P e F G x y).symm ≪≫ (component P e X' Y').functor.mapIso (P.boxMap F G x y)

/-- The isomorphism of pairings has these components. -/
theorem pushedIso_app (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) :
    (pushedIso P e F G).hom.nat.app (x, y) = (pushedMap P e F G x y).hom := by
  change 𝟙 _ ≫ (squareIso P e F G x y).inv ≫ 𝟙 _ ≫
    (component P e X' Y').functor.map (P.boxMap F G x y).hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- The isomorphisms commute with the module transformations. -/
theorem pushedMap_map₂ {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} (η : F ⟶ F') (θ : G ⟶ G') (x : X.carrier)
    (y : Y.carrier) :
    (T.map₂ (η ×ₘ θ)).1.app ((component P e X Y).functor.obj (P.pure x y)) ≫
        (pushedMap P e F' G' x y).hom =
      (pushedMap P e F G x y).hom ≫
        (component P e X' Y').functor.map (P.pureHom (η.1.app x) (θ.1.app y)) := by
  have h : (component P e X' Y').functor.map ((P.tensorHom₂ η θ).1.app (P.pure x y)) ≫
      (squareIso P e F' G' x y).hom = (squareIso P e F G x y).hom ≫
      (T.map₂ (η ×ₘ θ)).1.app ((component P e X Y).functor.obj (P.pure x y)) :=
    congrArg (fun t : P.tensor.map (F ×ₘ G) ≫ e.hom.app (X', Y') ⟶
        e.hom.app (X, Y) ≫ T.map (F' ×ₘ G') => t.1.app (P.pure x y))
      (e.hom.naturality_naturality (f := F ×ₘ G) (g := F' ×ₘ G') (η ×ₘ θ))
  have h' := congrArg (component P e X' Y').functor.map (P.tensorHom₂_app η θ x y)
  simp only [Functor.map_comp] at h'
  simp only [pushedMap, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← h', ← cancel_epi (squareIso P e F G x y).hom, ← reassoc_of% h,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

/-- The isomorphisms commute with composition. -/
theorem pushedMap_comp (F : X ⟶ X') (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'') (x : X.carrier)
    (y : Y.carrier) :
    (T.mapComp (F ×ₘ G) (F' ×ₘ G')).hom.1.app ((component P e X Y).functor.obj (P.pure x y)) ≫
        (T.map (F' ×ₘ G')).functor.map (pushedMap P e F G x y).hom ≫
          (pushedMap P e F' G' (F.functor.obj x) (G.functor.obj y)).hom =
      (pushedMap P e (F ≫ F') (G ≫ G') x y).hom := by
  have h : (squareIso P e (F ≫ F') (G ≫ G') x y).hom ≫
      (T.mapComp (F ×ₘ G) (F' ×ₘ G')).hom.1.app ((component P e X Y).functor.obj (P.pure x y)) =
      (component P e X'' Y'').functor.map ((P.tensorComp F F' G G').hom.1.app (P.pure x y)) ≫
        𝟙 _ ≫ (square P e F' G').hom.1.app ((P.tensorHom F G).functor.obj (P.pure x y)) ≫ 𝟙 _ ≫
          (T.map (F' ×ₘ G')).functor.map (squareIso P e F G x y).hom ≫ 𝟙 _ :=
    congrArg (fun t : P.tensor.map ((F ×ₘ G) ≫ (F' ×ₘ G')) ≫ e.hom.app (X'', Y'') ⟶
        e.hom.app (X, Y) ≫ T.map (F ×ₘ G) ≫ T.map (F' ×ₘ G') => t.1.app (P.pure x y))
      (e.hom.naturality_comp (F ×ₘ G) (F' ×ₘ G'))
  simp only [Category.id_comp, Category.comp_id] at h
  have h' := congrArg (component P e X'' Y'').functor.map (P.tensorComp_app F F' G G' x y)
  simp only [Functor.map_comp] at h'
  have h'' : (component P e X'' Y'').functor.map
        ((P.tensorHom F' G').functor.map (P.boxMap F G x y).hom) ≫
        (squareIso P e F' G' (F.functor.obj x) (G.functor.obj y)).hom =
      (square P e F' G').hom.1.app ((P.tensorHom F G).functor.obj (P.pure x y)) ≫
        (T.map (F' ×ₘ G')).functor.map ((component P e X' Y').functor.map (P.boxMap F G x y).hom) :=
    (square P e F' G').hom.1.naturality (P.boxMap F G x y).hom
  simp only [pushedMap, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Functor.map_comp]
  rw [← cancel_epi (squareIso P e (F ≫ F') (G ≫ G') x y).hom, reassoc_of% h, Iso.hom_inv_id_assoc,
    ← h', ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← reassoc_of% h'', Iso.hom_inv_id_assoc]

/-- The isomorphisms commute with the identities. -/
theorem pushedMap_id (x : X.carrier) (y : Y.carrier) :
    (T.mapId (X, Y)).hom.1.app ((component P e X Y).functor.obj (P.pure x y)) =
      (pushedMap P e (𝟙 X) (𝟙 Y) x y).hom := by
  have h : (squareIso P e (𝟙 X) (𝟙 Y) x y).hom ≫
      (T.mapId (X, Y)).hom.1.app ((component P e X Y).functor.obj (P.pure x y)) =
      (component P e X Y).functor.map ((P.tensorId X Y).hom.1.app (P.pure x y)) ≫ 𝟙 _ ≫ 𝟙 _ :=
    congrArg (fun t : P.tensor.map (𝟙 (X, Y)) ≫ e.hom.app (X, Y) ⟶
        e.hom.app (X, Y) ≫ 𝟙 (T.obj (X, Y)) => t.1.app (P.pure x y))
      (e.hom.naturality_id (X, Y))
  simp only [Category.comp_id] at h
  simp only [pushedMap, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← cancel_epi (squareIso P e (𝟙 X) (𝟙 Y) x y).hom, h, Iso.hom_inv_id_assoc, P.tensorId_app]

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B] (P : Products.{w, v, max u v} k Bᴹᵒᵖ)
  {T : Pseudofunctor (CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ ×
    CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)
      (CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
  (e : Bicategory.Equivalence P.tensor T)

set_option backward.isDefEq.respectTransparency false in
/-- **A homomorphism equivalent to the relative Deligne product is one.** -/
def ofEquivalence : RelativeDeligneFunctor T where
  box X Y := (pushed P e).balanced X Y
  isRelativeDeligneProduct X Y := (pushed P e).isRelativeDeligneProduct_balanced X Y
  boxLinear X Y y := (pushed P e).balancedLeftLinear X Y y
  lineator_natural X Y a x {_ _} g :=
    TensorCat.Suspension.lineator_natural ((pushed P e).isUniversal X Y).crossed a x g
  lineator_balancing X Y a x b y :=
    TensorCat.Suspension.lineator_balancing ((pushed P e).isUniversal X Y).crossed a x b y
  boxMap F G x y := Multi.appIso (pushedIso P e F G) (x, y)
  boxMap_natural {_ _ _ _} F G {x₁ x₂ y₁ y₂} f g := by
    change (T.map (F ×ₘ G)).functor.map ((pushed P e).pureHom f (𝟙 y₁) ≫
        (pushed P e).pureHom (𝟙 x₂) g) ≫ (Multi.appIso (pushedIso P e F G) (x₂, y₂)).hom =
      (Multi.appIso (pushedIso P e F G) (x₁, y₁)).hom ≫
        (pushed P e).pureHom (F.functor.map f) (𝟙 _) ≫ (pushed P e).pureHom (𝟙 _) (G.functor.map g)
    rw [Products.pureHom_comp, Products.pureHom_comp, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]
    exact (pushedIso P e F G).hom.nat.naturality (X := (x₁, y₁)) (Y := (x₂, y₂)) (f, g)
  boxMap_balancing F G x b y := by
    let l := ((pushed P e).pairing _ _).lin (.inl ()) (x, y) (mop b)
    let r := ((pushed P e).pairing _ _).lin (.inr ()) (x, y) (mop b)
    let l' := ((pushed P e).pairing _ _).lin (.inl ()) (F.functor.obj x, G.functor.obj y) (mop b)
    let r' := ((pushed P e).pairing _ _).lin (.inr ()) (F.functor.obj x, G.functor.obj y) (mop b)
    have hl : (pushedIso P e F G).hom.nat.app (x ⊙ᵣ mop b, y) ≫
        (pushed P e).pureHom (δᵣ F.functor x (mop b)) (𝟙 (G.functor.obj y)) ≫ l'.hom =
      ((T.map (F ×ₘ G)).functor.map l.hom ≫ δᵣ (T.map (F ×ₘ G)).functor _ (mop b)) ≫
        (pushedIso P e F G).hom.nat.app (x, y) ⊵ᵣ mop b :=
      (pushedIso P e F G).hom.comm (.inl ()) (x, y) (mop b)
    have hr : (pushedIso P e F G).hom.nat.app (x, y ⊙ᵣ mop b) ≫
        (pushed P e).pureHom (𝟙 (F.functor.obj x)) (δᵣ G.functor y (mop b)) ≫ r'.hom =
      ((T.map (F ×ₘ G)).functor.map r.hom ≫ δᵣ (T.map (F ×ₘ G)).functor _ (mop b)) ≫
        (pushedIso P e F G).hom.nat.app (x, y) ⊵ᵣ mop b :=
      (pushedIso P e F G).hom.comm (.inr ()) (x, y) (mop b)
    change (T.map (F ×ₘ G)).functor.map (l.hom ≫ r.inv) ≫
        (pushedIso P e F G).hom.nat.app (x, y ⊙ᵣ mop b) ≫
          (pushed P e).pureHom (𝟙 (F.functor.obj x)) (δᵣ G.functor y (mop b)) =
      (pushedIso P e F G).hom.nat.app (x ⊙ᵣ mop b, y) ≫
        (pushed P e).pureHom (δᵣ F.functor x (mop b)) (𝟙 (G.functor.obj y)) ≫ l'.hom ≫ r'.inv
    rw [← cancel_mono r'.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hl, hr, Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  boxMap_lineator F G a x y := (Category.assoc _ _ _).symm.trans
    ((pushedIso P e F G).hom.comm (.inl ()) (x, y) (mop a)).symm
  boxMap_map₂ η θ x y := by
    change _ ≫ (pushedIso P e _ _).hom.nat.app (x, y) = (pushedIso P e _ _).hom.nat.app (x, y) ≫
      (pushed P e).pureHom (η.1.app x) (𝟙 _) ≫ (pushed P e).pureHom (𝟙 _) (θ.1.app y)
    rw [Products.pureHom_comp, Category.comp_id, Category.id_comp, pushedIso_app, pushedIso_app]
    exact pushedMap_map₂ P e η θ x y
  boxMap_comp F F' G G' x y := by
    change _ ≫ (T.map (F' ×ₘ G')).functor.map ((pushedIso P e F G).hom.nat.app (x, y)) ≫
      (pushedIso P e F' G').hom.nat.app (F.functor.obj x, G.functor.obj y) =
        (pushedIso P e (F ≫ F') (G ≫ G')).hom.nat.app (x, y)
    rw [pushedIso_app, pushedIso_app, pushedIso_app]
    exact pushedMap_comp P e F F' G G' x y
  boxMap_id X Y x y := (pushedMap_id P e x y).trans (pushedIso_app P e (𝟙 X) (𝟙 Y) x y).symm

end Fusion

end FurtherTheory.RelativeDeligne
