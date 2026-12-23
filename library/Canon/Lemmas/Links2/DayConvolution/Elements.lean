import Canon.CategoryTheory.Linear.FreeCocompletion
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Day convolutions of linear presheaves by elements

Let `F` and `G` be linear presheaves on a linear monoidal category and `d` a Day convolution of
them. Elements `f` of `F(X)` and `g` of `G(Y)` have a product `f ⊗ g` in `d(X ⊗ Y)`. A morphism of
linear presheaves out of `d` is determined by its values on these products, and every bilinear
family of maps `F(X) × G(Y) → P(X ⊗ Y)` that respects restrictions comes from one. The same holds
for convolutions of three presheaves, in both bracketings, and the values on the products determine
a morphism out of a convolution of four presheaves.

## Main definitions

* `Published2.DayConvolution.res F x`: the restriction of elements of `F` along a morphism `x`.
* `Published2.DayConvolution.ap a`: the action of a morphism of presheaves on elements.
* `Published2.DayConvolution.tmul d f g`: the product of two elements.
* `Published2.DayConvolution.lift`, `Published2.DayConvolution.liftLeft`,
  `Published2.DayConvolution.liftRight`: the morphisms given by a family of maps of two or three
  variables.
* `Published2.DayConvolution.map`: the morphism of Day convolutions induced by two morphisms of
  presheaves.
-/

universe v u

namespace Published2.DayConvolution

open CategoryTheory MonoidalCategory Opposite TensorProduct
open CategoryTheory.Linear (LeftModule DayConvolution)

section Restriction

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The restriction of the elements of a linear presheaf along a morphism. -/
def res (F : LeftModule k C) {X Y : C} (x : X ⟶ Y) : F.obj.obj (op Y) →ₗ[k] F.obj.obj (op X) :=
  (F.obj.map x.op).hom

/-- Restriction along an identity changes nothing. -/
theorem res_id (F : LeftModule k C) {X : C} (f : F.obj.obj (op X)) : res F (𝟙 X) f = f := by
  rw [res, op_id, F.obj.map_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- Restriction along a composite is done in two steps. -/
theorem res_comp (F : LeftModule k C) {X Y Z : C} (x : X ⟶ Y) (y : Y ⟶ Z) (f : F.obj.obj (op Z)) :
    res F (x ≫ y) f = res F x (res F y f) := by
  rw [res, op_comp, F.obj.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

/-- The action of a morphism of linear presheaves on elements. -/
def ap {F G : LeftModule k C} (a : F ⟶ G) {X : C} : F.obj.obj (op X) →ₗ[k] G.obj.obj (op X) :=
  (a.hom.app (op X)).hom

/-- The identity acts as the identity on elements. -/
theorem ap_id (F : LeftModule k C) {X : C} (f : F.obj.obj (op X)) : ap (𝟙 F) f = f :=
  rfl

/-- A composite acts on elements in two steps. -/
theorem ap_comp {F G H : LeftModule k C} (a : F ⟶ G) (b : G ⟶ H) {X : C} (f : F.obj.obj (op X)) :
    ap (a ≫ b) f = ap b (ap a f) :=
  rfl

/-- Morphisms of presheaves respect restrictions. -/
theorem ap_res {F G : LeftModule k C} (a : F ⟶ G) {X Y : C} (x : X ⟶ Y) (f : F.obj.obj (op Y)) :
    ap a (res F x f) = res G x (ap a f) :=
  LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (a.hom.naturality x.op)) f

/-- A morphism of presheaves is determined by its action on elements. -/
theorem ap_ext {F G : LeftModule k C} {a b : F ⟶ G}
    (h : ∀ (X : C) (f : F.obj.obj (op X)), ap a f = ap b f) : a = b := by
  refine ObjectProperty.hom_ext _ ?_
  ext ⟨X⟩ : 2
  exact ModuleCat.hom_ext (LinearMap.ext fun f => h X f)

/-- The morphism of linear presheaves given by additive and homogeneous maps of the elements that
respect restrictions. -/
def homOf {F G : LeftModule k C} (φ : ∀ ⦃X : C⦄, F.obj.obj (op X) → G.obj.obj (op X))
    (add : ∀ {X : C} (f f' : F.obj.obj (op X)), φ (f + f') = φ f + φ f')
    (smul : ∀ {X : C} (r : k) (f : F.obj.obj (op X)), φ (r • f) = r • φ f)
    (map_res : ∀ {X Y : C} (x : X ⟶ Y) (f : F.obj.obj (op Y)), φ (res F x f) = res G x (φ f)) :
    F ⟶ G :=
  ObjectProperty.homMk
    { app := fun X => ModuleCat.ofHom
        { toFun := fun f : F.obj.obj (op X.unop) => φ f
          map_add' := add
          map_smul' := smul }
      naturality := fun _ _ x => ModuleCat.hom_ext (LinearMap.ext fun f => map_res x.unop f) }

/-- The action on elements of the morphism given by a family of maps. -/
theorem ap_homOf {F G : LeftModule k C} {φ : ∀ ⦃X : C⦄, F.obj.obj (op X) → G.obj.obj (op X)}
    (add : ∀ {X : C} (f f' : F.obj.obj (op X)), φ (f + f') = φ f + φ f')
    (smul : ∀ {X : C} (r : k) (f : F.obj.obj (op X)), φ (r • f) = r • φ f)
    (map_res : ∀ {X Y : C} (x : X ⟶ Y) (f : F.obj.obj (op Y)), φ (res F x f) = res G x (φ f))
    {X : C} (f : F.obj.obj (op X)) : ap (homOf φ add smul map_res) f = φ f :=
  rfl

/-- Restriction is additive in the morphism. -/
theorem res_add (F : LeftModule k C) {X Y : C} (x y : X ⟶ Y) (f : F.obj.obj (op Y)) :
    res F (x + y) f = res F x f + res F y f := by
  have h := F.property 1 x y
  rw [one_smul, one_smul] at h
  rw [res, h]
  rfl

/-- Restriction is homogeneous in the morphism. -/
theorem res_smul (F : LeftModule k C) {X Y : C} (r : k) (x : X ⟶ Y) (f : F.obj.obj (op Y)) :
    res F (r • x) f = r • res F x f := by
  have h0 : F.obj.map (0 : X ⟶ Y).op = 0 := by
    have h := F.property 1 (0 : X ⟶ Y) 0
    rw [one_smul, one_smul, add_zero] at h
    exact left_eq_add.1 h
  have h := F.property r x 0
  rw [add_zero, h0, add_zero] at h
  rw [res, h]
  rfl

/-- An element of the presheaf represented by `A`, as a morphism to `A`. -/
def toHom {A X : C} (u : ((CategoryTheory.Linear.yonedaModule k C).obj A).obj.obj (op X)) :
    X ⟶ A :=
  u

/-- A morphism to `A`, as an element of the presheaf represented by `A`. -/
def ofHom {A X : C} (x : X ⟶ A) :
    ((CategoryTheory.Linear.yonedaModule k C).obj A).obj.obj (op X) :=
  x

/-- The morphism of the element of a morphism. -/
theorem toHom_ofHom {A X : C} (x : X ⟶ A) : toHom (ofHom (k := k) x) = x :=
  rfl

/-- The morphism of a sum of elements. -/
theorem toHom_add {A X : C}
    (u u' : ((CategoryTheory.Linear.yonedaModule k C).obj A).obj.obj (op X)) :
    toHom (u + u') = toHom u + toHom u' :=
  rfl

/-- The morphism of a multiple of an element. -/
theorem toHom_smul {A X : C} (r : k)
    (u : ((CategoryTheory.Linear.yonedaModule k C).obj A).obj.obj (op X)) :
    toHom (r • u) = r • toHom u :=
  rfl

/-- Restriction of the elements of a representable presheaf is composition. -/
theorem toHom_res {A X Y : C} (x : X ⟶ Y)
    (u : ((CategoryTheory.Linear.yonedaModule k C).obj A).obj.obj (op Y)) :
    toHom (res _ x u) = x ≫ toHom u :=
  rfl

/-- Every element of a representable presheaf is a restriction of the identity. -/
theorem res_ofHom_id {A X : C}
    (u : ((CategoryTheory.Linear.yonedaModule k C).obj A).obj.obj (op X)) :
    res _ (toHom u) (ofHom (𝟙 A)) = u :=
  Category.comp_id (toHom u)

/-- The morphism of representable presheaves given by a morphism is composition with it. -/
theorem toHom_ap_map {A B X : C} (a : A ⟶ B)
    (u : ((CategoryTheory.Linear.yonedaModule k C).obj A).obj.obj (op X)) :
    toHom (ap ((CategoryTheory.Linear.yonedaModule k C).map a) u) = toHom u ≫ a :=
  rfl

end Restriction

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {F G H K P : LeftModule k C}

/-- The product `f ⊗ g` of two elements, an element of the Day convolution. -/
def tmul (d : DayConvolution k F G) {X Y : C} (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) :
    d.obj.obj.obj (op (X ⊗ Y)) :=
  (d.unit.app (op X, op Y)).hom (f ⊗ₜ[k] g)

/-- The product is additive in the first factor. -/
theorem add_tmul (d : DayConvolution k F G) {X Y : C} (f f' : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) : tmul d (f + f') g = tmul d f g + tmul d f' g := by
  rw [tmul, TensorProduct.add_tmul, map_add]
  rfl

/-- The product is additive in the second factor. -/
theorem tmul_add (d : DayConvolution k F G) {X Y : C} (f : F.obj.obj (op X))
    (g g' : G.obj.obj (op Y)) : tmul d f (g + g') = tmul d f g + tmul d f g' := by
  rw [tmul, TensorProduct.tmul_add, map_add]
  rfl

/-- The product is homogeneous in the first factor. -/
theorem smul_tmul (d : DayConvolution k F G) {X Y : C} (r : k) (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) : tmul d (r • f) g = r • tmul d f g := by
  rw [tmul, ← TensorProduct.smul_tmul', map_smul]
  rfl

/-- The product is homogeneous in the second factor. -/
theorem tmul_smul (d : DayConvolution k F G) {X Y : C} (r : k) (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) : tmul d f (r • g) = r • tmul d f g := by
  rw [tmul, TensorProduct.tmul_smul, map_smul]
  rfl

/-- The restriction of a product along a tensor product of morphisms. -/
theorem res_tmul (d : DayConvolution k F G) {X X' Y Y' : C} (x : X' ⟶ X) (y : Y' ⟶ Y)
    (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) :
    res d.obj (x ⊗ₘ y) (tmul d f g) = tmul d (res F x f) (res G y g) := by
  have h := d.unit.naturality (X := (op X, op Y)) (Y := (op X', op Y')) (x.op, y.op)
  exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h) (f ⊗ₜ[k] g)).symm

/-- The product with a restricted first factor. -/
theorem tmul_res_left (d : DayConvolution k F G) {X X' Y : C} (x : X' ⟶ X) (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) : tmul d (res F x f) g = res d.obj (x ▷ Y) (tmul d f g) := by
  rw [← tensorHom_id, res_tmul, res_id]

/-- The product with a restricted second factor. -/
theorem tmul_res_right (d : DayConvolution k F G) {X Y Y' : C} (y : Y' ⟶ Y) (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) : tmul d f (res G y g) = res d.obj (X ◁ y) (tmul d f g) := by
  rw [← id_tensorHom, res_tmul, res_id]

/-- A morphism out of a Day convolution is determined by its values on the products. -/
theorem hom_ext (d : DayConvolution k F G) {a b : d.obj ⟶ P}
    (h : ∀ (X Y : C) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)),
      ap a (tmul d f g) = ap b (tmul d f g)) : a = b := by
  refine (d.existsUnique_desc P (d.unit ≫ Functor.whiskerLeft (tensor Cᵒᵖ) b.hom)).unique ?_ rfl
  ext ⟨⟨X⟩, ⟨Y⟩⟩ : 2
  exact ModuleCat.hom_ext (TensorProduct.ext' fun f g => h X Y f g)

/-- The family of maps `F(X) × G(Y) → P(X ⊗ Y)` is linear in each variable and respects
restrictions. -/
def IsBilinear (φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
    P.obj.obj (op (X ⊗ Y))) : Prop :=
  (∀ {X Y : C} (g : G.obj.obj (op Y)), IsLinearMap k fun f : F.obj.obj (op X) => φ f g) ∧
  (∀ {X Y : C} (f : F.obj.obj (op X)), IsLinearMap k fun g : G.obj.obj (op Y) => φ f g) ∧
  ∀ {X X' Y Y' : C} (x : X' ⟶ X) (y : Y' ⟶ Y) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)),
    φ (res F x f) (res G y g) = res P (x ⊗ₘ y) (φ f g)

/-- A family of maps is bilinear if it is additive and homogeneous in both variables and respects
restrictions. -/
theorem IsBilinear.of {φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → P.obj.obj (op (X ⊗ Y))}
    (add_left : ∀ {X Y : C} (f f' : F.obj.obj (op X)) (g : G.obj.obj (op Y)),
      φ (f + f') g = φ f g + φ f' g)
    (smul_left : ∀ {X Y : C} (r : k) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)),
      φ (r • f) g = r • φ f g)
    (add_right : ∀ {X Y : C} (f : F.obj.obj (op X)) (g g' : G.obj.obj (op Y)),
      φ f (g + g') = φ f g + φ f g')
    (smul_right : ∀ {X Y : C} (r : k) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)),
      φ f (r • g) = r • φ f g)
    (res_res : ∀ {X X' Y Y' : C} (x : X' ⟶ X) (y : Y' ⟶ Y) (f : F.obj.obj (op X))
      (g : G.obj.obj (op Y)), φ (res F x f) (res G y g) = res P (x ⊗ₘ y) (φ f g)) : IsBilinear φ :=
  ⟨fun g => ⟨fun f f' => add_left f f' g, fun r f => smul_left r f g⟩,
    fun f => ⟨add_right f, fun r g => smul_right r f g⟩, res_res⟩

/-- A bilinear family as a natural transformation out of the external tensor product. -/
def IsBilinear.natTrans {φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
    P.obj.obj (op (X ⊗ Y))} (hφ : IsBilinear φ) :
    externalProduct F.obj G.obj ⟶ tensor Cᵒᵖ ⋙ P.obj where
  app p := ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
    (fun (f : F.obj.obj (op p.1.unop)) (g : G.obj.obj (op p.2.unop)) => φ f g)
    (fun f f' g => (hφ.1 g).map_add f f') (fun r f g => (hφ.1 g).map_smul r f)
    (fun f => (hφ.2.1 f).map_add) fun r f => (hφ.2.1 f).map_smul r))
  naturality := by
    rintro ⟨⟨X⟩, ⟨Y⟩⟩ ⟨⟨X'⟩, ⟨Y'⟩⟩ ⟨x, y⟩
    exact ModuleCat.hom_ext (TensorProduct.ext' fun f g => hφ.2.2 x.unop y.unop f g)

/-- The value on pairs of elements of the natural transformation given by a bilinear family. -/
theorem IsBilinear.natTrans_tmul {φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
    P.obj.obj (op (X ⊗ Y))} (hφ : IsBilinear φ) {X Y : C} (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) : (hφ.natTrans.app (op X, op Y)).hom (f ⊗ₜ[k] g) = φ f g :=
  TensorProduct.lift.tmul f g

/-- The values on pairs of elements of a natural transformation out of the external tensor product
form a bilinear family. -/
theorem isBilinear_app (α : externalProduct F.obj G.obj ⟶ tensor Cᵒᵖ ⋙ P.obj) :
    IsBilinear (F := F) (G := G) (P := P) fun X Y f g =>
      (α.app (op X, op Y)).hom (f ⊗ₜ[k] g) :=
  .of (fun _ _ _ => by rw [TensorProduct.add_tmul, map_add])
    (fun _ _ _ => by rw [← TensorProduct.smul_tmul', map_smul])
    (fun _ _ _ => by rw [TensorProduct.tmul_add, map_add])
    (fun _ _ _ => by rw [TensorProduct.tmul_smul, map_smul])
    fun {X X' Y Y'} x y f g => LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
      (α.naturality (X := (op X, op Y)) (Y := (op X', op Y')) (x.op, y.op))) (f ⊗ₜ[k] g)

/-- If every bilinear family comes from the bilinear family `φ` by exactly one morphism of
presheaves, then `φ` is the universal map of a Day convolution. -/
theorem IsBilinear.existsUnique_desc {φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
    P.obj.obj (op (X ⊗ Y))} (hφ : IsBilinear φ)
    (h : ∀ (Q : LeftModule k C) (ψ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
      Q.obj.obj (op (X ⊗ Y))), IsBilinear ψ →
      ∃! a : P ⟶ Q, ∀ (X Y : C) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)),
        ap a (φ f g) = ψ f g)
    (Q : LeftModule k C) (α : externalProduct F.obj G.obj ⟶ tensor Cᵒᵖ ⋙ Q.obj) :
    ∃! a : P ⟶ Q, hφ.natTrans ≫ Functor.whiskerLeft (tensor Cᵒᵖ) a.hom = α := by
  refine (existsUnique_congr fun a => ?_).1 (h Q _ (isBilinear_app α))
  refine ⟨fun ha => ?_, fun ha X Y f g => ?_⟩
  · ext ⟨⟨X⟩, ⟨Y⟩⟩ : 2
    exact ModuleCat.hom_ext (TensorProduct.ext' fun f g =>
      (congrArg (ap a) (hφ.natTrans_tmul f g)).trans (ha X Y f g))
  · rw [← ha]
    exact congrArg (ap a) (hφ.natTrans_tmul f g).symm

/-- The morphism out of a Day convolution that a bilinear family gives: it sends the product of
`f` and `g` to `φ f g`. -/
noncomputable def lift (d : DayConvolution k F G)
    (φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → P.obj.obj (op (X ⊗ Y)))
    (hφ : IsBilinear φ) : d.obj ⟶ P :=
  (d.existsUnique_desc P hφ.natTrans).choose

/-- The value of the morphism given by a bilinear family on a product. -/
theorem lift_tmul (d : DayConvolution k F G)
    {φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → P.obj.obj (op (X ⊗ Y))}
    (hφ : IsBilinear φ) {X Y : C} (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) :
    ap (lift d φ hφ) (tmul d f g) = φ f g :=
  (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (NatTrans.congr_app
    (d.existsUnique_desc P hφ.natTrans).choose_spec.1 (op X, op Y))) (f ⊗ₜ[k] g)).trans
    (hφ.natTrans_tmul f g)

/-- The morphism of Day convolutions induced by two morphisms of presheaves: it sends the product of
`f` and `g` to the product of their images. -/
noncomputable def map {F' G' : LeftModule k C} (d : DayConvolution k F G)
    (d' : DayConvolution k F' G') (a : F ⟶ F') (b : G ⟶ G') : d.obj ⟶ d'.obj :=
  lift d (fun _ _ f g => tmul d' (ap a f) (ap b g))
    (.of (fun _ _ _ => by rw [map_add, add_tmul]) (fun _ _ _ => by rw [map_smul, smul_tmul])
      (fun _ _ _ => by rw [map_add, tmul_add]) (fun _ _ _ => by rw [map_smul, tmul_smul])
      fun _ _ _ _ => by rw [ap_res, ap_res, res_tmul])

/-- The induced morphism of Day convolutions on a product. -/
theorem ap_map {F' G' : LeftModule k C} (d : DayConvolution k F G) (d' : DayConvolution k F' G')
    (a : F ⟶ F') (b : G ⟶ G') {X Y : C} (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) :
    ap (map d d' a b) (tmul d f g) = tmul d' (ap a f) (ap b g) :=
  lift_tmul _ _ _ _

/-- Two identities induce the identity. -/
theorem map_id (d : DayConvolution k F G) : map d d (𝟙 F) (𝟙 G) = 𝟙 d.obj :=
  hom_ext d fun _ _ _ _ => ap_map _ _ _ _ _ _

/-- The induced morphisms are compatible with composition. -/
theorem map_comp {F' F'' G' G'' : LeftModule k C} (d : DayConvolution k F G)
    (d' : DayConvolution k F' G') (d'' : DayConvolution k F'' G'') (a : F ⟶ F') (b : G ⟶ G')
    (a' : F' ⟶ F'') (b' : G' ⟶ G'') :
    map d d' a b ≫ map d' d'' a' b' = map d d'' (a ≫ a') (b ≫ b') :=
  hom_ext d fun _ _ _ _ => by rw [ap_comp, ap_map, ap_map, ap_map, ap_comp, ap_comp]

/-- The family of maps `F(X) × G(Y) × H(Z) → P((X ⊗ Y) ⊗ Z)` is linear in each variable and
respects restrictions. -/
def IsTrilinearLeft (φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
    H.obj.obj (op Z) → P.obj.obj (op ((X ⊗ Y) ⊗ Z))) : Prop :=
  (∀ {X Y Z : C} (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
    IsLinearMap k fun f : F.obj.obj (op X) => φ f g h) ∧
  (∀ {X Y Z : C} (f : F.obj.obj (op X)) (h : H.obj.obj (op Z)),
    IsLinearMap k fun g : G.obj.obj (op Y) => φ f g h) ∧
  (∀ {X Y Z : C} (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)),
    IsLinearMap k fun h : H.obj.obj (op Z) => φ f g h) ∧
  ∀ {X X' Y Y' Z Z' : C} (x : X' ⟶ X) (y : Y' ⟶ Y) (z : Z' ⟶ Z) (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
    φ (res F x f) (res G y g) (res H z h) = res P ((x ⊗ₘ y) ⊗ₘ z) (φ f g h)

/-- A family of maps is trilinear if it is additive and homogeneous in all variables and respects
restrictions. -/
theorem IsTrilinearLeft.of {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
      H.obj.obj (op Z) → P.obj.obj (op ((X ⊗ Y) ⊗ Z))}
    (add_fst : ∀ {X Y Z : C} (f f' : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
      φ (f + f') g h = φ f g h + φ f' g h)
    (smul_fst : ∀ {X Y Z : C} (r : k) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y))
      (h : H.obj.obj (op Z)), φ (r • f) g h = r • φ f g h)
    (add_snd : ∀ {X Y Z : C} (f : F.obj.obj (op X)) (g g' : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
      φ f (g + g') h = φ f g h + φ f g' h)
    (smul_snd : ∀ {X Y Z : C} (r : k) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y))
      (h : H.obj.obj (op Z)), φ f (r • g) h = r • φ f g h)
    (add_trd : ∀ {X Y Z : C} (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h h' : H.obj.obj (op Z)),
      φ f g (h + h') = φ f g h + φ f g h')
    (smul_trd : ∀ {X Y Z : C} (r : k) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y))
      (h : H.obj.obj (op Z)), φ f g (r • h) = r • φ f g h)
    (res_res : ∀ {X X' Y Y' Z Z' : C} (x : X' ⟶ X) (y : Y' ⟶ Y) (z : Z' ⟶ Z) (f : F.obj.obj (op X))
      (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
      φ (res F x f) (res G y g) (res H z h) = res P ((x ⊗ₘ y) ⊗ₘ z) (φ f g h)) :
    IsTrilinearLeft φ :=
  ⟨fun g h => ⟨fun f f' => add_fst f f' g h, fun r f => smul_fst r f g h⟩,
    fun f h => ⟨fun g g' => add_snd f g g' h, fun r g => smul_snd r f g h⟩,
    fun f g => ⟨add_trd f g, fun r h => smul_trd r f g h⟩, res_res⟩

/-- The family of maps `F(X) × G(Y) × H(Z) → P(X ⊗ (Y ⊗ Z))` is linear in each variable and
respects restrictions. -/
def IsTrilinearRight (φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
    H.obj.obj (op Z) → P.obj.obj (op (X ⊗ Y ⊗ Z))) : Prop :=
  (∀ {X Y Z : C} (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
    IsLinearMap k fun f : F.obj.obj (op X) => φ f g h) ∧
  (∀ {X Y Z : C} (f : F.obj.obj (op X)) (h : H.obj.obj (op Z)),
    IsLinearMap k fun g : G.obj.obj (op Y) => φ f g h) ∧
  (∀ {X Y Z : C} (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)),
    IsLinearMap k fun h : H.obj.obj (op Z) => φ f g h) ∧
  ∀ {X X' Y Y' Z Z' : C} (x : X' ⟶ X) (y : Y' ⟶ Y) (z : Z' ⟶ Z) (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
    φ (res F x f) (res G y g) (res H z h) = res P (x ⊗ₘ y ⊗ₘ z) (φ f g h)

/-- A family of maps is trilinear if it is additive and homogeneous in all variables and respects
restrictions. -/
theorem IsTrilinearRight.of {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
      H.obj.obj (op Z) → P.obj.obj (op (X ⊗ Y ⊗ Z))}
    (add_fst : ∀ {X Y Z : C} (f f' : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
      φ (f + f') g h = φ f g h + φ f' g h)
    (smul_fst : ∀ {X Y Z : C} (r : k) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y))
      (h : H.obj.obj (op Z)), φ (r • f) g h = r • φ f g h)
    (add_snd : ∀ {X Y Z : C} (f : F.obj.obj (op X)) (g g' : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
      φ f (g + g') h = φ f g h + φ f g' h)
    (smul_snd : ∀ {X Y Z : C} (r : k) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y))
      (h : H.obj.obj (op Z)), φ f (r • g) h = r • φ f g h)
    (add_trd : ∀ {X Y Z : C} (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h h' : H.obj.obj (op Z)),
      φ f g (h + h') = φ f g h + φ f g h')
    (smul_trd : ∀ {X Y Z : C} (r : k) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y))
      (h : H.obj.obj (op Z)), φ f g (r • h) = r • φ f g h)
    (res_res : ∀ {X X' Y Y' Z Z' : C} (x : X' ⟶ X) (y : Y' ⟶ Y) (z : Z' ⟶ Z) (f : F.obj.obj (op X))
      (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
      φ (res F x f) (res G y g) (res H z h) = res P (x ⊗ₘ y ⊗ₘ z) (φ f g h)) :
    IsTrilinearRight φ :=
  ⟨fun g h => ⟨fun f f' => add_fst f f' g h, fun r f => smul_fst r f g h⟩,
    fun f h => ⟨fun g g' => add_snd f g g' h, fun r g => smul_snd r f g h⟩,
    fun f g => ⟨add_trd f g, fun r h => smul_trd r f g h⟩, res_res⟩

section Shift

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The linear presheaf `X ↦ P(X ⊗ Z)`. -/
def shiftRight (P : LeftModule k C) (Z : C) : LeftModule k C :=
  ⟨(tensorRight Z).op ⋙ P.obj, fun X Y r f g => by
    change P.obj.map ((r • f + g) ▷ Z).op = r • P.obj.map (f ▷ Z).op + P.obj.map (g ▷ Z).op
    rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight]
    exact P.property r _ _⟩

/-- The linear presheaf `X ↦ P(Z ⊗ X)`. -/
def shiftLeft (P : LeftModule k C) (Z : C) : LeftModule k C :=
  ⟨(tensorLeft Z).op ⋙ P.obj, fun X Y r f g => by
    change P.obj.map (Z ◁ (r • f + g)).op = r • P.obj.map (Z ◁ f).op + P.obj.map (Z ◁ g).op
    rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]
    exact P.property r _ _⟩

/-- Multiplication by a fixed second factor. -/
noncomputable def mulRight (d : DayConvolution k F G) {Z : C} (g : G.obj.obj (op Z)) :
    F ⟶ shiftRight d.obj Z :=
  ObjectProperty.homMk
    { app := fun X => ModuleCat.ofHom ((d.unit.app (X, op Z)).hom ∘ₗ (TensorProduct.mk k _ _).flip g)
      naturality := fun _ _ x =>
        ModuleCat.hom_ext (LinearMap.ext fun f => tmul_res_left d x.unop f g) }

/-- Multiplication by a fixed first factor. -/
noncomputable def mulLeft (d : DayConvolution k F G) {Z : C} (f : F.obj.obj (op Z)) :
    G ⟶ shiftLeft d.obj Z :=
  ObjectProperty.homMk
    { app := fun X => ModuleCat.ofHom ((d.unit.app (op Z, X)).hom ∘ₗ TensorProduct.mk k _ _ f)
      naturality := fun _ _ x =>
        ModuleCat.hom_ext (LinearMap.ext fun g => tmul_res_right d x.unop f g) }

/-- The morphism between shifted presheaves given by a morphism of presheaves. -/
def shiftRightMap {P Q : LeftModule k C} (a : P ⟶ Q) (Z : C) : shiftRight P Z ⟶ shiftRight Q Z :=
  ObjectProperty.homMk (Functor.whiskerLeft (tensorRight Z).op a.hom)

/-- The morphism between shifted presheaves given by a morphism of presheaves. -/
def shiftLeftMap {P Q : LeftModule k C} (a : P ⟶ Q) (Z : C) : shiftLeft P Z ⟶ shiftLeft Q Z :=
  ObjectProperty.homMk (Functor.whiskerLeft (tensorLeft Z).op a.hom)

/-- The restriction of the shifted presheaves along a morphism of the shifting objects. -/
def shiftRightRes (P : LeftModule k C) {Z Z' : C} (z : Z' ⟶ Z) :
    shiftRight P Z ⟶ shiftRight P Z' :=
  ObjectProperty.homMk
    { app := fun X => P.obj.map (X.unop ◁ z).op
      naturality := fun X X' x => by
        change P.obj.map (x.unop ▷ Z).op ≫ P.obj.map (X'.unop ◁ z).op =
          P.obj.map (X.unop ◁ z).op ≫ P.obj.map (x.unop ▷ Z').op
        rw [← P.obj.map_comp, ← P.obj.map_comp, ← op_comp, ← op_comp, whisker_exchange] }

/-- The restriction of the shifted presheaves along a morphism of the shifting objects. -/
def shiftLeftRes (P : LeftModule k C) {Z Z' : C} (z : Z' ⟶ Z) :
    shiftLeft P Z ⟶ shiftLeft P Z' :=
  ObjectProperty.homMk
    { app := fun X => P.obj.map (z ▷ X.unop).op
      naturality := fun X X' x => by
        change P.obj.map (Z ◁ x.unop).op ≫ P.obj.map (z ▷ X'.unop).op =
          P.obj.map (z ▷ X.unop).op ≫ P.obj.map (Z' ◁ x.unop).op
        rw [← P.obj.map_comp, ← P.obj.map_comp, ← op_comp, ← op_comp, whisker_exchange] }

/-- A morphism out of a convolution is determined by its composites with the multiplications by
the elements of the second factor. -/
theorem hom_ext_mulRight (d : DayConvolution k F G) {a b : d.obj ⟶ P}
    (h : ∀ (Z : C) (g : G.obj.obj (op Z)),
      mulRight d g ≫ shiftRightMap a Z = mulRight d g ≫ shiftRightMap b Z) : a = b :=
  hom_ext d fun X Y f g => congrArg (fun c => (c.hom.app (op X)).hom f) (h Y g)

/-- A morphism out of a convolution is determined by its composites with the multiplications by
the elements of the first factor. -/
theorem hom_ext_mulLeft (d : DayConvolution k F G) {a b : d.obj ⟶ P}
    (h : ∀ (Z : C) (f : F.obj.obj (op Z)),
      mulLeft d f ≫ shiftLeftMap a Z = mulLeft d f ≫ shiftLeftMap b Z) : a = b :=
  hom_ext d fun X Y f g => congrArg (fun c => (c.hom.app (op Y)).hom g) (h X f)

/-- A morphism out of a convolution `(F ⊗ G) ⊗ H` is determined by its values on the products
`(f ⊗ g) ⊗ h`. -/
theorem hom_ext_left (d : DayConvolution k F G) (e : DayConvolution k d.obj H) {a b : e.obj ⟶ P}
    (h : ∀ (X Y Z : C) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
      ap a (tmul e (tmul d f g) h) = ap b (tmul e (tmul d f g) h)) : a = b :=
  hom_ext_mulRight e fun Z l => hom_ext d fun X Y f g => h X Y Z f g l

/-- A morphism out of a convolution `F ⊗ (G ⊗ H)` is determined by its values on the products
`f ⊗ (g ⊗ h)`. -/
theorem hom_ext_right (d : DayConvolution k G H) (e : DayConvolution k F d.obj) {a b : e.obj ⟶ P}
    (h : ∀ (X Y Z : C) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)),
      ap a (tmul e f (tmul d g h)) = ap b (tmul e f (tmul d g h))) : a = b :=
  hom_ext_mulLeft e fun X f => hom_ext d fun Y Z g l => h X Y Z f g l

/-- A morphism out of a convolution `((F ⊗ G) ⊗ H) ⊗ K` is determined by its values on the products
`((f ⊗ g) ⊗ h) ⊗ l`. -/
theorem hom_ext_four (d : DayConvolution k F G) (e : DayConvolution k d.obj H)
    (e' : DayConvolution k e.obj K) {a b : e'.obj ⟶ P}
    (h : ∀ (X Y Z W : C) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z))
      (l : K.obj.obj (op W)),
      ap a (tmul e' (tmul e (tmul d f g) h) l) = ap b (tmul e' (tmul e (tmul d f g) h) l)) :
    a = b :=
  hom_ext_mulRight e' fun W l => hom_ext_left d e fun X Y Z f g h' => h X Y Z W f g h' l

/-- For a fixed third variable a trilinear family is bilinear. -/
theorem IsTrilinearLeft.isBilinear {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
    H.obj.obj (op Z) → P.obj.obj (op ((X ⊗ Y) ⊗ Z))} (hφ : IsTrilinearLeft φ) {Z : C}
    (h : H.obj.obj (op Z)) : IsBilinear (P := shiftRight P Z)
      fun X Y (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) => φ f g h :=
  ⟨fun g => hφ.1 g h, fun f => hφ.2.1 f h, fun x y f g => by
    have := hφ.2.2.2 x y (𝟙 Z) f g h
    rw [res_id, tensorHom_id] at this
    exact this⟩

/-- For a fixed first variable a trilinear family is bilinear. -/
theorem IsTrilinearRight.isBilinear {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) →
    H.obj.obj (op Z) → P.obj.obj (op (X ⊗ Y ⊗ Z))} (hφ : IsTrilinearRight φ) {X : C}
    (f : F.obj.obj (op X)) : IsBilinear (P := shiftLeft P X)
      fun Y Z (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)) => φ f g h :=
  ⟨fun h => hφ.2.1 f h, fun g => hφ.2.2.1 f g, fun y z g h => by
    have := hφ.2.2.2 (𝟙 X) y z f g h
    rw [res_id, id_tensorHom] at this
    exact this⟩

/-- For a trilinear family `φ` and an element `h`, the morphism out of the convolution of the first
two presheaves that sends `f ⊗ g` to `φ f g h`. -/
noncomputable def IsTrilinearLeft.partialLift (d : DayConvolution k F G)
    {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → H.obj.obj (op Z) →
      P.obj.obj (op ((X ⊗ Y) ⊗ Z))} (hφ : IsTrilinearLeft φ) {Z : C} (h : H.obj.obj (op Z)) :
    d.obj ⟶ shiftRight P Z :=
  lift d (P := shiftRight P Z)
    (fun X Y (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) => φ f g h) (hφ.isBilinear h)

/-- For a trilinear family `φ` and an element `f`, the morphism out of the convolution of the last
two presheaves that sends `g ⊗ h` to `φ f g h`. -/
noncomputable def IsTrilinearRight.partialLift (d : DayConvolution k G H)
    {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → H.obj.obj (op Z) →
      P.obj.obj (op (X ⊗ Y ⊗ Z))} (hφ : IsTrilinearRight φ) {X : C} (f : F.obj.obj (op X)) :
    d.obj ⟶ shiftLeft P X :=
  lift d (P := shiftLeft P X)
    (fun Y Z (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)) => φ f g h) (hφ.isBilinear f)

/-- The values of the partial morphisms of a trilinear family form a bilinear family. -/
theorem IsTrilinearLeft.isBilinear_partialLift (d : DayConvolution k F G)
    {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → H.obj.obj (op Z) →
      P.obj.obj (op ((X ⊗ Y) ⊗ Z))} (hφ : IsTrilinearLeft φ) :
    IsBilinear (F := d.obj) (G := H) (P := P) fun W _ t h =>
      (ap (hφ.partialLift d h) t : (shiftRight P _).obj.obj (op W)) := by
  refine .of (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _) (fun {W Z} t h h' => ?_) (fun {W Z} r t h => ?_) (fun {W W' Z Z'} w z t h => ?_)
  · have : hφ.partialLift d (h + h') = ObjectProperty.homMk
        ((hφ.partialLift d h).hom + (hφ.partialLift d h').hom) :=
      hom_ext d fun X Y f g => by
        refine (lift_tmul d _ f g).trans (((hφ.2.2.1 f g).map_add h h').trans ?_)
        exact congrArg₂ (· + ·) (lift_tmul d (hφ.isBilinear h) f g).symm
          (lift_tmul d (hφ.isBilinear h') f g).symm
    rw [this]
    rfl
  · have : hφ.partialLift d (r • h) = ObjectProperty.homMk (r • (hφ.partialLift d h).hom) :=
      hom_ext d fun X Y f g => by
        refine (lift_tmul d _ f g).trans (((hφ.2.2.1 f g).map_smul r h).trans ?_)
        exact congrArg (r • ·) (lift_tmul d (hφ.isBilinear h) f g).symm
    rw [this]
    rfl
  · have : hφ.partialLift d (res H z h) = hφ.partialLift d h ≫ shiftRightRes P z :=
      hom_ext d fun X Y f g => by
        have hz := hφ.2.2.2 (𝟙 X) (𝟙 Y) z f g h
        rw [res_id, res_id, id_tensorHom_id, id_tensorHom] at hz
        refine (lift_tmul d _ f g).trans (hz.trans ?_)
        exact congrArg (res P ((X ⊗ Y) ◁ z)) (lift_tmul d (hφ.isBilinear h) f g).symm
    rw [this, tensorHom_def']
    exact (congrArg (res P (W' ◁ z)) (ap_res (hφ.partialLift d h) w t)).trans
      (res_comp P (W' ◁ z) (w ▷ Z) _).symm

/-- The values of the partial morphisms of a trilinear family form a bilinear family. -/
theorem IsTrilinearRight.isBilinear_partialLift (d : DayConvolution k G H)
    {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → H.obj.obj (op Z) →
      P.obj.obj (op (X ⊗ Y ⊗ Z))} (hφ : IsTrilinearRight φ) :
    IsBilinear (F := F) (G := d.obj) (P := P) fun _ W f t =>
      (ap (hφ.partialLift d f) t : (shiftLeft P _).obj.obj (op W)) := by
  refine .of (fun {X W} f f' t => ?_) (fun {X W} r f t => ?_) (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _) (fun {X X' W W'} x w f t => ?_)
  · have : hφ.partialLift d (f + f') = ObjectProperty.homMk
        ((hφ.partialLift d f).hom + (hφ.partialLift d f').hom) :=
      hom_ext d fun Y Z g h => by
        refine (lift_tmul d _ g h).trans (((hφ.1 g h).map_add f f').trans ?_)
        exact congrArg₂ (· + ·) (lift_tmul d (hφ.isBilinear f) g h).symm
          (lift_tmul d (hφ.isBilinear f') g h).symm
    rw [this]
    rfl
  · have : hφ.partialLift d (r • f) = ObjectProperty.homMk (r • (hφ.partialLift d f).hom) :=
      hom_ext d fun Y Z g h => by
        refine (lift_tmul d _ g h).trans (((hφ.1 g h).map_smul r f).trans ?_)
        exact congrArg (r • ·) (lift_tmul d (hφ.isBilinear f) g h).symm
    rw [this]
    rfl
  · have : hφ.partialLift d (res F x f) = hφ.partialLift d f ≫ shiftLeftRes P x :=
      hom_ext d fun Y Z g h => by
        have hx := hφ.2.2.2 x (𝟙 Y) (𝟙 Z) f g h
        rw [res_id, res_id, id_tensorHom_id, tensorHom_id] at hx
        refine (lift_tmul d _ g h).trans (hx.trans ?_)
        exact congrArg (res P (x ▷ (Y ⊗ Z))) (lift_tmul d (hφ.isBilinear f) g h).symm
    rw [this, tensorHom_def]
    exact (congrArg (res P (x ▷ W')) (ap_res (hφ.partialLift d f) w t)).trans
      (res_comp P (x ▷ W') (X ◁ w) _).symm

/-- The morphism out of a convolution `(F ⊗ G) ⊗ H` that a trilinear family gives: it sends
`(f ⊗ g) ⊗ h` to `φ f g h`. -/
noncomputable def liftLeft (d : DayConvolution k F G) (e : DayConvolution k d.obj H)
    (φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → H.obj.obj (op Z) →
      P.obj.obj (op ((X ⊗ Y) ⊗ Z))) (hφ : IsTrilinearLeft φ) : e.obj ⟶ P :=
  lift e _ (hφ.isBilinear_partialLift d)

/-- The morphism out of a convolution `F ⊗ (G ⊗ H)` that a trilinear family gives: it sends
`f ⊗ (g ⊗ h)` to `φ f g h`. -/
noncomputable def liftRight (d : DayConvolution k G H) (e : DayConvolution k F d.obj)
    (φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → H.obj.obj (op Z) →
      P.obj.obj (op (X ⊗ Y ⊗ Z))) (hφ : IsTrilinearRight φ) : e.obj ⟶ P :=
  lift e _ (hφ.isBilinear_partialLift d)

/-- The value of the morphism given by a trilinear family on a product of three elements. -/
theorem liftLeft_tmul (d : DayConvolution k F G) (e : DayConvolution k d.obj H)
    {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → H.obj.obj (op Z) →
      P.obj.obj (op ((X ⊗ Y) ⊗ Z))} (hφ : IsTrilinearLeft φ) {X Y Z : C} (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)) :
    ap (liftLeft d e φ hφ) (tmul e (tmul d f g) h) = φ f g h :=
  (lift_tmul e (hφ.isBilinear_partialLift d) _ _).trans (lift_tmul d (hφ.isBilinear h) f g)

/-- The value of the morphism given by a trilinear family on a product of three elements. -/
theorem liftRight_tmul (d : DayConvolution k G H) (e : DayConvolution k F d.obj)
    {φ : ∀ ⦃X Y Z : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → H.obj.obj (op Z) →
      P.obj.obj (op (X ⊗ Y ⊗ Z))} (hφ : IsTrilinearRight φ) {X Y Z : C} (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) (h : H.obj.obj (op Z)) :
    ap (liftRight d e φ hφ) (tmul e f (tmul d g h)) = φ f g h :=
  (lift_tmul e (hφ.isBilinear_partialLift d) _ _).trans (lift_tmul d (hφ.isBilinear f) g h)

/-- The tensor product of morphisms is a bilinear family of maps of representable presheaves. -/
theorem isBilinear_tensorHom (A B : C) :
    IsBilinear (F := (CategoryTheory.Linear.yonedaModule k C).obj A)
      (G := (CategoryTheory.Linear.yonedaModule k C).obj B)
      (P := (CategoryTheory.Linear.yonedaModule k C).obj (A ⊗ B))
      fun _ _ a b => ofHom (toHom a ⊗ₘ toHom b) := by
  refine .of (fun _ _ _ => congrArg ofHom (MonoidalPreadditive.add_tensor _ _ _)) (fun _ _ _ => ?_) (fun _ _ _ => congrArg ofHom (MonoidalPreadditive.tensor_add _ _ _)) (fun _ _ _ => ?_) (fun _ _ _ _ => congrArg ofHom (tensorHom_comp_tensorHom _ _ _ _).symm)
  · rw [toHom_smul, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      ← tensorHom_def]
    rfl
  · rw [toHom_smul, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      ← tensorHom_def]
    rfl

end Shift

end Published2.DayConvolution
