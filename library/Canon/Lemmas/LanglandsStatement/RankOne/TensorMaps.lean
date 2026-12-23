import Canon.ClassicalLanglands.Picard.Maps.Tensor
import Canon.ClassicalLanglands.Picard.TensorMap
import Canon.Lemmas.ClassicalLanglands.Picard.MapValues

/-!
# Tensor product maps of the Picard stack

The tensor product of the Picard stack is a tensor product map, naturally in pairs of isomorphisms
of line bundles over maps of algebras, and every tensor product map has the tensor products as its
values.

## Main definitions

* `ClassicalLanglands.IsTensorMap m`: `m` is a tensor product map.

## Main results

* `FurtherTheory.isTensorMap_picardTensor`: the tensor product of the Picard stack is a tensor
  product map.
* `ClassicalLanglands.exists_isTensorMap`: a tensor product map exists, for every scheme.
* `ClassicalLanglands.IsTensorMap.hasTensorValues`: the value of a tensor product map at a pair of
  line bundles is their tensor product.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FurtherTheory.PairProduct

variable {k : Type u} [CommRing k] {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  (hΦ : ∀ R, IsGroupoid (Φ.obj R)) {R S : CommAlgCat.{u} k}

/-- Two points over one algebra, as a pair. -/
def ofPoints (x y : Φ.obj ⟨R⟩) : Pair hΦ where
  fst := (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ)
  snd := (⟨R, y⟩ : Pseudofunctor.Grothendieck Φ)
  iso := Iso.refl R
  isHomLift := IsHomLift.map (𝟭 _) (𝟙 R)

/-- Two morphisms over one map of algebras, as a morphism of pairs. -/
def ofPointsHom (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
    (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x') (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') :
    ofPoints hΦ x y ⟶ ofPoints hΦ x' y' where
  fst := (⟨f, u⟩ : (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨S, x'⟩)
  snd := (⟨f, v⟩ : (⟨R, y⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨S, y'⟩)
  w := (Category.comp_id f).trans (Category.id_comp f).symm

variable {t : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
    {th : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
        ((Φ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}
    (hth : ∀ {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) {x y : Φ.obj ⟨R⟩}
      {x' y' : Φ.obj ⟨S⟩} {x'' y'' : Φ.obj ⟨T⟩} (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x')
      (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') (u' : (Φ.map g.toLoc).toFunctor.obj x' ⟶ x'')
      (v' : (Φ.map g.toLoc).toFunctor.obj y' ⟶ y''),
      th (f ≫ g)
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫
            (Φ.map g.toLoc).toFunctor.map u ≫ u')
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app y ≫
            (Φ.map g.toLoc).toFunctor.map v ≫ v') =
        (Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (t x y) ≫
          (Φ.map g.toLoc).toFunctor.map (th f u v) ≫ th g u' v')

/-- The map `m` sends a pair of points over one algebra to their product, naturally in pairs of
morphisms over one map of algebras. -/
def IsNaturalProduct (Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1})
    (Z W : ClassicalPrestack k) (m : W.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (pair : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → W.obj)
    (pairHom : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
        (pair x y ⟶ pair x' y'))
    (point : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Z.obj)
    (pointHom : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
        (point x y ⟶ point x' y')) : Prop :=
  ∃ e : ∀ (R : CommAlgCat.{u} k) (x y : Φ.obj ⟨R⟩), point x y ⟶ m.obj (pair x y),
    (∀ (R : CommAlgCat.{u} k) (x y : Φ.obj ⟨R⟩), Z.p.IsHomLift (𝟙 R) (e R x y)) ∧
    ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) (x y : Φ.obj ⟨R⟩) (x' y' : Φ.obj ⟨S⟩)
      (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x') (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y'),
      e R x y ≫ m.map (pairHom f u v) = pointHom f u v ≫ e S x' y'

/-- The product map of products in the fibres sends pairs to their products. -/
theorem isNaturalProduct_productMap :
    IsNaturalProduct Φ (ClassicalPrestack.ofPseudofunctor Φ hΦ) _
      (productMap hΦ (t := @t) (th := @th) @hth) (fun x y => ofPoints hΦ x y)
      (fun f => ofPointsHom hΦ f)
      (fun {R} x y => (⟨R, t x y⟩ : Pseudofunctor.Grothendieck Φ))
      (fun {R S} f {x y x' y'} u v =>
        (⟨f, th f u v⟩ : (⟨R, t x y⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨S, t x' y'⟩)) := by
  let e (R : CommAlgCat.{u} k) (x y : Φ.obj ⟨R⟩) : (⟨R, t x y⟩ : Pseudofunctor.Grothendieck Φ) ⟶
      (productMap hΦ (t := @t) (th := @th) @hth).obj (ofPoints hΦ x y) :=
    Pseudofunctor.productArrow th (𝟙 (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ))
      (toMoved (ofPoints hΦ x y)) rfl
  refine ⟨e, fun R x y => IsHomLift.map (Pseudofunctor.Grothendieck.forget Φ) (e R x y),
    fun R S f x y x' y' u v => ?_⟩
  let μ := ofPointsHom hΦ f u v
  let a : (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨S, x'⟩ := ⟨f, u⟩
  let b : (⟨R, y⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨S, y'⟩ := ⟨f, v⟩
  have h₁ : e R x y ≫ (productMap hΦ hth).map μ = Pseudofunctor.productArrow th (𝟙 _ ≫ a)
      (toMoved (ofPoints hΦ x y) ≫ movedMap μ) (congrArg (𝟙 R ≫ ·) (movedMap_base μ)) :=
    (Pseudofunctor.productArrow_comp hth _ _ _ _ rfl (movedMap_base μ) _).symm
  have h₂ : (⟨f, th f u v⟩ : (⟨R, t x y⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨S, t x' y'⟩) =
      Pseudofunctor.productArrow th a b rfl :=
    Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp (th f u v)).trans
      (congrArg (th f u) (Category.id_comp v)).symm)
  have h₃ : Pseudofunctor.productArrow th a b rfl ≫ e S x' y' =
      Pseudofunctor.productArrow th (a ≫ 𝟙 _) (b ≫ toMoved (ofPoints hΦ x' y')) rfl :=
    (Pseudofunctor.productArrow_comp hth _ _ _ _ rfl rfl _).symm
  refine h₁.trans (Eq.trans ?_ (h₃.symm.trans (congrArg (· ≫ e S x' y') h₂.symm)))
  congr 1
  · exact (Category.id_comp a).trans (Category.comp_id a).symm
  · exact toMoved_movedMap μ

end FurtherTheory.PairProduct

namespace ClassicalLanglands

/-- A morphism `m` from the square of the Picard stack of `X` to itself is a **tensor product
map** if it sends a pair of line bundles `(L, M)` on `X_R` to `L ⊗ M`, naturally in pairs of
isomorphisms of line bundles over maps of algebras. -/
def IsTensorMap {k : CommRingCat.{u}} {X : Over (Spec k)}
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) : Prop :=
  ∃ e : ∀ (R : CommAlgCat.{u} k) (L M : (picardPoints X).obj ⟨R⟩),
      tensorPoint L M ⟶ m.obj (pairPoint L M),
    (∀ (R : CommAlgCat.{u} k) (L M : (picardPoints X).obj ⟨R⟩),
      (picardPrestack X).p.IsHomLift (𝟙 R) (e R L M)) ∧
    ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) (L M : (picardPoints X).obj ⟨R⟩)
      (L' M' : (picardPoints X).obj ⟨S⟩)
      (u : ((picardPoints X).map f.toLoc).toFunctor.obj L ⟶ L')
      (v : ((picardPoints X).map f.toLoc).toFunctor.obj M ⟶ M'),
      e R L M ≫ m.map (pairPointHom f u v) = tensorPointHom f u v ≫ e S L' M'

end ClassicalLanglands

namespace FurtherTheory

open ClassicalLanglands AlgebraicGeometry.LineBundleTensor PairProduct

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The tensor product of the Picard stack is a tensor product map.** -/
theorem isTensorMap_picardTensor {k : CommRingCat.{u}} (X : Over (Spec k)) :
    IsTensorMap (picardTensor X) :=
  show IsNaturalProduct (picardPoints X) (picardPrestack X) (picardSquare X) (picardTensor X)
    (@pairPoint k X) (@pairPointHom k X) (@tensorPoint k X) (@tensorPointHom k X) from
  isNaturalProduct_productMap
    (Φ := points (tensorLeft X ⋙ Over.forget (Spec k)) (algSpec k).rightOp)
    (fun R => isGroupoid_picardPoints X R)
    (t := @tensorFiber _ _ _ _ (tensorLeft X ⋙ Over.forget (Spec k)) (algSpec k).rightOp)
    (th := @tensorFiberHom _ _ _ _ (tensorLeft X ⋙ Over.forget (Spec k)) (algSpec k).rightOp)
    (@tensorFiberHom_comp _ _ _ _ (tensorLeft X ⋙ Over.forget (Spec k)) (algSpec k).rightOp)

end FurtherTheory

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- Every point of the square of the Picard stack is a pair of line bundles over one algebra. -/
theorem exists_eq_pairPoint (P : (picardSquare X).obj) :
    ∃ (R : CommAlgCat.{u} k) (L M : (picardPoints X).obj ⟨R⟩), P = pairPoint L M := by
  obtain ⟨⟨R, L⟩, ⟨S, M⟩, i, hi⟩ := P
  obtain rfl : S = R := @IsHomLift.codomain_eq _ _ _ _ (𝟭 _) _ _ _ _ _ _ hi
  refine ⟨S, L, M, ?_⟩
  have h : i = Iso.refl S := Iso.ext (@IsHomLift.eq_of_isHomLift _ _ _ _ (𝟭 _) S S (𝟙 S) i.hom hi).symm
  subst h
  rfl

/-- **The value of a tensor product map at a pair of line bundles is their tensor product.** -/
theorem IsTensorMap.hasTensorValues
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : IsTensorMap m) : HasTensorValues m := by
  obtain ⟨e, he, -⟩ := hm
  intro P
  obtain ⟨R, L, M, rfl⟩ := exists_eq_pairPoint P
  have key : ∀ (c : Pseudofunctor.Grothendieck (picardPoints X)) (φ : tensorPoint L M ⟶ c)
      (_ : (picardPrestack X).p.IsHomLift (𝟙 R) φ)
      (h₁ : (picardPrestack X).p.obj ((picardSquareFst X).obj (pairPoint L M)) =
        (picardPrestack X).p.obj c)
      (h₂ : (picardPrestack X).p.obj ((picardSquareSnd X).obj (pairPoint L M)) =
        (picardPrestack X).p.obj c),
      Nonempty (bundleAt (c : (picardPrestack X).obj) ≅ Scheme.Modules.tensorObj
        ((Scheme.Modules.pullback (X ◁ (algSpec k).map (eqToHom h₁).op).left).obj
          (bundleAt ((picardSquareFst X).obj (pairPoint L M))))
        ((Scheme.Modules.pullback (X ◁ (algSpec k).map (eqToHom h₂).op).left).obj
          (bundleAt ((picardSquareSnd X).obj (pairPoint L M))))) := by
    rintro ⟨S, N⟩ ⟨f, u⟩ hφ h₁ h₂
    obtain rfl : R = S := h₁
    obtain rfl : 𝟙 R = f := @IsHomLift.eq_of_isHomLift _ _ _ _ (picardPrestack X).p _ _ _ _ hφ
    let T := (X ⊗ (algSpec k).obj (op R)).left
    let v : (tensorPoint L M : Pseudofunctor.Grothendieck (picardPoints X)).fiber ⟶ N :=
      ((picardPoints X).mapId ⟨R⟩).inv.toNatTrans.app _ ≫ u
    have h : 𝟙 T = (X ◁ (algSpec k).map (𝟙 R).op).left := by simp [T]
    exact ⟨((ObjectProperty.ι _).mapIso v.iso).symm ≪≫ Scheme.Modules.tensorMapIso
      (((Scheme.Modules.pullbackId T).app _).symm ≪≫ (Scheme.Modules.pullbackCongr h).app _)
      (((Scheme.Modules.pullbackId T).app _).symm ≪≫ (Scheme.Modules.pullbackCongr h).app _)⟩
  exact key _ _ (he R L M) _ _

variable (X) in
/-- **The Picard stack of a scheme has a tensor product map.** -/
theorem exists_isTensorMap :
    ∃ m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory, IsTensorMap m :=
  ⟨_, FurtherTheory.isTensorMap_picardTensor X⟩

end ClassicalLanglands

end
