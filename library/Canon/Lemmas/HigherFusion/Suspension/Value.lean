/-
Values of module transformations at given objects.
-/
import Canon.Lemmas.TensorCat.Suspension.AssociatorCells

/-!
# Values of module transformations

`Maps` records where a module functor sends an object. For two module functors sending `x` to `y`
and to `y'`, a transformation between them has a value `y ⟶ y'` at `x`. Transformations that are
carried have the identity as value, and values compose and whisker, so an equation between pastings
becomes an equation between values.

## Main definitions

* `HigherFusion.Suspension.HasValue`: a transformation has a given value at an object.
* `HigherFusion.Suspension.MapsHom`: a module functor sends a morphism to a given morphism.
-/

universe w v u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory TensorCat.Suspension

noncomputable section

namespace HigherFusion.Suspension

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {X Y Z W : SemisimpleModuleCat.{v, u} k A}

/-- A transformation has the value `t` at `x`, read through the given values of its ends. -/
def HasValue (x : X.carrier) {y y' : Y.carrier} {F G : X ⟶ Y} (η : F ⟶ G) (t : y ⟶ y')
    [f : Maps F x y] [g : Maps G x y'] : Prop :=
  η.1.app x ≫ g.iso.hom = f.iso.hom ≫ t

/-- A module functor sends the morphism `t` to `s`, read through the given values. -/
def MapsHom (K : Y ⟶ Z) {y y' : Y.carrier} {z z' : Z.carrier} (t : y ⟶ y') (s : z ⟶ z')
    [f : Maps K y z] [g : Maps K y' z'] : Prop :=
  K.functor.map t ≫ g.iso.hom = f.iso.hom ≫ s

variable {x : X.carrier} {y y' y'' : Y.carrier}

/-- A carried transformation has the identity as value. -/
theorem HasValue.of_carried {F G : X ⟶ Y} [Maps F x y] [Maps G x y] {η : F ⟶ G}
    (h : Carried x η) : HasValue x η (𝟙 y) :=
  Eq.trans h (Category.comp_id _).symm

/-- Two transformations with equal values at `x` agree there. -/
theorem HasValue.eq {F G : X ⟶ Y} [Maps F x y] [g : Maps G x y'] {η θ : F ⟶ G} {t t' : y ⟶ y'}
    (hη : HasValue x η t) (hθ : HasValue x θ t') (h : t = t') : η.1.app x = θ.1.app x := by
  subst h
  exact (cancel_mono g.iso.hom).1 (hη.trans hθ.symm)

/-- A value may be replaced by an equal one. -/
theorem HasValue.congr {F G : X ⟶ Y} [Maps F x y] [Maps G x y'] {η : F ⟶ G}
    {t t' : y ⟶ y'} (h : HasValue x η t) (e : t = t') : HasValue x η t' :=
  e ▸ h

theorem hasValue_id (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    HasValue x (𝟙 F) (𝟙 y) :=
  .of_carried (carried_id x F)

theorem HasValue.comp {F G H : X ⟶ Y} [Maps F x y] [g : Maps G x y'] [Maps H x y'']
    {η : F ⟶ G} {θ : G ⟶ H} {t : y ⟶ y'} {t' : y' ⟶ y''} (hη : HasValue x η t)
    (hθ : HasValue x θ t') : HasValue x (η ≫ θ) (t ≫ t') :=
  (Category.assoc _ _ _).trans ((congrArg (η.1.app x ≫ ·) hθ).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t') hη).trans (Category.assoc _ _ _))))

theorem HasValue.inv {F G : X ⟶ Y} [f : Maps F x y] [g : Maps G x y'] {e : F ≅ G}
    {t : y ⟶ y'} {t' : y' ⟶ y} (h : HasValue x e.hom t) (ht : t ≫ t' = 𝟙 y) :
    HasValue x e.inv t' := by
  unfold HasValue at h ⊢
  have hi : e.inv.1.app x ≫ e.hom.1.app x = 𝟙 _ :=
    congrArg (fun η : G ⟶ G => η.1.app x) e.inv_hom_id
  calc e.inv.1.app x ≫ f.iso.hom
      = e.inv.1.app x ≫ (f.iso.hom ≫ t) ≫ t' := by rw [Category.assoc, ht, Category.comp_id]
    _ = g.iso.hom ≫ t' := by
        rw [← h]
        simp only [← Category.assoc]
        exact congrArg (· ≫ t') ((congrArg (· ≫ g.iso.hom) hi).trans (Category.id_comp _))

theorem HasValue.whiskerLeft {z z' : Z.carrier} {K : X ⟶ Y} [f : Maps K x y] {F G : Y ⟶ Z}
    [Maps F y z] [g : Maps G y z'] {η : F ⟶ G} {t : z ⟶ z'} (h : HasValue y η t) :
    HasValue x (K ◁ η) t := by
  change η.1.app (K.functor.obj x) ≫ G.functor.map f.iso.hom ≫ g.iso.hom =
    (F.functor.map f.iso.hom ≫ _) ≫ t
  rw [Category.assoc, ← h, ← Category.assoc, ← η.1.naturality, Category.assoc]

theorem HasValue.whiskerRight {z z' : Z.carrier} {F G : X ⟶ Y} [f : Maps F x y]
    [g : Maps G x y'] {η : F ⟶ G} {t : y ⟶ y'} (h : HasValue x η t) {K : Y ⟶ Z}
    [k₁ : Maps K y z] [k₂ : Maps K y' z'] {s : z ⟶ z'} (hK : MapsHom K t s) :
    HasValue x (η ▷ K) s := by
  change K.functor.map (η.1.app x) ≫ K.functor.map g.iso.hom ≫ _ =
    (K.functor.map f.iso.hom ≫ _) ≫ s
  rw [Category.assoc, ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, hK]

/-- A module functor sends an identity to an identity. -/
theorem mapsHom_id (K : Y ⟶ Z) {y : Y.carrier} {z : Z.carrier} [Maps K y z] :
    MapsHom K (𝟙 y) (𝟙 z) := by
  simp [MapsHom]

/-- A composite sends a morphism where the factors send it. -/
theorem MapsHom.comp {z z' : Z.carrier} {w w' : W.carrier} {K : Y ⟶ Z} {L : Z ⟶ W}
    {t : y ⟶ y'} {s : z ⟶ z'} {r : w ⟶ w'} [f : Maps K y z] [g : Maps K y' z'] [Maps L z w]
    [Maps L z' w'] (hK : MapsHom K t s) (hL : MapsHom L s r) : MapsHom (K ≫ L) t r := by
  change L.functor.map (K.functor.map t) ≫ L.functor.map g.iso.hom ≫ _ =
    (L.functor.map f.iso.hom ≫ _) ≫ r
  rw [Category.assoc, ← Functor.map_comp_assoc, hK, Functor.map_comp, Category.assoc, hL]

section Products

variable [BraidedCategory A] (P : Products.{w, v, u} k A)
  {X' Y' : SemisimpleModuleCat.{v, u} k A}

/-- A product of module functors sends `t ⊠ r` to the product of the images. -/
theorem mapsHom_tensorHom {x₁ x₂ : X.carrier} {y₁ y₂ : Y.carrier} {x₁' x₂' : X'.carrier}
    {y₁' y₂' : Y'.carrier} {F : X ⟶ X'} {G : Y ⟶ Y'} [f₁ : Maps F x₁ x₁'] [f₂ : Maps F x₂ x₂']
    [g₁ : Maps G y₁ y₁'] [g₂ : Maps G y₂ y₂'] {t : x₁ ⟶ x₂} {t' : x₁' ⟶ x₂'} {r : y₁ ⟶ y₂}
    {r' : y₁' ⟶ y₂'} (hF : MapsHom F t t') (hG : MapsHom G r r') :
    MapsHom (P.tensorHom F G) (P.pureHom t r) (P.pureHom t' r') := by
  change (P.tensorHom F G).functor.map (P.pureHom t r) ≫
      (P.boxMap F G x₂ y₂).hom ≫ P.pureHom f₂.iso.hom g₂.iso.hom =
    ((P.boxMap F G x₁ y₁).hom ≫ P.pureHom f₁.iso.hom g₁.iso.hom) ≫ P.pureHom t' r'
  rw [P.boxMap_natural_assoc, Category.assoc, P.pureHom_comp, P.pureHom_comp, hF, hG]

/-- The reassociation sends `(t ⊠ r) ⊠ s` to `t ⊠ (r ⊠ s)`. -/
theorem mapsHom_assocHom {x₁ x₂ : X.carrier} {y₁ y₂ : Y.carrier} {z₁ z₂ : Z.carrier}
    (t : x₁ ⟶ x₂) (r : y₁ ⟶ y₂) (s : z₁ ⟶ z₂) :
    MapsHom (P.assocHom X Y Z) (P.pureHom (P.pureHom t r) s) (P.pureHom t (P.pureHom r s)) :=
  P.boxAssoc_natural t r s

/-- A product of transformations has the product of the values as value. -/
theorem HasValue.tensorHom₂ {y₀ : Y.carrier} {x₁ x₂ : X'.carrier} {y₁ y₂ : Y'.carrier}
    {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} [f : Maps F x x₁] [f' : Maps F' x x₂]
    [g : Maps G y₀ y₁] [g' : Maps G' y₀ y₂] {η : F ⟶ F'} {θ : G ⟶ G'} {t : x₁ ⟶ x₂}
    {r : y₁ ⟶ y₂} (hη : HasValue x η t) (hθ : HasValue y₀ θ r) :
    HasValue (P.pure x y₀) (P.tensorHom₂ η θ) (P.pureHom t r) := by
  change (P.tensorHom₂ η θ).1.app (P.pure x y₀) ≫
      (P.boxMap F' G' x y₀).hom ≫ P.pureHom f'.iso.hom g'.iso.hom =
    ((P.boxMap F G x y₀).hom ≫ P.pureHom f.iso.hom g.iso.hom) ≫ P.pureHom t r
  rw [P.tensorHom₂_app_assoc, Category.assoc, P.pureHom_comp, P.pureHom_comp, hη, hθ]

end Products

end HigherFusion.Suspension

end
