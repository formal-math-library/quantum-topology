import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Pushing the comma category of an opfibration into the total category

For a functor `p : D ⥤ I` with strongly cocartesian lifts, an object `(d, u : p d ⟶ i)` of the
comma category is sent to the target of a lift of `u` at `d`.  This is a retraction, up to
vertical isomorphisms, of the inclusion of `D`, and turns the change of the object `i` into
cocartesian morphisms.

## Main definitions and results

* `InfinityCat.RelativeLocalization.CocartesianLifts p`.
* `InfinityCat.RelativeLocalization.CocartesianLifts.push`.
* `InfinityCat.RelativeLocalization.CocartesianLifts.isStronglyCocartesian_push_map`.
-/

universe v v' u u'

open CategoryTheory Functor

namespace InfinityCat.RelativeLocalization

variable {D : Type u} [Category.{v} D] {I : Type u'} [Category.{v'} I]

/-- A choice of a strongly cocartesian lift of every morphism out of the image of an object. -/
structure CocartesianLifts (p : D ⥤ I) where
  /-- The target of the lift. -/
  obj : Comma p (𝟭 I) → D
  /-- The lift. -/
  lift : ∀ x, x.left ⟶ obj x
  cocartesian : ∀ x, p.IsStronglyCocartesian x.hom (lift x)

namespace CocartesianLifts

variable {p : D ⥤ I} (c : CocartesianLifts p)

instance (x : Comma p (𝟭 I)) : p.IsStronglyCocartesian x.hom (c.lift x) :=
  c.cocartesian x

/-- The composite of a morphism of the comma category with the lift lies over the composite. -/
theorem isHomLift_left_lift {x y : Comma p (𝟭 I)} (θ : x ⟶ y) :
    p.IsHomLift (p.map θ.left ≫ y.hom) (θ.left ≫ c.lift y) :=
  IsHomLift.comp p (p.map θ.left) y.hom θ.left (c.lift y)

/-- The induced morphism between targets of lifts. -/
noncomputable def mapLift {x y : Comma p (𝟭 I)} (θ : x ⟶ y) : c.obj x ⟶ c.obj y :=
  have := c.isHomLift_left_lift θ
  IsStronglyCocartesian.map p x.hom (c.lift x) (g := θ.right) (f' := p.map θ.left ≫ y.hom) θ.w
    (θ.left ≫ c.lift y)

instance {x y : Comma p (𝟭 I)} (θ : x ⟶ y) : p.IsHomLift θ.right (c.mapLift θ) :=
  have := c.isHomLift_left_lift θ
  IsStronglyCocartesian.map_isHomLift p x.hom (c.lift x) θ.w (θ.left ≫ c.lift y)

@[reassoc]
theorem lift_mapLift {x y : Comma p (𝟭 I)} (θ : x ⟶ y) :
    c.lift x ≫ c.mapLift θ = θ.left ≫ c.lift y :=
  have := c.isHomLift_left_lift θ
  IsStronglyCocartesian.fac p x.hom (c.lift x) θ.w (θ.left ≫ c.lift y)

/-- **Pushing along the morphism to the base.** -/
noncomputable def push : Comma p (𝟭 I) ⥤ D where
  obj := c.obj
  map θ := c.mapLift θ
  map_id x := by
    have : p.IsHomLift (𝟙 x.right) (c.mapLift (𝟙 x)) :=
      inferInstanceAs (p.IsHomLift (𝟙 x : x ⟶ x).right (c.mapLift (𝟙 x)))
    have : p.IsHomLift (𝟙 x.right) (𝟙 (c.obj x)) :=
      IsHomLift.id (IsHomLift.codomain_eq p x.hom (c.lift x))
    refine IsStronglyCocartesian.ext p x.hom (c.lift x) (𝟙 x.right) ?_
    rw [lift_mapLift]
    simp
  map_comp {x y z} θ θ' := by
    have : p.IsHomLift (θ.right ≫ θ'.right) (c.mapLift (θ ≫ θ')) :=
      inferInstanceAs (p.IsHomLift (θ ≫ θ').right (c.mapLift (θ ≫ θ')))
    refine IsStronglyCocartesian.ext p x.hom (c.lift x) (θ.right ≫ θ'.right) ?_
    rw [lift_mapLift, lift_mapLift_assoc, lift_mapLift]
    simp

/-- A morphism that keeps the object of `D` is pushed to a cocartesian morphism. -/
theorem isStronglyCocartesian_push_map {x y : Comma p (𝟭 I)} (θ : x ⟶ y) [IsIso θ.left] :
    p.IsStronglyCocartesian θ.right (c.push.map θ) := by
  have h : p.IsStronglyCocartesian (x.hom ≫ θ.right) (c.lift x ≫ c.mapLift θ) := by
    have e : x.hom ≫ θ.right = p.map θ.left ≫ y.hom := θ.w.symm
    rw [lift_mapLift, e]
    infer_instance
  have := c.cocartesian x
  have : p.IsHomLift θ.right (c.push.map θ) := inferInstanceAs (p.IsHomLift θ.right (c.mapLift θ))
  exact @IsStronglyCocartesian.of_comp _ _ _ _ p _ _ _ _ _ _ x.hom θ.right (c.lift x)
    (c.push.map θ) (c.cocartesian x) h this

/-- An inclusion of `D` into the comma category. -/
@[simps]
def include_ (p : D ⥤ I) : D ⥤ Comma p (𝟭 I) where
  obj d := ⟨d, p.obj d, 𝟙 (p.obj d)⟩
  map f := { left := f, right := p.map f }

/-- The lifts of identities are vertical. -/
theorem isHomLift_lift_include (d : D) :
    p.IsHomLift (𝟙 (p.obj d)) (c.lift ((include_ p).obj d)) :=
  (c.cocartesian ((include_ p).obj d)).toIsHomLift

instance isIso_lift_include (d : D) : IsIso (c.lift ((include_ p).obj d)) :=
  have : IsIso ((include_ p).obj d).hom := inferInstanceAs (IsIso (𝟙 (p.obj d)))
  IsStronglyCocartesian.isIso_of_base_isIso p ((include_ p).obj d).hom _

/-- The comparison of `D` with its push. -/
noncomputable def unitTrans : 𝟭 D ⟶ include_ p ⋙ c.push where
  app d := c.lift ((include_ p).obj d)
  naturality _ _ f := (c.lift_mapLift ((include_ p).map f)).symm

theorem obj_proj (x : Comma p (𝟭 I)) : p.obj (c.obj x) = x.right :=
  IsHomLift.codomain_eq p x.hom (c.lift x)

/-- The comparison of an object with the inclusion of its push. -/
noncomputable def counitTrans : 𝟭 (Comma p (𝟭 I)) ⟶ c.push ⋙ include_ p where
  app x :=
    { left := c.lift x
      right := eqToHom (c.obj_proj x).symm
      w := by
        change p.map (c.lift x) ≫ 𝟙 (p.obj (c.obj x)) = x.hom ≫ eqToHom (c.obj_proj x).symm
        rw [Category.comp_id, IsHomLift.fac' p x.hom (c.lift x)]
        simp }
  naturality x y θ := by
    ext
    · exact (c.lift_mapLift θ).symm
    · change θ.right ≫ eqToHom (c.obj_proj y).symm = eqToHom (c.obj_proj x).symm ≫ p.map (c.mapLift θ)
      rw [IsHomLift.fac' p θ.right (c.mapLift θ)]
      simp

/-- A choice of lifts exists when every morphism has one. -/
theorem nonempty (p : D ⥤ I)
    (h : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ) :
    Nonempty (CocartesianLifts p) :=
  ⟨⟨fun x => (h x.left x.hom).choose, fun x => (h x.left x.hom).choose_spec.choose,
    fun x => (h x.left x.hom).choose_spec.choose_spec⟩⟩

end CocartesianLifts

end InfinityCat.RelativeLocalization
