/-
A small category that classifies functors of two variables with a balancing.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# The category that classifies balancings

Let a monoidal category `X` act on `Y` from the right and on `Y'` from the left.

* `FurtherNotions.KellyProduct.Classifying X Y Y'`: a category with a functor of two variables from `Y`
  and `Y'` with a balancing, `FurtherNotions.KellyProduct.universal`.
* `FurtherNotions.KellyProduct.lift`: every functor of two variables with a balancing is a functor on
  this category.
* `FurtherNotions.KellyProduct.exists_natTrans`: so are the transformations that commute with the
  balancings.

The category is essentially small when `X`, `Y` and `Y'` are small.
-/

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace FurtherNotions.KellyProduct

/-- The arrows of a path, with their endpoints. -/
def steps {V : Type u} [Quiver.{v} V] {a : V} :
    ∀ {b : V}, Quiver.Path a b → List (Σ p : V × V, p.1 ⟶ p.2)
  | _, .nil => []
  | _, .cons p f => ⟨(_, _), f⟩ :: steps p

/-- A path is determined by its arrows. -/
theorem steps_injective {V : Type u} [Quiver.{v} V] {a b : V} :
    Function.Injective (steps (a := a) (b := b)) := by
  intro p q h
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q g => simp [steps] at h
  | cons p f ih =>
    cases q with
    | nil => simp [steps] at h
    | cons q g =>
      simp only [steps, List.cons.injEq, Sigma.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨rfl, -⟩, hf⟩, hp⟩ := h
      rw [ih hp, eq_of_heq hf]

/-- The path category of a small quiver is small. -/
instance {V : Type u} [Quiver.{v} V] [Small.{w} V] [∀ a b : V, Small.{w} (a ⟶ b)] :
    LocallySmall.{w} (Paths V) where
  hom_small _ _ := small_of_injective steps_injective

/-- Pairs of objects of `Y` and `Y'`, as the vertices of a quiver that depends on `X`. -/
structure Vertex (X Y Y' : Type (u + 1)) where
  /-- The pair of objects. -/
  pair : Y × Y'

variable {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalRightAction X Y]
  {Y' : Type (u + 1)} [Category.{u} Y'] [MonoidalLeftAction X Y']

/-- The arrows between pairs of objects: pairs of morphisms, and arrows from `(y ⊙ᵣ x, y')` to
`(y, x ⊙ₗ y')` and back. -/
inductive Arrow (p q : Vertex X Y Y') : Type (u + 1)
  /-- A pair of morphisms. -/
  | pair (f : p.pair ⟶ q.pair)
  /-- The arrow from `(y ⊙ᵣ x, y')` to `(y, x ⊙ₗ y')`. -/
  | balance (y : Y) (x : X) (y' : Y') (hp : p = ⟨(y ⊙ᵣ x, y')⟩) (hq : q = ⟨(y, x ⊙ₗ y')⟩)
  /-- The arrow from `(y, x ⊙ₗ y')` to `(y ⊙ᵣ x, y')`. -/
  | unbalance (y : Y) (x : X) (y' : Y') (hp : p = ⟨(y, x ⊙ₗ y')⟩) (hq : q = ⟨(y ⊙ᵣ x, y')⟩)

instance : Quiver (Vertex X Y Y') where
  Hom := Arrow

variable {L : Type (u + 1)} [Category.{u} L]

/-- The values of a functor of two variables with a balancing on the arrows. -/
def evaluate (Φ : BalancedData X Y Y' L) : Vertex X Y Y' ⥤q L where
  obj p := (Φ.functor.obj p.pair.1).obj p.pair.2
  map {p q} a := match p, q, a with
    | _, _, .pair f => (Functor.uncurry.obj Φ.functor).map f
    | _, _, .balance y x y' rfl rfl => (Φ.balancing y x y').hom
    | _, _, .unbalance y x y' rfl rfl => (Φ.balancing y x y').inv

variable (X Y Y') in
/-- Two paths are identified when every functor with a balancing takes them to the same
morphism. -/
def pathRel : HomRel (Paths (Vertex X Y Y')) := fun _ _ f g =>
  ∀ (L : Type (u + 1)) [Category.{u} L] (Φ : BalancedData X Y Y' L),
    (Paths.lift (evaluate Φ)).map f = (Paths.lift (evaluate Φ)).map g

variable (X Y Y') in
/-- The category that classifies functors of two variables with a balancing. -/
abbrev Classifying := CategoryTheory.Quotient (pathRel X Y Y')

/-- The functor on the classifying category of a functor with a balancing. -/
def lift (Φ : BalancedData X Y Y' L) : Classifying X Y Y' ⥤ L :=
  CategoryTheory.Quotient.lift _ (Paths.lift (evaluate Φ)) fun _ _ _ _ h => h L Φ

/-- Morphisms of the classifying category are equal when every functor with a balancing takes them
to the same morphism. -/
theorem hom_ext {p q : Classifying X Y Y'} {f g : p ⟶ q}
    (h : ∀ (L : Type (u + 1)) [Category.{u} L] (Φ : BalancedData X Y Y' L),
      (lift Φ).map f = (lift Φ).map g) : f = g := by
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (pathRel X Y Y')).map_surjective f
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (pathRel X Y Y')).map_surjective g
  exact CategoryTheory.Quotient.sound _ fun L _ Φ => h L Φ

/-- The object of the classifying category given by a pair of objects. -/
abbrev point (p : Vertex X Y Y') : Classifying X Y Y' :=
  (CategoryTheory.Quotient.functor (pathRel X Y Y')).obj ((Paths.of _).obj p)

/-- The morphism of the classifying category given by an arrow. -/
def arrow {p q : Vertex X Y Y'} (a : Arrow p q) : point p ⟶ point q :=
  (CategoryTheory.Quotient.functor (pathRel X Y Y')).map ((Paths.of _).map a)

/-- The functor of a functor with a balancing, on arrows. -/
@[simp]
theorem lift_arrow (Φ : BalancedData X Y Y' L) {p q : Vertex X Y Y'} (a : Arrow p q) :
    (lift Φ).map (arrow a) = (evaluate Φ).map a :=
  Paths.lift_toPath _ _

variable (X Y Y') in
/-- The functor from pairs of objects to the classifying category. -/
def pairs : Y × Y' ⥤ Classifying X Y Y' where
  obj p := point ⟨p⟩
  map f := arrow (.pair f)
  map_id p := hom_ext fun L _ Φ => by
    rw [lift_arrow, CategoryTheory.Functor.map_id]
    exact (Functor.uncurry.obj Φ.functor).map_id p
  map_comp f g := hom_ext fun L _ Φ => by
    rw [lift_arrow, Functor.map_comp, lift_arrow, lift_arrow]
    exact (Functor.uncurry.obj Φ.functor).map_comp f g

/-- The universal balancing. -/
@[simps]
def balance (y : Y) (x : X) (y' : Y') :
    point (X := X) ⟨(y ⊙ᵣ x, y')⟩ ≅ point ⟨(y, x ⊙ₗ y')⟩ where
  hom := arrow (.balance y x y' rfl rfl)
  inv := arrow (.unbalance y x y' rfl rfl)
  hom_inv_id := hom_ext fun L _ Φ => by
    rw [Functor.map_comp, lift_arrow, lift_arrow, CategoryTheory.Functor.map_id]
    exact (Φ.balancing y x y').hom_inv_id
  inv_hom_id := hom_ext fun L _ Φ => by
    rw [Functor.map_comp, lift_arrow, lift_arrow, CategoryTheory.Functor.map_id]
    exact (Φ.balancing y x y').inv_hom_id

variable (X Y Y') in
/-- The universal functor with a balancing. -/
def universal : BalancedData X Y Y' (Classifying X Y Y') where
  functor := Functor.curry.obj (pairs X Y Y')
  balancing := balance
  balancing_naturality f g h := hom_ext fun L _ Φ => by
    have e := Φ.balancing_naturality f g h
    simp [pairs, evaluate] at e ⊢
    exact e
  pentagon y x x' y' := hom_ext fun L _ Φ => by
    have e := Φ.pentagon y x x' y'
    simp [pairs, evaluate] at e ⊢
    exact e
  triangle y y' := hom_ext fun L _ Φ => by
    have e := Φ.triangle y y'
    simp [pairs, evaluate] at e ⊢
    exact e

/-- The functor on the classifying category, on a morphism in the first variable. -/
theorem lift_map_left (Φ : BalancedData X Y Y' L) {y₁ y₂ : Y} (f : y₁ ⟶ y₂) (y' : Y') :
    (lift Φ).map (((universal X Y Y').functor.map f).app y') = (Φ.functor.map f).app y' := by
  refine (lift_arrow Φ _).trans ?_
  simp [evaluate]
  rfl

/-- The functor on the classifying category, on a morphism in the second variable. -/
theorem lift_map_right (Φ : BalancedData X Y Y' L) (y : Y) {y₁ y₂ : Y'} (g : y₁ ⟶ y₂) :
    (lift Φ).map (((universal X Y Y').functor.obj y).map g) = (Φ.functor.obj y).map g := by
  refine (lift_arrow Φ _).trans ?_
  simp [evaluate]
  rfl

/-- The functor on the classifying category takes the universal balancing to the given one. -/
theorem lift_map_balancing (Φ : BalancedData X Y Y' L) (y : Y) (x : X) (y' : Y') :
    (lift Φ).map ((universal X Y Y').balancing y x y').hom = (Φ.balancing y x y').hom :=
  lift_arrow Φ _

/-- The arrow of a pair of morphisms is the composite of the arrows of its components. -/
theorem arrow_pair {p q : Vertex X Y Y'} (f : p.pair ⟶ q.pair) :
    arrow (.pair f) = arrow (q := ⟨(q.pair.1, p.pair.2)⟩) (.pair (Prod.mkHom f.1 (𝟙 _))) ≫
      arrow (.pair (Prod.mkHom (𝟙 _) f.2)) :=
  hom_ext fun L _ Φ => by
    rw [Functor.map_comp, lift_arrow, lift_arrow, lift_arrow]
    simp [evaluate]
    rfl

/-- Transformations of functors on the classifying category can be given on pairs of objects. -/
theorem exists_natTrans {H H' : Classifying X Y Y' ⥤ L}
    (τ : ∀ y y', H.obj (((universal X Y Y').functor.obj y).obj y') ⟶
      H'.obj (((universal X Y Y').functor.obj y).obj y'))
    (h₁ : ∀ {y₁ y₂ : Y} (f : y₁ ⟶ y₂) (y' : Y'),
      H.map (((universal X Y Y').functor.map f).app y') ≫ τ y₂ y' =
        τ y₁ y' ≫ H'.map (((universal X Y Y').functor.map f).app y'))
    (h₂ : ∀ (y : Y) {y₁ y₂ : Y'} (g : y₁ ⟶ y₂),
      H.map (((universal X Y Y').functor.obj y).map g) ≫ τ y y₂ =
        τ y y₁ ≫ H'.map (((universal X Y Y').functor.obj y).map g))
    (h₃ : ∀ (y : Y) (x : X) (y' : Y'),
      H.map ((universal X Y Y').balancing y x y').hom ≫ τ y (x ⊙ₗ y') =
        τ (y ⊙ᵣ x) y' ≫ H'.map ((universal X Y Y').balancing y x y').hom) :
    ∃ σ : H ⟶ H', ∀ y y', σ.app (((universal X Y Y').functor.obj y).obj y') = τ y y' := by
  let O := Paths.of (Vertex X Y Y')
  let R := CategoryTheory.Quotient.functor (pathRel X Y Y')
  let σ (p : Paths (Vertex X Y Y')) : H.obj (R.obj p) ⟶ H'.obj (R.obj p) :=
    τ (Vertex.pair p).1 (Vertex.pair p).2
  have h {p q : Vertex X Y Y'} (a : Arrow p q) :
      H.map (arrow a) ≫ σ (O.obj q) = σ (O.obj p) ≫ H'.map (arrow a) := by
    match p, q, a with
    | p, q, .pair f =>
      rw [arrow_pair, H.map_comp, H'.map_comp, Category.assoc]
      exact (congrArg (_ ≫ ·) (h₂ q.pair.1 f.2)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (h₁ f.1 p.pair.2)).trans (Category.assoc _ _ _)))
    | _, _, .balance y x y' rfl rfl => exact h₃ y x y'
    | _, _, .unbalance y x y' rfl rfl =>
      have e : (H.mapIso (balance y x y')).hom ≫ σ (O.obj _) =
        σ (O.obj _) ≫ (H'.mapIso (balance y x y')).hom := h₃ y x y'
      exact (Iso.inv_comp_eq _).2 (((Iso.comp_inv_eq _).2 e).symm.trans (Category.assoc _ _ _))
  refine ⟨CategoryTheory.Quotient.natTransLift _ { app := σ, naturality := fun p q f => ?_ },
    fun y y' => rfl⟩
  refine Paths.induction (fun {p q} f => H.map (R.map f) ≫ σ q = σ p ≫ H'.map (R.map f))
    ?_ (fun p q hp => ?_) f
  · intro p
    rw [R.map_id, H.map_id, H'.map_id, Category.id_comp, Category.comp_id]
  · rw [R.map_comp, H.map_comp, H'.map_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) (h q)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hp).trans (Category.assoc _ _ _)))

instance [Small.{u} X] [Small.{u} Y] [Small.{u} Y'] :
    EssentiallySmall.{u} (Classifying X Y Y') := by
  have : Small.{u} (Vertex X Y Y') := small_of_injective (f := Vertex.pair) fun p q h => by
    cases p
    cases q
    exact congrArg _ h
  have (p q : Vertex X Y Y') : Small.{u} (p ⟶ q) := by
    have : Small.{u} (p.pair ⟶ q.pair) := small_self _
    let f (a : Arrow p q) : (p.pair ⟶ q.pair) ⊕ (Y × X × Y') ⊕ (Y × X × Y') := match a with
      | .pair f => .inl f
      | .balance y x y' _ _ => .inr (.inl (y, x, y'))
      | .unbalance y x y' _ _ => .inr (.inr (y, x, y'))
    refine small_of_injective (f := f) fun a b h => ?_
    cases a <;> cases b <;> simp_all [f]
  have : Small.{u} (Paths (Vertex X Y Y')) := ‹Small.{u} (Vertex X Y Y')›
  have : Small.{u} (Classifying X Y Y') := small_map (CategoryTheory.Quotient.equiv _)
  have : LocallySmall.{u} (Classifying X Y Y') := ⟨fun p q =>
    small_of_surjective (CategoryTheory.Quotient.functor (pathRel X Y Y')).map_surjective⟩
  infer_instance

end FurtherNotions.KellyProduct
