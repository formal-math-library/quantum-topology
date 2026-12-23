import Canon.Lemmas.HigherCat.Bar
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# The `Γ`-object of the k-fold bar construction

The multi-simplices of each shape of the k-fold bar construction of a commutative monoid `A`
form a commutative monoid under the addition of labels, and the simplicial operators are
homomorphisms. The `Γ`-object of this diagram of commutative monoids has at `⟨m⟩` the `m`-tuples
of multi-simplices of the bar construction, with discrete levels: the k-fold delooping of `A`
together with the addition of `A`, whose cells of dimension `k` are the elements of `A`. It is a
test object for constructions on `Γ`-objects that use cells of higher dimension, such as
iterated loopings.

## Main definitions

* `HigherCat.boxSubmonoid A m`: the box functions on the grid of shape `m`, as a submonoid of
  all functions of two grid vertices.
* `HigherCat.barMon k`: the k-fold bar construction as a diagram of commutative monoids, as a
  functor of the monoid.
* `HigherCat.barGamma k`: the `Γ`-object of the k-fold bar construction, as a functor of the
  monoid.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {k : ℕ}

section Box

variable (A : Type u) [AddCommMonoid A]

/-- The box functions on the grid of shape `m` form a submonoid of the functions of two grid
vertices under the addition of values. -/
def boxSubmonoid (m : Fin k → SimplexCategory) :
    AddSubmonoid (GridVertex m → GridVertex m → A) where
  carrier := {f | IsBoxFunction A f}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => (add_zero 0).symm⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun p q h => ?_, fun i p q y hp hq => ?_⟩
    · show f p q + g p q = 0
      rw [hf.1 p q h, hg.1 p q h, add_zero]
    · show f p q + g p q = (f p _ + g p _) + (f _ q + g _ q)
      rw [hf.2 i p q y hp hq, hg.2 i p q y hp hq, add_add_add_comm]

variable {A} {B : Type u} [AddCommMonoid B]

/-- Substitution along a morphism of multi-indices, as a homomorphism between the monoids of
box functions. -/
def boxSubmonoid.comap {m m' : Fin k → SimplexCategory} (θ : m ⟶ m') :
    boxSubmonoid A m' →+ boxSubmonoid A m where
  toFun f := ⟨_, f.2.comp_map θ⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Applying a homomorphism of monoids to the values of box functions, as a homomorphism between
the monoids of box functions. -/
def boxSubmonoid.map (φ : A →+ B) (m : Fin k → SimplexCategory) :
    boxSubmonoid A m →+ boxSubmonoid B m where
  toFun f := ⟨fun p q => φ (f.1 p q),
    fun p q h => (congrArg φ (f.2.1 p q h)).trans (map_zero φ),
    fun i p q y hp hq => (congrArg φ (f.2.2 i p q y hp hq)).trans (map_add φ _ _)⟩
  map_zero' := Subtype.ext (funext fun _ => funext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add φ _ _)

/-- The value of box functions on a pair of grid vertices, as a homomorphism of monoids. -/
def boxSubmonoid.eval {m : Fin k → SimplexCategory} (p q : GridVertex m) :
    boxSubmonoid A m →+ A where
  toFun f := f.1 p q
  map_zero' := rfl
  map_add' _ _ := rfl

/-- On a grid with no cells in some direction the only box function is zero. -/
theorem boxSubmonoid.eq_zero_of_len_eq_zero {m : Fin k → SimplexCategory} {i : Fin k}
    (h : (m i).len = 0) (f : boxSubmonoid A m) : f = 0 :=
  Subtype.ext (congrArg Subtype.val
    (barSet.eq_zero_of_len_eq_zero h (⟨f.1, f.2⟩ : (barSet k A).obj (op m))))

/-- On a grid with one cell a box function is its value on the pair of opposite corners, and
every element of the monoid is such a value. -/
theorem boxSubmonoid.eval_corner_bijective {m : Fin k → SimplexCategory}
    (hm : m = fun _ => ⦋1⦌) :
    Function.Bijective (boxSubmonoid.eval (A := A) (m := m) (fun _ => 0) fun _ => Fin.last _) := by
  subst hm
  exact (barSet.cubeEquiv (k := k) A).bijective

end Box

variable (k)

/-- The k-fold bar construction as a diagram of commutative monoids indexed by the
multi-indices, as a functor of the monoid: the box functions on each grid under the addition of
values, with substitution along the morphisms of multi-indices. -/
def barMon : AddCommMonCat.{u} ⥤ (Fin k → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u} where
  obj A :=
    { obj := fun m => AddCommMonCat.of (boxSubmonoid A m.unop)
      map := fun θ => AddCommMonCat.ofHom (boxSubmonoid.comap θ.unop)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map φ :=
    { app := fun m => AddCommMonCat.ofHom (boxSubmonoid.map φ.hom m.unop)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `Γ`-object of the k-fold bar construction of a commutative monoid, as a functor of the
monoid: the level `l` of its value at `⟨m⟩` is the discrete simplicial set on the `m`-tuples of
box functions on the grid of shape `l`. -/
def barGamma : AddCommMonCat.{u} ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} k :=
  barMon k ⋙ gammaMonoid

namespace barGamma

variable {k} (A : Type u) [AddCommMonoid A] {B : Type u} [AddCommMonoid B]

/-- A morphism `f` of `Γ` acts on the vertices of the levels of the `Γ`-object of the bar
construction by pushing tuples of box functions forward along `f`. -/
theorem obj_map_app {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (l : (Fin k → SimplexCategory)ᵒᵖ) (c : Fin m → boxSubmonoid A l.unop) :
    ((((barGamma k).obj (AddCommMonCat.of A)).map f).app l).app (op ⦋0⦌) c =
      gammaPush f.hom.toFun c :=
  rfl

variable {A} in
/-- The map of `Γ`-objects induced by a homomorphism of monoids acts on the vertices of the
levels by applying the homomorphism to the values of every box function of a tuple. -/
theorem map_app_app (φ : A →+ B) (m : ℕ) (l : (Fin k → SimplexCategory)ᵒᵖ)
    (c : Fin m → boxSubmonoid A l.unop) :
    ((((barGamma k).map (AddCommMonCat.ofHom φ)).app m).app l).app (op ⦋0⦌) c =
      boxSubmonoid.map φ l.unop ∘ c :=
  rfl

end barGamma

end HigherCat
