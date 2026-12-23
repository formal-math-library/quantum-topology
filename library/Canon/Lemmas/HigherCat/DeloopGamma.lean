import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.GammaMonoid
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.CategoryTheory.SingleObj

/-!
# The `Γ`-object of a commutative monoid regarded as a category with one object

A commutative monoid `M` is a symmetric monoidal category with one object, whose endomorphisms
are the elements of `M`, composed and tensored by the addition. Its `Γ`-object has at `⟨m⟩` the
nerve of the category with one object whose endomorphisms are the `m`-tuples of elements of `M`,
and a map of pointed sets acts by summing over its fibres. This file builds it and computes its
spaces of arrows: it is a test object for constructions on `Γ`-objects that use arrows, such as
loopings.

## Main definitions and results

* `HigherCat.gammaPushHom f`: the push-forward of tuples as a homomorphism of monoids.
* `HigherCat.gammaMon`: Segal's `Γ`-monoid of tuples of a commutative monoid.
* `HigherCat.deloopGamma`: the `Γ`-object of 1-uple simplicial spaces of a commutative monoid
  regarded as a category with one object.
* `HigherCat.deloopGamma.homEquiv`: the arrows between two objects of its value at `⟨m⟩` are the
  `m`-tuples.
* `HigherCat.deloopGamma.homEquiv_map`, `HigherCat.deloopGamma.homEquiv_app`: the maps of the
  `Γ`-object act on arrows by pushing tuples forward, and a homomorphism of monoids acts entry
  by entry.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

section Push

variable {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- The push-forward of tuples along a map of pointed sets, as a homomorphism between the
monoids of tuples, written multiplicatively. -/
def gammaPushHom {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) :
    Multiplicative (Fin m → M) →* Multiplicative (Fin k → M) :=
  AddMonoidHom.toMultiplicative
    { toFun := gammaPush f
      map_zero' := by
        funext j
        simp [gammaPush]
      map_add' := fun a b => by
        funext j
        simp only [gammaPush, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp }

/-- The push-forward homomorphism acts as the push-forward of tuples. -/
theorem gammaPushHom_apply {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (a : Multiplicative (Fin m → M)) :
    Multiplicative.toAdd (gammaPushHom f a) = gammaPush f (Multiplicative.toAdd a) :=
  rfl

end Push

/-- Segal's `Γ`-monoid of a commutative monoid `M`, as a functor of the monoid: its value at
`⟨m⟩` is the monoid of `m`-tuples of elements of `M`, written multiplicatively, and a map of
pointed sets acts by summing over its fibres. -/
def gammaMon : AddCommMonCat.{u} ⥤ SegalGamma ⥤ MonCat.{u} where
  obj M :=
    { obj := fun m => MonCat.of (Multiplicative (Fin m → M))
      map := fun f => MonCat.ofHom (gammaPushHom f.hom.toFun)
      map_id := fun m => MonCat.hom_ext (MonoidHom.ext fun a =>
        gammaPush_id (Multiplicative.toAdd a))
      map_comp := fun f g => MonCat.hom_ext (MonoidHom.ext fun a =>
        (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point (Multiplicative.toAdd a)).symm) }
  map φ :=
    { app := fun m => MonCat.ofHom (AddMonoidHom.toMultiplicative (φ.hom.compLeft (Fin m)))
      naturality := fun m k f => MonCat.hom_ext (MonoidHom.ext fun a =>
        gammaPush_map φ.hom f.hom.toFun (Multiplicative.toAdd a)) }
  map_id M := by
    apply NatTrans.ext
    funext m
    exact MonCat.hom_ext (MonoidHom.ext fun a => rfl)
  map_comp φ ψ := by
    apply NatTrans.ext
    funext m
    exact MonCat.hom_ext (MonoidHom.ext fun a => rfl)

/-- The `Γ`-object of 1-uple simplicial spaces of a commutative monoid `M` regarded as a
symmetric monoidal category with one object, as a functor of the monoid: its value at `⟨m⟩` is
the nerve, with discrete levels, of the category with one object whose endomorphisms are the
`m`-tuples of elements of `M`. -/
def deloopGamma : AddCommMonCat.{u} ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} 1 :=
  gammaMon ⋙ (Functor.whiskeringRight _ _ _).obj (MonCat.toCat ⋙ nerveFunctor ⋙ discreteSpace)

namespace deloopGamma

variable (M : Type u) [AddCommMonoid M] {N : Type u} [AddCommMonoid N]

/-- The value at `⟨m⟩` is the nerve of the category with one object on the `m`-tuples. -/
theorem obj_obj (m : ℕ) :
    (deloopGamma.obj (AddCommMonCat.of M)).obj m =
      discreteSpace.obj (nerve (SingleObj (Multiplicative (Fin m → M)))) :=
  rfl

/-- The value of the `Γ`-object at a morphism of `Γ` is the map of nerves induced by the
push-forward of tuples. -/
theorem obj_map {m k : SegalGamma} (f : m ⟶ k) :
    (deloopGamma.obj (AddCommMonCat.of M)).map f =
      discreteSpace.map (nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M))
        (Multiplicative (Fin k → M)) (gammaPushHom f.hom.toFun))) :=
  rfl

variable {M} in
/-- The component at `⟨m⟩` of the map of `Γ`-objects induced by a homomorphism of monoids is the
map of nerves induced by the homomorphism applied entry by entry. -/
theorem map_app (φ : M →+ N) (m : ℕ) :
    (deloopGamma.map (AddCommMonCat.ofHom φ)).app m =
      discreteSpace.map (nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M))
        (Multiplicative (Fin m → N)) (AddMonoidHom.toMultiplicative (φ.compLeft (Fin m))))) :=
  rfl

/-- The value at `⟨m⟩` has exactly one object. -/
instance instUniqueObj (m : ℕ) : Unique ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj :=
  (nerveEquiv (C := SingleObj (Multiplicative (Fin m → M)))).unique

/-- The arrows between two objects of the value at `⟨m⟩` of the `Γ`-object of a commutative
monoid are the `m`-tuples of elements of the monoid. -/
noncomputable def homEquiv (m : ℕ) (x y : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj) :
    (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x y).Obj ≃ (Fin m → M) :=
  (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin m → M)))) x y).trans
    (nerve.homEquiv.trans (Equiv.refl (Multiplicative (Fin m → M))))

/-- The identity arrow of an object of the value at `⟨m⟩` is the tuple of zeros. -/
theorem homEquiv_idHom (m : ℕ) (x : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj) :
    homEquiv M m x x (((deloopGamma.obj (AddCommMonCat.of M)).obj m).idHom x) = 0 := by
  have h := congrArg nerve.homEquiv (discreteSpace.homObjEquiv_idHom
    (nerve (SingleObj (Multiplicative (Fin m → M)))) x)
  exact h.trans (nerve.homEquiv_id _)

/-- A morphism `f` of `Γ` acts on the arrows of the `Γ`-object of a commutative monoid by
pushing tuples forward along `f`. -/
theorem homEquiv_map {m k : SegalGamma} (f : m ⟶ k)
    (x y : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj)
    (u : (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x y).Obj) :
    homEquiv M k _ _ (objMap (homSpaceMap ((deloopGamma.obj (AddCommMonCat.of M)).map f) x y) u) =
      gammaPush f.hom.toFun (homEquiv M m x y u) := by
  have h₁ := discreteSpace.homObjEquiv_homSpaceMap
    (N := nerve (SingleObj (Multiplicative (Fin m → M))))
    (M := nerve (SingleObj (Multiplicative (Fin k → M)))) x y
    (nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M)) (Multiplicative (Fin k → M))
      (gammaPushHom f.hom.toFun))) u
  have h₂ := homEquiv_map_nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M))
    (Multiplicative (Fin k → M)) (gammaPushHom f.hom.toFun))
    (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin m → M)))) x y u)
  exact (congrArg nerve.homEquiv h₁).trans h₂

variable {M} in
/-- The map of `Γ`-objects induced by a homomorphism `φ` of monoids acts on arrows by applying
`φ` to every entry of a tuple. -/
theorem homEquiv_app (φ : M →+ N) (m : ℕ)
    (x y : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj)
    (u : (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x y).Obj) :
    homEquiv N m _ _
        (objMap (homSpaceMap ((deloopGamma.map (AddCommMonCat.ofHom φ)).app m) x y) u) =
      φ ∘ homEquiv M m x y u := by
  have h₁ := discreteSpace.homObjEquiv_homSpaceMap
    (N := nerve (SingleObj (Multiplicative (Fin m → M))))
    (M := nerve (SingleObj (Multiplicative (Fin m → N)))) x y
    (nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M)) (Multiplicative (Fin m → N))
      (AddMonoidHom.toMultiplicative (φ.compLeft (Fin m))))) u
  have h₂ := homEquiv_map_nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M))
    (Multiplicative (Fin m → N)) (AddMonoidHom.toMultiplicative (φ.compLeft (Fin m))))
    (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin m → M)))) x y u)
  exact (congrArg nerve.homEquiv h₁).trans h₂

end deloopGamma

end HigherCat
