import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.HigherCat.HoCat

/-!
# The homotopy categories of the `Γ`-object of a commutative monoid with one object

The `Γ`-object `HigherCat.deloopGamma` of a commutative monoid `M` has at `⟨m⟩` the nerve of
the category with one object whose endomorphisms are the `m`-tuples of elements of `M`. The
homotopy category of that value is this category: its morphisms are the `m`-tuples, composed
by the addition, and the functors induced by the morphisms of `Γ` push tuples forward. This
file computes in these homotopy categories.

## Main definitions and results

* `HigherCat.deloopGamma.point M m`: the object of the value at `⟨m⟩`.
* `HigherCat.deloopGamma.arrow M x`: the endomorphism of the object of the value at `⟨1⟩` given
  by the element `x`.
* `HigherCat.deloopGamma.hoTuple`: the tuple of a morphism of the homotopy category of the
  value at `⟨m⟩`; it is additive on composites, takes the class of an arrow to the tuple of
  the arrow, is pushed forward by the functors induced by the morphisms of `Γ`, and
  determines the morphism.
* `HigherCat.deloopGamma.exists_iso_hoTuple_eq`: for a commutative group every tuple is the
  tuple of an isomorphism between any two objects.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

namespace deloopGamma

variable (M : Type u) [AddCommMonoid M]

/-- The object of the value at `⟨m⟩` of the `Γ`-object of a commutative monoid regarded as a
category with one object. -/
noncomputable def point (m : ℕ) : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj :=
  default

/-- The arrow of the `Γ`-object of a commutative monoid `M`, regarded as a category with one
object, that an element of `M` gives: an endomorphism of the object of the value at `⟨1⟩`. -/
noncomputable def arrow (x : M) :
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (point M 1) (point M 1)).Obj :=
  (homEquiv M 1 _ _).symm fun _ => x

/-- The tuple of the arrow of an element has that element as its entry. -/
theorem homEquiv_arrow (x : M) : homEquiv M 1 _ _ (arrow M x) = fun _ => x :=
  Equiv.apply_symm_apply _ _

variable {M}

/-- The tuple of a morphism of the homotopy category of the value at `⟨m⟩` of the `Γ`-object
of a commutative monoid regarded as a category with one object: that homotopy category is
the category with one object on the `m`-tuples. -/
noncomputable def hoTuple {m : ℕ} {p q : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj m)}
    (u : p ⟶ q) : Fin m → M :=
  Multiplicative.toAdd (α := Fin m → M)
    ((hoCat.ofNerve (SingleObj (Multiplicative (Fin m → M)))).map u)

/-- The tuple of a composite is the sum of the tuples. -/
theorem hoTuple_comp {m : ℕ} {p q r : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj m)}
    (u : p ⟶ q) (v : q ⟶ r) : hoTuple (u ≫ v) = hoTuple u + hoTuple v :=
  (congrArg (Multiplicative.toAdd (α := Fin m → M))
    ((hoCat.ofNerve (SingleObj (Multiplicative (Fin m → M)))).map_comp u v)).trans
      (add_comm (hoTuple v) (hoTuple u))

/-- The tuple of an identity is zero. -/
theorem hoTuple_id {m : ℕ} (p : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj m)) :
    hoTuple (𝟙 p) = 0 :=
  congrArg (Multiplicative.toAdd (α := Fin m → M))
    ((hoCat.ofNerve (SingleObj (Multiplicative (Fin m → M)))).map_id p)

/-- The tuple of the morphism of an equality of objects is zero. -/
theorem hoTuple_eqToHom {m : ℕ} {p q : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj m)}
    (h : p = q) : hoTuple (eqToHom h) = 0 := by
  subst h
  exact hoTuple_id p

/-- The tuple of the class of an arrow is the tuple of the arrow. -/
theorem hoTuple_homMk {m : ℕ} {x y : ((deloopGamma.obj (AddCommMonCat.of M)).obj m).Obj}
    (a : (((deloopGamma.obj (AddCommMonCat.of M)).obj m).homSpace x y).Obj) :
    hoTuple (hoCat.homMk a) = homEquiv M m x y a := by
  obtain rfl : x = nerveEquiv.symm (SingleObj.star (Multiplicative (Fin m → M))) :=
    Subsingleton.elim _ _
  obtain rfl : y = nerveEquiv.symm (SingleObj.star (Multiplicative (Fin m → M))) :=
    Subsingleton.elim _ _
  exact congrArg (Multiplicative.toAdd (α := Fin m → M)) (hoCat.ofNerve_map_homMk a)

/-- The functor that a morphism `f` of `Γ` induces on homotopy categories pushes the tuples of
morphisms forward along `f`. -/
theorem hoTuple_map {m k : SegalGamma} (f : m ⟶ k)
    {p q : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj m)} (u : p ⟶ q) :
    hoTuple ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of M)).map f)).map u) =
      gammaPush f.hom.toFun (hoTuple u) := by
  have h := Functor.congr_hom (hoCat.map_nerveMap_comp_ofNerve
    (SingleObj.mapHom (Multiplicative (Fin m → M)) (Multiplicative (Fin k → M))
      (gammaPushHom f.hom.toFun))) u
  have h' : (hoCat.ofNerve (SingleObj (Multiplicative (Fin k → M)))).map
      ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of M)).map f)).map u) =
        (SingleObj.mapHom (Multiplicative (Fin m → M)) (Multiplicative (Fin k → M))
          (gammaPushHom f.hom.toFun)).map
            ((hoCat.ofNerve (SingleObj (Multiplicative (Fin m → M)))).map u) := by
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact congrArg (Multiplicative.toAdd (α := Fin k → M)) h'

/-- A morphism of the homotopy category of a value of the `Γ`-object is determined by its
tuple. -/
theorem hoTuple_injective {m : ℕ} {p q : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj m)} :
    Function.Injective (hoTuple (p := p) (q := q)) := fun _ _ h =>
  have := (hoCat.ofNerve_isEquivalence (SingleObj (Multiplicative (Fin m → M)))).1.faithful
  (hoCat.ofNerve (SingleObj (Multiplicative (Fin m → M)))).map_injective
    (Multiplicative.toAdd.injective h)

/-- Every tuple is the tuple of a morphism between any two objects of the homotopy category of
a value of the `Γ`-object. -/
theorem exists_hoTuple_eq {m : ℕ} (p q : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj m))
    (x : Fin m → M) : ∃ u : p ⟶ q, hoTuple u = x := by
  have hfull := (hoCat.ofNerve_isEquivalence (SingleObj (Multiplicative (Fin m → M)))).1.full
  obtain ⟨u, hu⟩ := hfull.map_surjective (X := p) (Y := q) (Multiplicative.ofAdd x)
  exact ⟨u, congrArg (Multiplicative.toAdd (α := Fin m → M)) hu⟩

/-- For a commutative group every tuple is the tuple of an isomorphism between any two objects
of the homotopy category of a value of the `Γ`-object. -/
theorem exists_iso_hoTuple_eq {G : Type u} [AddCommGroup G] {m : ℕ}
    (p q : hoCat ((deloopGamma.obj (AddCommMonCat.of G)).obj m)) (x : Fin m → G) :
    ∃ e : p ≅ q, hoTuple e.hom = x := by
  obtain ⟨u, hu⟩ := exists_hoTuple_eq p q x
  obtain ⟨v, hv⟩ := exists_hoTuple_eq q p (-x)
  refine ⟨⟨u, v, hoTuple_injective ?_, hoTuple_injective ?_⟩, hu⟩
  · rw [hoTuple_comp, hoTuple_id, hu, hv, add_neg_cancel]
  · rw [hoTuple_comp, hoTuple_id, hu, hv, neg_add_cancel]

end deloopGamma

end HigherCat
