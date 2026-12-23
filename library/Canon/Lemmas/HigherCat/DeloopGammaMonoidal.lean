import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.HigherCat.MonoidNerve

/-!
# The `Γ`-object of a commutative monoid with one object is symmetric monoidal

The value at `⟨m⟩` of the `Γ`-object of a commutative monoid `M`, regarded as a category with
one object, is the nerve of the category with one object on the `m`-tuples, hence a 1-fold
Segal space. A string of composable arrows of that category is a string of `m`-tuples, which is
the same as `m` strings of elements of `M`: the Segal maps are bijections of discrete spaces. So
this `Γ`-object is a symmetric monoidal 1-fold Segal space.

## Main results

* `HigherCat.bijective_mapComposableArrows_segalMorphism`: a string of composable `m`-tuples is
  determined by its `m` strings of entries, which are arbitrary.
* `HigherCat.isSymmetricMonoidal_deloopGamma`: the `Γ`-object of a commutative monoid regarded
  as a category with one object is a symmetric monoidal 1-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- Two functors into a category with one object are equal as soon as they agree on arrows. -/
theorem functor_singleObj_ext {C : Type*} [Category C] {X : Type*} [Monoid X]
    {F G : C ⥤ SingleObj X} (h : ∀ {i j : C} (f : i ⟶ j), F.map f = G.map f) : F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (h f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (M : Type u) [AddCommMonoid M]

/-- The functor between categories with one object induced by the Segal morphism `γ_β`: it
sends an `m`-tuple, as an arrow, to its entry at `β`. -/
abbrev segalEntry (m : ℕ) (β : Fin m) :
    SingleObj (Multiplicative (Fin m → M)) ⥤ SingleObj (Multiplicative (Fin 1 → M)) :=
  SingleObj.mapHom _ _ (gammaPushHom (SegalGamma.segalMorphism m β).hom.toFun)

/-- The functor of the Segal morphism `γ_β` sends an `m`-tuple to its entry at `β`. -/
theorem segalEntry_map (m : ℕ) (β : Fin m) {x y : SingleObj (Multiplicative (Fin m → M))}
    (a : x ⟶ y) (j : Fin 1) :
    Multiplicative.toAdd ((segalEntry M m β).map a) j =
      Multiplicative.toAdd (α := Fin m → M) a β :=
  gammaPush_segalMorphism m β _ j

/-- The Segal maps of the `Γ`-object of a commutative monoid regarded as a category with one
object are bijective on the strings of composable arrows of every length: a string of
`m`-tuples is the same as `m` strings of elements, its entries. -/
theorem bijective_mapComposableArrows_segalMorphism (m l : ℕ) :
    Function.Bijective fun (c : ComposableArrows (SingleObj (Multiplicative (Fin m → M))) l)
      (β : Fin m) => ((segalEntry M m β).mapComposableArrows l).obj c := by
  constructor
  · intro c c' h
    refine functor_singleObj_ext fun {i j} f => ?_
    refine Multiplicative.toAdd.injective (funext fun β => ?_)
    have h₁ : (segalEntry M m β).map (c.map f) = (segalEntry M m β).map (c'.map f) :=
      congrArg (fun e : Fin m → ComposableArrows (SingleObj (Multiplicative (Fin 1 → M))) l =>
        (e β).map f) h
    exact (segalEntry_map M m β (c.map f) 0).symm.trans
      ((congrArg (fun a => Multiplicative.toAdd (α := Fin 1 → M) a 0) h₁).trans
        (segalEntry_map M m β (c'.map f) 0))
  · intro d
    refine ⟨{ obj := fun _ => SingleObj.star _
              map := fun {i j} f => Multiplicative.ofAdd fun β =>
                Multiplicative.toAdd (α := Fin 1 → M) ((d β).map f) 0
              map_id := fun i => ?_
              map_comp := fun {i j k} f g => ?_ }, ?_⟩
    · refine Multiplicative.toAdd.injective (funext fun β => ?_)
      exact congrArg (fun a => Multiplicative.toAdd (α := Fin 1 → M) a 0) ((d β).map_id i)
    · refine Multiplicative.toAdd.injective (funext fun β => ?_)
      exact congrArg (fun a => Multiplicative.toAdd (α := Fin 1 → M) a 0) ((d β).map_comp f g)
    · funext β
      refine functor_singleObj_ext fun {i j} f => ?_
      refine Multiplicative.toAdd.injective (funext fun j => ?_)
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact segalEntry_map M m β _ 0

/-- The `Γ`-object of a commutative monoid regarded as a category with one object is a
symmetric monoidal 1-fold Segal space: its values are nerves of categories, and a string of
composable `m`-tuples is determined by its `m` strings of entries, which are arbitrary. -/
theorem isSymmetricMonoidal_deloopGamma :
    IsSymmetricMonoidal (deloopGamma.obj (AddCommMonCat.of M)) :=
  ⟨fun m => isNFoldSegal_ofSimplicial_nerve (SingleObj (Multiplicative (Fin m → M))),
    fun m k => (isWeakEquivalence_pi_lift_discrete_map_iff
      (fun (β : Fin m)
          (c : ComposableArrows (SingleObj (Multiplicative (Fin m → M))) (k.unop 0).len) =>
        ((segalEntry M m β).mapComposableArrows (k.unop 0).len).obj c)).2
      (bijective_mapComposableArrows_segalMorphism M m (k.unop 0).len)⟩

end HigherCat
