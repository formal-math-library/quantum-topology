import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Mathlib.CategoryTheory.SingleObj

/-!
# Γ-categories of a commutative monoid

A commutative monoid `M` gives two functors from Segal's category `Γ` to categories. The value of
the first at `⟨m⟩` is the set of `m`-tuples of elements of `M`, with only identity morphisms; the
value of the second is the category with one object whose endomorphisms are these tuples. In both
the Segal functors are equivalences, and the tensor product is the addition of `M`: on objects in
the first, on morphisms in the second.

## Main definitions

* `Published3.discreteGamma M`, `Published3.loopGamma M`: the two functors.
-/

universe u

namespace Published3

open CategoryTheory HigherCat

variable (M : Type u) [AddCommMonoid M]

/-- The functor from Segal's category to categories whose value at `⟨m⟩` is the set of `m`-tuples of
elements of a commutative monoid `M`, with only identity morphisms. -/
def discreteGamma : SegalGamma ⥤ Cat.{u, u} :=
  gammaSet.obj (AddCommMonCat.of M) ⋙ typeToCat

variable {M} in
/-- Pushing tuples forward along a map of pointed sets is additive. -/
def gammaPushHom {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) : (Fin m → M) →+ (Fin k → M) where
  toFun := gammaPush f.hom.toFun
  map_zero' := by
    funext j
    simp [gammaPush]
  map_add' a b := by
    funext j
    simp [gammaPush, Finset.sum_add_distrib, ite_add_zero]

/-- The functor from Segal's category to monoids whose value at `⟨m⟩` is the monoid of `m`-tuples of
elements of a commutative monoid `M`. -/
def tupleMon : SegalGamma ⥤ MonCat.{u} where
  obj m := MonCat.of (Multiplicative (Fin m → M))
  map f := MonCat.ofHom (gammaPushHom f).toMultiplicative
  map_id _ := MonCat.hom_ext (MonoidHom.ext fun a => gammaPush_id (M := M) a.toAdd)
  map_comp f g := MonCat.hom_ext (MonoidHom.ext fun a =>
    (gammaPush_comp (M := M) f.hom.toFun g.hom.toFun g.hom.map_point a.toAdd).symm)

/-- The functor from Segal's category to categories whose value at `⟨m⟩` is the category with one
object whose endomorphisms are the `m`-tuples of elements of a commutative monoid `M`. -/
def loopGamma : SegalGamma ⥤ Cat.{u, 0} :=
  tupleMon M ⋙ MonCat.toCat

/-- The Segal functors of the tuples are equivalences. -/
theorem segalDiagram_discreteGamma : SegalDiagram (discreteGamma M) := by
  intro m
  have h : ∀ (x : Discrete (Fin m → M)) (i : Fin m),
      (gammaSegal (discreteGamma M) m).obj x i = Discrete.mk fun _ => x.as i := fun x i =>
    Discrete.ext (funext fun j => gammaPush_segalMorphism m i x.as j)
  constructor
  · exact ⟨fun {x y f g} _ => Subsingleton.elim (α := Discrete.mk x.as ⟶ Discrete.mk y.as) f g⟩
  · refine ⟨fun {x y} f => ⟨eqToHom (Discrete.ext (funext fun i => ?_)), funext fun i => ?_⟩⟩
    · exact congrFun (Discrete.eq_of_hom (eqToHom (h x i).symm ≫ f i ≫ eqToHom (h y i))) 0
    · exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
  · refine ⟨fun y => ⟨Discrete.mk fun i => (y i).as 0, ⟨eqToIso (funext fun i => ?_)⟩⟩⟩
    exact (h _ i).trans (Discrete.ext (funext fun j => congrArg (y i).as (Subsingleton.elim _ _)))

/-- The Segal functors of the one-object categories of tuples are equivalences. -/
theorem segalDiagram_loopGamma : SegalDiagram (loopGamma M) := by
  intro m
  have h : ∀ (a : Fin m → M) (i : Fin m) (j : Fin 1),
      gammaPushHom (SegalGamma.segalMorphism m i) a j = a i := fun a i j =>
    gammaPush_segalMorphism m i a j
  constructor
  · exact ⟨fun {x y} (f g : Fin m → M) e => funext fun i =>
      (h f i 0).symm.trans ((congrFun (congrFun e i) 0).trans (h g i 0))⟩
  · exact ⟨fun {x y} (f : Fin m → Fin 1 → M) => ⟨fun i => f i 0, funext fun i => funext fun j =>
      (h (fun i => f i 0) i j).trans (congrArg (f i) (Subsingleton.elim _ _))⟩⟩
  · exact ⟨fun y => ⟨SingleObj.star (Fin m → M), ⟨Iso.refl _⟩⟩⟩

variable {M}

/-- Pushing a tuple forward along a map to `⟨1⟩` that sends no element to the base point adds up its
entries. -/
theorem gammaPush_eq_sum {m : ℕ} (f : Fin (m + 1) → Fin 2) (hf : ∀ i : Fin m, f i.succ = 1)
    (a : Fin m → M) (j : Fin 1) : gammaPush f a j = ∑ i, a i := by
  refine Finset.sum_congr rfl fun i _ => if_pos ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact hf i

/-- The tensor product of tuples of length one is the addition. -/
theorem tensorFunctor_obj_discreteGamma (a b : M) :
    (segalDiagram_discreteGamma M).tensorFunctor.obj
      (Discrete.mk fun _ : Fin 1 => a, Discrete.mk fun _ : Fin 1 => b) =
        Discrete.mk fun _ : Fin 1 => a + b := by
  have h : (SegalDiagram.pair (discreteGamma M)).obj (Discrete.mk ![a, b]) =
      (Discrete.mk fun _ : Fin 1 => a, Discrete.mk fun _ : Fin 1 => b) :=
    Prod.ext (Discrete.ext (funext fun j => gammaPush_segalMorphism 2 0 ![a, b] j))
      (Discrete.ext (funext fun j => gammaPush_segalMorphism 2 1 ![a, b] j))
  have e := Discrete.eq_of_hom
    ((segalDiagram_discreteGamma M).pairIso.hom.app (Discrete.mk ![a, b]))
  refine (congrArg _ h.symm).trans ((Discrete.ext e).trans (Discrete.ext (funext fun j => ?_)))
  exact (gammaPush_eq_sum _ (by decide) ![a, b] j).trans (Fin.sum_univ_two _)

/-- The tensor product of endomorphisms of the object is the addition. -/
theorem tensorFunctor_map_loopGamma {x y : gammaLevel (loopGamma M) 1 × gammaLevel (loopGamma M) 1}
    (a b : Fin 1 → M) :
    (segalDiagram_loopGamma M).tensorFunctor.map (X := x) (Y := y) (a, b) = a + b := by
  let P := loopGamma M
  let W : gammaLevel P 2 := SingleObj.star (Multiplicative (Fin 2 → M))
  let θ : W ⟶ W := (![a 0, b 0] : Fin 2 → M)
  let i := (segalDiagram_loopGamma M).pairIso
  have h : (SegalDiagram.pair P).map θ = (a, b) := Prod.ext
    (funext fun j => (gammaPush_segalMorphism 2 0 ![a 0, b 0] j).trans
      (congrArg a (Subsingleton.elim _ _)))
    (funext fun j => (gammaPush_segalMorphism 2 1 ![a 0, b 0] j).trans
      (congrArg b (Subsingleton.elim _ _)))
  have h' : (gammaPr P gammaFold).map θ = a + b :=
    funext fun j => (gammaPush_eq_sum _ (by decide) ![a 0, b 0] j).trans
      ((Fin.sum_univ_two _).trans (congrArg (a + b) (Subsingleton.elim 0 j)))
  have key : ∀ c d : Multiplicative (Fin 1 → M), d * c = 1 → ∀ x : Multiplicative (Fin 1 → M),
      d * x * c = x := fun c d hcd x => by rw [mul_right_comm, hcd, one_mul]
  refine (congrArg _ h.symm).trans ((NatIso.naturality_2 i θ).symm.trans ?_)
  rw [h']
  exact key _ _ (i.hom_inv_id_app W) _

end Published3
