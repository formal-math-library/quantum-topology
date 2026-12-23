import Canon.Lemmas.CategoryTheory.LinearEndofunctors
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Conjugation of linear endofunctors by an equivalence

An equivalence `e` from `M` to `N` turns every endofunctor `F` of `N` into the endofunctor
`e⁻¹ ∘ F ∘ e` of `M`.  For linear endofunctors this is a monoidal functor: it respects the
composition.

## Main definitions

* `Published2.Links.GraphModule.conjComp`: conjugation respects the composition of functors.
* `Published2.Links.GraphModule.conjEndofunctor`: the monoidal functor.
-/

open CategoryTheory MonoidalCategory

universe w v u v' u'

namespace Published2.Links.GraphModule

attribute [local instance] endofunctorMonoidalCategory

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v'} N] (e : M ≌ N)

/-- The composite of the conjugates of two endofunctors is the conjugate of their composite. -/
def conjComp (F G : N ⥤ N) :
    (e.functor ⋙ F ⋙ e.inverse) ⋙ (e.functor ⋙ G ⋙ e.inverse) ≅ e.functor ⋙ (F ⋙ G) ⋙ e.inverse :=
  NatIso.ofComponents
    (fun x => e.inverse.mapIso (G.mapIso (e.counitIso.app (F.obj (e.functor.obj x)))))
    fun f => ((CommSq.mk (e.counit.naturality (F.map (e.functor.map f)))).map (G ⋙ e.inverse)).w

variable {k : Type w} [CommRing k] [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [e.functor.Additive] [e.functor.Linear k]

/-- The *conjugation* of linear endofunctors by an equivalence `e`: the endofunctor `F` goes to
`e⁻¹ ∘ F ∘ e`. -/
def conjEndofunctor : LinearEndofunctor k N ⥤ LinearEndofunctor k M where
  obj F := ⟨e.functor ⋙ F.obj ⋙ e.inverse, inferInstance, inferInstance⟩
  map τ := ObjectProperty.homMk
    (Functor.whiskerLeft e.functor (Functor.whiskerRight τ.hom e.inverse))

/-- The conjugation of linear endofunctors by an equivalence is a monoidal functor. -/
instance : (conjEndofunctor (k := k) e).Monoidal :=
  have comp_map_id {x y : M} {z : N} (f : x ⟶ y) (g : y ⟶ e.inverse.obj z) :
      f ≫ g ≫ e.inverse.map (𝟙 z) = f ≫ g := by simp
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ e.unitIso
      μIso := fun F G => ObjectProperty.isoMk _ (conjComp e F.obj G.obj)
      μIso_hom_natural_left := fun τ G => by
        ext x
        exact ((CommSq.mk (e.counit.naturality (τ.hom.app (e.functor.obj x)))).map
          (G.obj ⋙ e.inverse)).w
      μIso_hom_natural_right := fun F τ => by
        ext x
        exact ((CommSq.mk (τ.hom.naturality (e.counit.app _)).symm).map e.inverse).w
      associativity := fun F G H => by
        ext x
        refine (comp_map_id _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact ((CommSq.mk (e.counit.naturality (G.obj.map (e.counit.app _)))).map
          (H.obj ⋙ e.inverse)).w
      left_unitality := fun F => by
        ext x
        refine Eq.trans ?_ (comp_map_id _ _).symm
        refine Eq.trans ?_ ((F.obj ⋙ e.inverse).map_comp _ _)
        exact ((congrArg (F.obj ⋙ e.inverse).map (e.functor_unit_comp x)).trans
          ((F.obj ⋙ e.inverse).map_id _)).symm
      right_unitality := fun F => by
        ext x
        exact (e.unit_inverse_comp _).symm.trans (comp_map_id _ _).symm }

end Published2.Links.GraphModule
