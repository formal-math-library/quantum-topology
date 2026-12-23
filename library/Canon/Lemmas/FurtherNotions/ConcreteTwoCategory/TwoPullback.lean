/-
Concrete 2-categories have 2-pullbacks along isofibrations.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Concrete 2-categories have 2-pullbacks along isofibrations

In the 2-category of a `ConcreteTwoCategory` two morphisms, the second an isofibration, have a
2-pullback, and its category is the strict fibre product of the two functors.

* `FieldTheoryResults.ConcreteTwoCategory.isTwoPullback`: the universal property for morphisms and for
  2-morphisms.
-/

universe u v

open CategoryTheory

namespace FieldTheoryResults.ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}} {A B C : K.Obj}

/-- **A concrete 2-category has 2-pullbacks along isofibrations**, the strict fibre products of
the underlying categories: two morphisms with one composite come from exactly one morphism into
the fibre product, and two 2-morphisms with one composite from exactly one 2-morphism. -/
theorem isTwoPullback (f : A ⟶ B) (g : C ⟶ B) [IsIsofibration g.toFunctor] :
    IsPullback (fst f g) (snd f g) f g ∧
      ∀ {X : K.Obj} (j k : X ⟶ pullback f g)
        (α : j.toFunctor ⋙ (fst f g).toFunctor ⟶ k.toFunctor ⋙ (fst f g).toFunctor)
        (β : j.toFunctor ⋙ (snd f g).toFunctor ⟶ k.toFunctor ⋙ (snd f g).toFunctor),
        K.IsTwoCell (j ≫ fst f g).str (k ≫ fst f g).str α →
        K.IsTwoCell (j ≫ snd f g).str (k ≫ snd f g).str β →
        Functor.whiskerRight α f.toFunctor ≫
            k.toFunctor.whiskerLeft (eqToHom (congrArg Hom.toFunctor (pullback_square f g))) =
          j.toFunctor.whiskerLeft (eqToHom (congrArg Hom.toFunctor (pullback_square f g))) ≫
            Functor.whiskerRight β g.toFunctor →
        ∃! γ : j.toFunctor ⟶ k.toFunctor, K.IsTwoCell j.str k.str γ ∧
          Functor.whiskerRight γ (fst f g).toFunctor = α ∧
            Functor.whiskerRight γ (snd f g).toFunctor = β := by
  refine ⟨.mk' (pullback_square f g) (fun _ _ _ => pullback_hom_ext) fun _ p q w =>
    ⟨lift p q w, lift_fst p q w, lift_snd p q w⟩, fun {X} j k α β hα hβ w => ?_⟩
  have hw (x : X.carrier) : f.toFunctor.map (α.app x) ≫ eqToHom (k.toFunctor.obj x).eq =
      eqToHom (j.toFunctor.obj x).eq ≫ g.toFunctor.map (β.app x) := by
    have h := NatTrans.congr_app w x
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      eqToHom_app] at h
    exact h
  have ext {γ δ : j.toFunctor ⟶ k.toFunctor}
      (h₁ : Functor.whiskerRight γ (fst f g).toFunctor =
        Functor.whiskerRight δ (fst f g).toFunctor)
      (h₂ : Functor.whiskerRight γ (snd f g).toFunctor =
        Functor.whiskerRight δ (snd f g).toFunctor) : γ = δ :=
    NatTrans.ext (funext fun x => StrictPullback.hom_ext (NatTrans.congr_app h₁ x)
      (NatTrans.congr_app h₂ x))
  refine ⟨{ app x := ⟨α.app x, β.app x, hw x⟩
            naturality _ _ u := StrictPullback.hom_ext (α.naturality u) (β.naturality u) },
    ⟨K.twoCell_ext hα hβ, rfl, rfl⟩, fun δ hδ => ext hδ.2.1 hδ.2.2⟩

end FieldTheoryResults.ConcreteTwoCategory
