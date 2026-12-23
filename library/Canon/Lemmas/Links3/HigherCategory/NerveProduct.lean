import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete

/-!
# Nerves of products of categories

## Main results

* `Published3.isEquivalence_lift_nerveMap`: functors that together are an equivalence to a product
  of categories give maps of nerves that together are an equivalence.
-/

universe v u

open CategoryTheory Limits InfinityCat HigherCat

namespace Published3

/-- Functors that together are an equivalence to a product of categories give maps of nerves that
together are an equivalence to the product of the nerves. -/
theorem isEquivalence_lift_nerveMap {ι : Type} {A : Type u} [Category.{v} A] {H : ι → Type u}
    [∀ i, Category.{v} (H i)] (F : ∀ i, A ⥤ H i) (hF : (Functor.pi' F).IsEquivalence) :
    InfinityCat.IsEquivalence (Pi.lift fun i => nerveMap (F i)) := by
  have e : Pi.lift (fun i => nerveMap (F i)) = nerveMap (Functor.pi' F) ≫
      ((nervePiIsLimit H).conePointUniqueUpToIso (limit.isLimit _)).hom := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    rw [Pi.lift_π, Category.assoc]
    erw [IsLimit.conePointUniqueUpToIso_hom_comp]
    rfl
  rw [e]
  exact (CoherentNerve.isEquivalence_nerveMap (Functor.pi' F).asEquivalence).comp
    (isEquivalence_of_isIso _)

end Published3
