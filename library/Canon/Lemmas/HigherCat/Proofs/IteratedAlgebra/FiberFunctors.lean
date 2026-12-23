import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionInclusion
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionPairs

/-!
# The sections of a constant family over an object

Let `π : D ⥤ O` be a functor.  The sections along `π` of the constant family with value `X` over an
object `o` are the functors to `X` from the fibre category of `π` at `o`.

## Main definitions and results

* `SatakeTheory.SectionFamily.fiberFunctors`: the isomorphism.
* `SatakeTheory.SectionFamily.fibreMap_lift_fiberFunctors`: the functors that are given by values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (curry uncurry)

noncomputable section

namespace SatakeTheory.SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {X K L : SSet.{u}} {π : D ⥤ O} {o : O}

/-- The values of a composite. -/
theorem whiskerLeft_fiberValues {E : SSet.{u}} {p : E ⟶ nerve D} (c : L ⟶ K)
    (f : K ⟶ sectionFamily (nerveMap π) p) (hf : f ≫ proj _ _ = SSet.const (nerveEquiv.symm o))
    (hf' : (c ≫ f) ≫ proj _ _ = SSet.const (nerveEquiv.symm o)) :
    nerve (π.Fiber o) ◁ c ≫ fiberValues f hf = fiberValues (c ≫ f) hf' :=
  rfl

/-- The functors from the fibre category that the sections of a constant family over an object
are. -/
def fiberFunctors (X : SSet.{u}) (π : D ⥤ O) (o : O) :
    (fibre (proj (nerveMap π) (snd X (nerve D))) (nerveEquiv.symm o) : SSet.{u}) ≅
      (ihom (nerve (π.Fiber o))).obj X where
  hom := curry (fiberValues (fibre (proj (nerveMap π) (snd X (nerve D))) (nerveEquiv.symm o)).ι
    (fibre_ι_comp _ _) ≫ fst _ _)
  inv := Subcomplex.lift (ofFiber (p := snd X (nerve D)) (CartesianMonoidalCategory.lift
    (uncurry (𝟙 _)) (fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion)) (lift_snd _ _))
      (range_le_fibre _ _ _ rfl)
  hom_inv_id := by
    refine (cancel_mono (fibre _ _).ι).1 (eq_of_fiberValues_eq rfl
      ((congrArg (· ≫ proj _ _) (Category.id_comp _)).trans (fibre_ι_comp _ _)) ?_)
    refine (fiberValues_comp_ofFiber _ (lift_snd _ _) _).trans ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← MonoidalClosed.uncurry_natural_left, Category.comp_id,
        MonoidalClosed.uncurry_curry]
      rfl
    · rw [Category.assoc, lift_snd, whiskerLeft_fst_assoc]
      exact (fiberValues_comp _ _).symm
  inv_hom_id := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact (congrArg (· ≫ fst _ _) (fiberValues_ofFiber _ (lift_snd _ _))).trans (lift_fst _ _)

variable {σ : K ⟶ nerve O}

/-- The functors from the fibre category that are given by values. -/
theorem fibreMap_lift_fiberFunctors (g : (matchedPairs σ (nerveMap π) : SSet.{u}) ⟶ X) :
    fibreMap (lift (CartesianMonoidalCategory.lift g ((matchedPairs _ _).ι ≫ snd _ _))
      (lift_snd _ _)) (lift_proj _ _) (nerveEquiv.symm o) ≫ (fiberFunctors X π o).hom =
        curry (fiberPairs (𝟙 _) ≫ g) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, fiberFunctors, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  have h := mem_matchedPairs.1 ((fiberPairs (𝟙 (fibre σ (nerveEquiv.symm o) : SSet.{u}))).app d z).2
  exact congrArg Prod.fst (eval_lift (CartesianMonoidalCategory.lift g ((matchedPairs _ _).ι ≫
    snd _ _)) (lift_snd _ _) z.2.1 ((nerveMap Functor.Fiber.fiberInclusion).app d z.1) h.symm h)

end SatakeTheory.SectionFamily

end
