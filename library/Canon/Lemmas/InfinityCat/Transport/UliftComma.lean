import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.Transport.UliftColimit

/-!
# Comma objects in a larger universe

The comma object of two lifted maps is the lift of their comma object, over the product of their
sources.

## Main definitions

* `InfinityCat.uliftCommaMap`: the comparison map.

## Main results

* `InfinityCat.isIso_uliftCommaMap`: it is an isomorphism.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B E F T : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

lemma exists_uliftCommaMap :
    ∃ Φ : uliftFunctor.{v}.obj (comma p q) ⟶
        comma (uliftFunctor.{v}.map p) (uliftFunctor.{v}.map q),
      commaCylinder Φ = uliftCylinder.{v} (commaCylinder (𝟙 (comma p q))) ∧
        Φ ≫ comma.toProd _ _ = uliftFunctor.{v}.map (comma.toProd p q) ≫
          (Ulift.tensorIso E F).hom := by
  refine exists_commaCylinder_eq _ _ ?_ ?_
  · rw [ι₀_uliftCylinder, ι₀_commaCylinder, Category.id_comp, Functor.map_comp, Functor.map_comp,
      Category.assoc]
    rfl
  · rw [ι₁_uliftCylinder, ι₁_commaCylinder, Category.id_comp, Functor.map_comp, Functor.map_comp,
      Category.assoc]
    rfl

/-- The comparison of the lift of a comma object with the comma object of the lifts. -/
noncomputable def uliftCommaMap :
    uliftFunctor.{v}.obj (comma p q) ⟶
      comma (uliftFunctor.{v}.map p) (uliftFunctor.{v}.map q) :=
  (exists_uliftCommaMap p q).choose

@[reassoc]
lemma uliftCommaMap_toProd :
    uliftCommaMap.{v} p q ≫ comma.toProd _ _ =
      uliftFunctor.{v}.map (comma.toProd p q) ≫ (Ulift.tensorIso E F).hom :=
  (exists_uliftCommaMap p q).choose_spec.2

lemma commaCylinder_map_uliftCommaMap (f : T ⟶ comma p q) :
    commaCylinder (uliftFunctor.{v}.map f ≫ uliftCommaMap p q) =
      uliftCylinder.{v} (commaCylinder f) := by
  conv_rhs => rw [← Category.comp_id f, commaCylinder_comp]
  rw [commaCylinder_comp, uliftCommaMap, (exists_uliftCommaMap p q).choose_spec.1]
  rfl

/-- Maps out of a lift to the comma object of the lifts are the lifts of maps to the comma
object. -/
lemma bijective_map_comp_uliftCommaMap :
    Function.Bijective fun f : T ⟶ comma p q ↦ uliftFunctor.{v}.map f ≫ uliftCommaMap p q := by
  constructor
  · intro f g h
    refine comma_hom_ext ?_ ?_
    · have := congrArg commaCylinder h
      simp only [commaCylinder_map_uliftCommaMap] at this
      exact Ulift.fullyFaithful.map_injective ((cancel_epi (uliftCylinderIso T).inv).1 this)
    · refine Ulift.fullyFaithful.{v}.map_injective ((cancel_mono (Ulift.tensorIso E F).hom).1 ?_)
      have := congrArg (· ≫ comma.toProd _ _) h
      simpa only [Category.assoc, uliftCommaMap_toProd, Functor.map_comp] using this
  · intro g
    obtain ⟨h, hh⟩ := exists_uliftCylinder_eq (commaCylinder g)
    obtain ⟨e, he⟩ := Ulift.fullyFaithful.{v}.map_surjective
      (g ≫ comma.toProd _ _ ≫ (Ulift.tensorIso E F).inv)
    have he' : uliftFunctor.{v}.map e ≫ (Ulift.tensorIso E F).hom = g ≫ comma.toProd _ _ := by
      rw [he]; simp
    obtain ⟨f, hf, hf'⟩ := exists_commaCylinder_eq (p := p) (q := q) e h
      (Ulift.fullyFaithful.map_injective (by
        rw [← ι₀_uliftCylinder, hh, ι₀_commaCylinder, ← reassoc_of% he', Functor.map_comp,
          Functor.map_comp]
        rfl))
      (Ulift.fullyFaithful.map_injective (by
        rw [← ι₁_uliftCylinder, hh, ι₁_commaCylinder, ← reassoc_of% he', Functor.map_comp,
          Functor.map_comp]
        rfl))
    refine ⟨f, comma_hom_ext ?_ ?_⟩
    · rw [commaCylinder_map_uliftCommaMap, hf, hh]
    · rw [Category.assoc, uliftCommaMap_toProd, ← Category.assoc, ← Functor.map_comp, hf', he']

/-- The comma object of two lifted maps is the lift of their comma object. -/
instance isIso_uliftCommaMap : IsIso (uliftCommaMap.{v} p q) := by
  have : ∀ n, IsIso ((uliftCommaMap.{v} p q).app n) := fun n ↦ by
    rw [isIso_iff_bijective]
    obtain ⟨hi, hs⟩ := bijective_map_comp_uliftCommaMap.{v} (T := stdSimplex.obj n.unop) p q
    have key : ∀ s : (comma p q).obj n,
        yonedaEquiv ((Ulift.simplexIso.{v} n.unop).inv ≫
          uliftFunctor.{v}.map (yonedaEquiv.symm s) ≫ uliftCommaMap p q) =
            (uliftCommaMap.{v} p q).app n ⟨s⟩ := fun s ↦ by
      rw [← Category.assoc, yonedaEquiv_comp, Ulift.yonedaEquiv_simplexIso_inv_map,
        Equiv.apply_symm_apply]
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      rw [← key, ← key] at hab
      exact congrArg ULift.up (yonedaEquiv.symm.injective
        (hi ((cancel_epi _).1 (yonedaEquiv.injective hab))))
    · intro z
      obtain ⟨f, hf⟩ := hs ((Ulift.simplexIso.{v} n.unop).hom ≫ yonedaEquiv.symm z)
      refine ⟨⟨yonedaEquiv f⟩, ?_⟩
      simp only at hf
      rw [← key, Equiv.symm_apply_apply, hf, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  exact NatIso.isIso_of_isIso_app _

end InfinityCat
