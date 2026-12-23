import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearFunctors.Cylinder

/-!
# Families of coCartesian arrows and base change

Let `P : E ⟶ T` be the base change of a coCartesian fibration `p : X ⟶ S` along `h : T ⟶ S`.  The
coCartesian arrows of `E` over a family of arrows of `T` are the coCartesian arrows of `X` over the
images of these arrows.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_iso_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed (curry_eq_iff curry_natural_left curry_natural_right curry_uncurry uncurry
  uncurry_natural_left uncurry_natural_right)

namespace InfinityCat.coCartesianArrowsOver

variable {X S E T W : SSet.{u}} {p : X ⟶ S} {P : E ⟶ T} {a : E ⟶ X} {h : T ⟶ S}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj T} {g' : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

/-- The coCartesian arrows of a base change are those over the images of the arrows. -/
theorem exists_iso_of_isPullback (hp : IsCoCartesianFibration p) (sq : IsPullback a P p h)
    (hg : g ≫ (ihom (Δ[1] : SSet.{u})).map h = g') :
    ∃ e : coCartesianArrowsOver P g ≅ coCartesianArrowsOver p g', e.hom ≫ proj p g' = proj P g ∧
      e.hom ≫ arrow p g' = arrow P g ≫ (ihom (Δ[1] : SSet.{u})).map a := by
  subst hg
  obtain ⟨σ, hσ, hσa⟩ := exists_lift (p := p) (g := g ≫ (ihom (Δ[1] : SSet.{u})).map h)
    (proj P g) (uncurry (arrow P g ≫ (ihom (Δ[1] : SSet.{u})).map a)) (by
      rw [← uncurry_natural_right, Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp,
        ← Category.assoc, arrow_map, Category.assoc]) fun x => by
      rw [← ihomEdge_app, NatTrans.comp_app_apply, ihomEdge_ihomMap]
      exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq _).2
        (isCoCartesianEdge_arrow x)
  rw [curry_uncurry] at hσa
  let l : Δ[1] ⊗ coCartesianArrowsOver p (g ≫ (ihom (Δ[1] : SSet.{u})).map h) ⟶ E :=
    sq.lift (uncurry (arrow p _)) (uncurry (proj p _ ≫ g)) (by
      rw [← uncurry_natural_right, arrow_map, ← uncurry_natural_right, Category.assoc])
  obtain ⟨τ, hτ, hτa⟩ := exists_lift (p := P) (g := g) (proj p _) l (sq.lift_snd _ _ _) fun x => by
    refine .of_isPullback sq ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst, ← ihomEdge_app]
    exact isCoCartesianEdge_arrow x
  refine ⟨⟨σ, τ, hom_ext ?_ (congrArg uncurry ?_), hom_ext ?_ (congrArg uncurry ?_)⟩, hσ, hσa⟩
  · rw [Category.assoc, hτ, hσ, Category.id_comp]
  · rw [Category.assoc, hτa, Category.id_comp, ← curry_natural_left, curry_eq_iff]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, ← uncurry_natural_left, hσa, uncurry_natural_right]
    · rw [Category.assoc, sq.lift_snd, ← uncurry_natural_left, ← Category.assoc, hσ, ← arrow_map,
        uncurry_natural_right]
  · rw [Category.assoc, hσ, hτ, Category.id_comp]
  · rw [Category.assoc, hσa, ← Category.assoc, hτa, ← curry_natural_right, sq.lift_fst,
      curry_uncurry, Category.id_comp]

end InfinityCat.coCartesianArrowsOver
