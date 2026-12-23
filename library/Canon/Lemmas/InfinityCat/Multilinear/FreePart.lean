import Canon.Lemmas.InfinityCat.Multilinear.Free

/-!
# Free maps in some of the variables

If a map `r` to the product of a family is free, then the multilinear maps in these and further
variables are, by restriction along `r`, the maps that are multilinear in the further ones.

See more: Lurie, *Higher algebra*, Remark 4.8.1.8.

## Main results

* `InfinityCat.IsFreeMultilinear.restrictsToEquivalence_whiskerRight`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A E : SSet.{u}} {X : ι → SSet.{u}}
  {W : κ → SSet.{u}} [Quasicategory E]

/-- **A free map in one group of variables.** -/
theorem IsFreeMultilinear.restrictsToEquivalence_whiskerRight [∀ i, Quasicategory (X i)]
    [∀ i, Quasicategory (W i)] {r : A ⟶ piSSet X} (hr : IsFreeMultilinear.{w} r)
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    RestrictsToEquivalence (r ▷ piSSet W) (biMultilinearMaps.{w} X W E)
      {G | ∀ a : A _⦋0⦌,
        PreservesColimitsSeparately.{w} (lift (SSet.const a) (𝟙 _) ≫ homOfVertex G)} := by
  obtain ⟨⟨e', he'⟩⟩ := nonempty_biMultilinearIso X W E hE
  obtain ⟨⟨e, he⟩⟩ := nonempty_curryIso (C := A) (D := piSSet W) (E := E)
    (P := {G | ∀ a : A _⦋0⦌,
        PreservesColimitsSeparately.{w} (lift (SSet.const a) (𝟙 _) ≫ homOfVertex G)})
    (Q := multilinearMaps.{w} W E) (R := Set.univ) fun G => by
    simp only [← evalAt_curry_eq, Set.mem_univ, and_true]
    exact ⟨fun h => ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ h), Subcomplex.lift_ι _ _⟩,
      fun ⟨g, hg⟩ a => hg ▸ (vertex_mem_fullSubcomplex_iff _).1 (g.app _ a).2⟩
  have h₁ := hr (fullSubcomplex _ (multilinearMaps.{w} W E) : SSet.{u})
    (hasColimitsOfShape_multilinearMaps hE)
  have h₂ : IsIso (fullSubcomplex ((ihom A).obj (fullSubcomplex _ (multilinearMaps.{w} W E) :
      SSet.{u})) Set.univ).ι := by
    rw [show fullSubcomplex ((ihom A).obj (fullSubcomplex _ (multilinearMaps.{w} W E) :
      SSet.{u})) Set.univ = ⊤ from top_le_iff.1 fun _ _ _ _ => Set.mem_univ _]
    infer_instance
  refine ⟨e'.hom ≫ restrictionOn r _ ≫ inv (fullSubcomplex _ Set.univ).ι ≫ e.inv, ?_,
    (isEquivalence_of_isIso e'.hom).comp (h₁.comp (isEquivalence_of_isIso _))⟩
  have hc : Mono (curryFunctors A (piSSet W) E) :=
    inferInstanceAs (Mono (curryFunctorsIso A (piSSet W) E).hom)
  rw [← cancel_mono (curryFunctors A (piSSet W) E)]
  simp only [Category.assoc]
  rw [← he, e.inv_hom_id_assoc, IsIso.inv_hom_id_assoc, restrictionOn, Category.assoc,
    ← NatTrans.naturality, reassoc_of% he']
  refine congrArg (_ ≫ ·) ?_
  have hp := curryFunctors_pre_map_pre_uncurryFunctors (E := E) r (𝟙 (piSSet W))
  rw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    MonoidalCategory.tensorHom_id] at hp
  rw [← hp, Category.assoc, Category.assoc]
  exact congrArg (fun k => curryFunctors _ _ E ≫ (pre r).app _ ≫ k)
    ((curryFunctorsIso A (piSSet W) E).inv_hom_id).symm |>.trans (by rfl)

end InfinityCat

end
