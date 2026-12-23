import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.SSet.CompactIso

/-!
# Small fillers make mapping spaces essentially small

A quasicategory with small fillers is isomorphic to its quasicategory of functors out of the
point, whose mapping spaces are those of a small model.  So small fillers give back the
smallness of mapping spaces that is part of presentability.

## Main results

* `InfinityCat.HasSmallFillers.locallySmall`: essentially small mapping spaces.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- The mapping spaces of a quasicategory with small fillers are essentially small. -/
theorem HasSmallFillers.locallySmall [Quasicategory X] (hX : HasSmallFillers.{w} X)
    (a b : X _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (f : Y ⟶ homSpace X a b),
      SSet.IsWeakEquivalence f := by
  let e : (ihom (Δ[0] : SSet.{u})).obj X ≅ X :=
    { hom := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app X
      inv := curry (snd Δ[0] X)
      hom_inv_id := by
        refine uncurry_injective ?_
        rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev,
          ← Category.assoc]
        conv_rhs => rw [← Category.id_comp ((ihom.ev Δ[0]).app X)]
        refine congrArg (· ≫ (ihom.ev Δ[0]).app X) ?_
        exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp)
      inv_hom_id := by
        rw [← Category.assoc, comp_lift, Category.comp_id,
          ← Category.id_comp (curry (snd Δ[0] X)), ← lift_whiskerLeft, Category.assoc,
          whiskerLeft_curry_ihom_ev_app, lift_snd] }
  exact exists_small_isWeakEquivalence_homSpace_of_iso e
    (exists_small_homSpace_functors_of_hasSmallFillers (fun d => by
      obtain ⟨⟨m⟩⟩ := d
      exact Countable.toSmall _) hX) a b

end InfinityCat
