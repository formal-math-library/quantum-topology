import Canon.Lemmas.FurtherTheory.Gray.DualRealisationFunctor

/-!
# The Z-shaped 2-morphisms of realised operations

When the sharps, daggers and folds of Gray operations are those of duals on a Gray category, so are
their Z-shaped and straight 2-morphisms.

## Main results

* `FurtherTheory.GrayComparison.map_zorro`, `FurtherTheory.GrayComparison.map_straight`.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT FurtherTheory.GrayRealisation

namespace FurtherTheory.GrayComparison

variable {k : Type uk} [Field k]

section Cast

variable {O : GrayOperations.{w, v, u, u₀} k False} (R : O.Realisation) {a b : O.Obj}

/-- The image of a 2-morphism does not depend on the expression of its target. -/
theorem e₂_cast_right {f g g' : O.Hom₁ a b} (h : g = g') (X : O.Hom₂ f g) :
    HEq (R.e₂ (cast (congrArg (O.Hom₂ f) h) X)) (R.e₂ X) := by
  subst h; rfl

/-- The image of a 2-morphism does not depend on the expression of its ends. -/
theorem e₂_cast {f f' g g' : O.Hom₁ a b} (h : f = f') (h' : g = g') {X : O.Hom₂ f g}
    {X' : O.Hom₂ f' g'} (hX : HEq X X') : HEq (R.e₂ X) (R.e₂ X') := by
  subst h h'; cases hX; rfl

end Cast

variable {O : GrayDualOperations.{w, v, u, u₀} k False} (R : O.toGrayOperations.Realisation)
  (E : R.G.Duals) (hs : ∀ {a b : O.Obj} (f : O.Hom₁ a b), R.e₁ (O.sharp f) = E.sharp (R.e₁ f))
  (hd : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
    R.e₂ (O.dagger X) = (E.pivotal _ _).dual (R.e₂ X))
  (hf : ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (R.e₂ (O.fold f)) (E.fold (R.e₁ f)))
  {a b : O.Obj} (f : O.Hom₁ a b)

/-- The straight 2-morphism of a 1-morphism is its identity. -/
theorem map_straight : HEq (R.e₂ (O.straight f)) (𝟙 (R.e₁ f)) := by
  obtain ⟨h₁, h₂, h⟩ := O.straight_eq f
  rw [h]
  exact (e₂_cast R h₁.symm h₂.symm (cast_heq _ _)).trans (heq_of_eq (R.map_id₂ f))

include hs hd hf

/-- The Z-shaped 2-morphism of a 1-morphism is that of the duals. -/
theorem map_zorro : HEq (R.e₂ (O.zorro f))
    (R.G.zorro E.pivotal E.sharp E.fold E.sharp_sharp (R.e₁ f)) := by
  obtain ⟨h₁, h₂, h⟩ := O.zorro_eq f
  have hfs : R.e₁ (O.comp₁ (O.sharp f) f) = (R.G.comp _ _ _).obj (E.sharp (R.e₁ f), R.e₁ f) := by
    rw [R.map_comp₁, hs]
  have hsf : R.e₁ (O.comp₁ f (O.sharp f)) = (R.G.comp _ _ _).obj (R.e₁ f, E.sharp (R.e₁ f)) := by
    rw [R.map_comp₁, hs]
  rw [h, R.map_comp₂]
  refine Pasting.comp_heq ?_ ?_ ?_ ((e₂_cast_right R h₂ _).trans ((mapLeft R f _).trans ?_))
    (((mapRight R _ f).trans ?_).trans (eqToHom_comp_heq _ _).symm)
  · rw [R.map_comp₁, R.map_id₁]
  · rw [← h₂, R.map_comp₁, hfs]
  · rw [R.map_comp₁, R.map_id₁]
  · exact compMap_congr R.G rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq (R.map_id₁ b)) (heq_of_eq hfs)
      HEq.rfl (hf f)
  · refine compMap_congr R.G rfl rfl rfl (heq_of_eq hsf) (heq_of_eq (R.map_id₁ a)) HEq.rfl HEq.rfl
      ?_ HEq.rfl
    refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
    refine (e₂_cast R (congrArg (fun g => O.comp₁ g (O.sharp f)) h₁).symm rfl
      (cast_heq _ _)).trans ((heq_of_eq (hd _)).trans ?_)
    refine dual_congr E rfl rfl (heq_of_eq (R.map_id₁ a)) (heq_of_eq ?_)
      ((hf (O.sharp f)).trans (fold_congr E rfl rfl (heq_of_eq (hs f))))
    rw [R.map_comp₁, hs, hs]

end FurtherTheory.GrayComparison
