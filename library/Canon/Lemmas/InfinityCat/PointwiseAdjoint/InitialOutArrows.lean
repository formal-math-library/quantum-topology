import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.NerveCriterion
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Structured arrows with their source in front, as arrows out of it

A family of structured arrows from `y` along `j`, with `y` adjoined in front as an initial object,
is a diagram in which every member receives an arrow from `y`.  So it maps to the arrows out of
`y`, the point going to its identity, whose inclusion is left anodyne.

## Main definitions and results

* `InfinityCat.initialDiagram T`, `InfinityCat.initialMap T`: the diagram.
* `InfinityCat.initialOutArrows T`: the map, with `InfinityCat.initialOutArrows_hom`,
  `InfinityCat.nerveMap_incl_initialOutArrows`;
* `InfinityCat.isWeakEquivalence_precomp_initialOutArrows`: evaluation at the point.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory Limits
open SSet.ArrowRetraction

namespace InfinityCat

variable {C U : Type (u + 1)} [Category.{u} C] [Category.{u} U] {j : U ⥤ C} {y : C}
  {N : Type (u + 1)} [SmallCategory N] (T : N ⥤ StructuredArrow y j)

/-- The members of a family of structured arrows, with the source in front. -/
abbrev initialDiagram : WithInitial N ⥤ C :=
  WithInitial.lift (T ⋙ StructuredArrow.proj _ _ ⋙ j) (fun n => (T.obj n).hom)
    fun _ _ f => StructuredArrow.w (T.map f)

/-- The diagram on nerves. -/
abbrev initialMap : nerve (WithInitial N) ⟶ nerve C :=
  nerveMap (initialDiagram T ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ nerveOfAsSmall _

/-- The members of the diagram under its point. -/
def initialUnder : WithInitial N ⥤ StructuredArrow y (𝟭 C) where
  obj i := StructuredArrow.mk ((initialDiagram T).map (WithInitial.starInitial.to i))
  map {i i'} g := StructuredArrow.homMk ((initialDiagram T).map g) (by
    change (initialDiagram T).map _ ≫ (initialDiagram T).map g = _
    rw [← Functor.map_comp, WithInitial.starInitial.to_comp]
    rfl)
  map_id i := StructuredArrow.ext _ _ ((initialDiagram T).map_id i)
  map_comp f g := StructuredArrow.ext _ _ ((initialDiagram T).map_comp f g)

/-- The diagram, as chains of structured arrows from its point. -/
abbrev initialUnderMap : nerve (WithInitial N) ⟶ nerve (StructuredArrow y (𝟭 C)) :=
  nerveMap (initialUnder T ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ nerveOfAsSmall _

/-- The diagram, as arrows out of its point. -/
def initialOutArrows : nerve (WithInitial N) ⟶
    (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).left :=
  initialUnderMap T ≫ structuredArrowToPairs.{u, u + 1} y (𝟭 _) ≫ pullback.fst _ _

/-- The arrows end at the diagram. -/
theorem initialOutArrows_hom :
    initialOutArrows T ≫ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).hom =
      initialMap T := by
  refine (Category.assoc _ _ _).trans ((congrArg (initialUnderMap T ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (structuredArrowToPairs.{u, u + 1} y (𝟭 C) ≫ ·)
      pullback.condition).trans
        ((reassoc_of% structuredArrowToPairs_snd.{u, u + 1} y (𝟭 C)) _)))).trans ?_)
  exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl

/-- The arrows from the point, read in the diagram or in structured arrows. -/
theorem transformationFunctor_initialUnder :
    (𝟭 (Fin 2)).prod (WithInitial.incl ⋙ initialUnder T) ⋙
        transformationFunctor (structuredArrowHom.{u, u + 1} y (𝟭 C)) =
      (𝟭 (Fin 2)).prod T ⋙ transformationFunctor (structuredArrowHom.{u, u + 1} y j) := by
  refine CategoryTheory.Functor.hext (fun p => ?_) fun p q f => ?_
  · obtain ⟨i, n⟩ := p
    fin_cases i <;> rfl
  · obtain ⟨i, n⟩ := p
    obtain ⟨i', n'⟩ := q
    fin_cases i <;> fin_cases i'
    · exact HEq.rfl
    · exact HEq.rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f.1) (by decide)
    · exact HEq.rfl

/-- On the members the arrows are those of the structured arrows. -/
theorem nerveMap_incl_initialOutArrows :
    nerveMap (WithInitial.incl : N ⥤ WithInitial N) ≫ initialOutArrows T =
      (nerveMap (T ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ nerveOfAsSmall _) ≫
        structuredArrowToPairs.{u, u + 1} y j ≫ pullback.fst _ _ := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [initialOutArrows]
  simp only [Category.assoc, structuredArrowToPairs_fst]
  refine toHomotopy_injective ?_
  simp only [toHomotopy_comp, toHomotopy_toArrows]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨σ, t⟩ := x
  exact congrArg
    (fun G : Fin 2 × N ⥤ C =>
      (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ G)
    (transformationFunctor_initialUnder T)

/-- At the point the arrow is the constant one. -/
theorem const_initialOutArrows :
    (SSet.const (nerveEquiv.symm (WithInitial.star : WithInitial N)) : Δ[0] ⟶ _) ≫
        initialOutArrows T =
      constPair (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C) := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [initialOutArrows, constPair]
  simp only [Category.assoc, structuredArrowToPairs_fst, pullback.lift_snd]
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp_constArrow]
  simp only [toHomotopy_comp, toHomotopy_toArrows]
  have e : (initialDiagram T).map (WithInitial.starInitial.to (WithInitial.star : WithInitial N)) =
      𝟙 y := by
    rw [show WithInitial.starInitial.to (WithInitial.star : WithInitial N) = 𝟙 _ from
      WithInitial.starInitial.hom_ext _ _]
    exact (initialDiagram T).map_id _
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  let F := transformationFunctor (structuredArrowHom.{u, u + 1} y (𝟭 C))
  let S : StructuredArrow y (𝟭 C) := (initialUnder T).obj WithInitial.star
  have hobj : ∀ i : Fin 2, F.obj (i, S) = y := fun i => by fin_cases i <;> rfl
  have hmap : ∀ (i i' : Fin 2) (h : i ⟶ i'), F.map (X := (i, S)) (Y := (i', S)) (h, 𝟙 S) ≍ 𝟙 y := by
    intro i i' h
    fin_cases i <;> fin_cases i'
    · exact heq_of_eq ((Category.id_comp _).trans rfl)
    · exact heq_of_eq ((Category.comp_id _).trans e)
    · exact absurd (leOfHom h) (by decide)
    · exact heq_of_eq ((Category.id_comp _).trans rfl)
  refine CategoryTheory.Functor.hext (fun i => hobj _) fun i i' f => ?_
  refine HEq.trans ?_
    (hmap _ _ ((SimplexCategory.toCat.map (stdSimplex.objEquiv x.2)).toFunctor.map f))
  refine heq_of_eq (congrArg F.map (Prod.ext rfl ?_))
  exact (initialUnder T).map_id _

/-- **Restriction to the point is a weak equivalence on maps into a left fibration.** -/
theorem isWeakEquivalence_precomp_initialOutArrows {X : SSet.{u + 1}} {p : X ⟶ nerve C}
    (hp : SSet.leftFibrations p) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      ((SSet.const (nerveEquiv.symm (WithInitial.star : WithInitial N)) : Δ[0] ⟶ _) ≫
        initialOutArrows T)
      (π := (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).hom) rfl p) := by
  have := mono_constPair (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)
  have h := hp.isWeakEquivalence_precomp _
    (leftAnodyne_constPair (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C))
    (congrArg (· ≫ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).hom)
      (const_initialOutArrows T)).symm
  simpa only [const_initialOutArrows] using h

end InfinityCat

end
