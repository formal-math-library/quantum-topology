import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Transformations
import Canon.Lemmas.InfinityCat.LinearFunctors.ExtendingFamilies

/-!
# Restriction of functors on a cylinder to its coCartesian arrows

Let `X` and `Y` be coCartesian fibrations over `S`, and `ψ` a map between their parts over the ends
of a family of arrows of `S`.  A functor over `S` on the part of `X` over the cylinder of these
arrows that preserves coCartesian edges and is given by `ψ` over the ends sends the coCartesian
arrows of `X` over the family to those of `Y`.

## Main definitions and results

* `InfinityCat.coCartesianArrowsOver.cylinderFunctors`: the functors on the cylinder.
* `InfinityCat.coCartesianArrowsOver.arrowFunctors`: the functors of the coCartesian arrows.
* `InfinityCat.coCartesianArrowsOver.exists_restriction`: restriction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.coCartesianArrowsOver

variable {X Y S W K : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S} {φ : last p g ⟶ Y} {ψ : last p g ⟶ last p' g}

/-- A family of functors on the cylinder that extend `φ` is given by `φ` at the end. -/
theorem extendsLast_sectionsExtending {Q : (cylinder p g ⟶ Y) → Prop}
    (a : K ⟶ (sectionsExtending p' (pullback.fst p (uncurry g) ≫ p) (lastInclusion p g) Q φ :
      SSet.{u})) :
    ExtendsLast p' φ (fst _ _) (uncurry (a ≫ (sectionsExtending p' _ _ Q φ).ι)) where
  comp_eq := uncurry_sectionsExtending_comp a
  app_eq {d} x l hx := by
    obtain ⟨e, k⟩ := x
    obtain rfl : e = (lastInclusion p g).app d l := hx
    exact congrArg (fun χ => χ.app d (l, k)) (whiskerRight_uncurry_sectionsExtending a)

/-- The starts of the coCartesian arrows, in the cylinder. -/
theorem lift_zero_evaluation_fst : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
    evaluation p g ≫ pullback.fst _ _ = start p g := by
  rw [evaluation, pullback.lift_fst, lift_const_uncurry]

variable (p p' g) in
/-- A map on the cylinder preserves coCartesian edges. -/
abbrev PreservesCylinder (G : cylinder p g ⟶ Y) : Prop :=
  ∀ e, IsCoCartesianEdge (pullback.snd p (uncurry g)) e → IsCoCartesianEdge p' (G.app _ e)

variable (p p' g) in
/-- A map of coCartesian arrows preserves coCartesian edges. -/
abbrev PreservesArrows (F : coCartesianArrowsOver p g ⟶ coCartesianArrowsOver p' g) : Prop :=
  ∀ e, IsCoCartesianEdge (proj p g) e → IsCoCartesianEdge (proj p' g) (F.app _ e)

variable (p p' g ψ) in
/-- The functors over the base on the cylinder that preserve coCartesian edges and are given by `ψ`
over its end. -/
abbrev cylinderFunctors : ((ihom (cylinder p g)).obj Y).Subcomplex :=
  sectionsExtending p' (pullback.fst p (uncurry g) ≫ p) (lastInclusion p g)
    (PreservesCylinder p p' g) (ψ ≫ pullback.fst _ _)

variable (p p' g ψ) in
/-- The functors of the coCartesian arrows that preserve coCartesian edges and are given by `ψ` on
the ends. -/
abbrev arrowFunctors :
    ((ihom (coCartesianArrowsOver p g)).obj (coCartesianArrowsOver p' g)).Subcomplex :=
  sectionsWith (target p' g) (target p g ≫ ψ) (PreservesArrows p p' g)

/-- **Restriction to the coCartesian arrows** of the functors on the cylinder. -/
theorem exists_restriction [Quasicategory S] [Quasicategory W] (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ R : (cylinderFunctors p p' g ψ : SSet.{u}) ⟶ arrowFunctors p p' g ψ,
      uncurry (uncurry (R ≫ (arrowFunctors p p' g ψ).ι) ≫ arrow p' g) =
        (α_ _ _ _).inv ≫ evaluation p g ▷ _ ≫ uncurry (cylinderFunctors p p' g ψ).ι := by
  let M := cylinderFunctors p p' g ψ
  let l := (α_ Δ[1] (coCartesianArrowsOver p g) (M : SSet.{u})).inv ≫ evaluation p g ▷ _ ≫
    uncurry M.ι
  have hM : ∀ m : (M : SSet.{u}) _⦋0⦌,
      PreservesCylinder p p' g (lift (𝟙 _) (SSet.const m) ≫ uncurry M.ι) := fun m => by
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact (sectionsWith_vertex (P := PreservesCylinder p p' g)
      ((Subcomplex.homOfLE inf_le_left : (M : SSet.{u}) ⟶ _).app _ m)).2
  have hl : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ fst _ _ ≫ evaluation p g) l :=
    (extendsLast_sectionsExtending (𝟙 (M : SSet.{u}))).precomp
      ((α_ Δ[1] (coCartesianArrowsOver p g) (M : SSet.{u})).inv ≫ evaluation p g ▷ _)
  obtain ⟨a, hal, ha⟩ := exists_of_extendsLast hψ _ hl (fun x => by
    obtain ⟨t, m⟩ := x
    exact hM m _ (isCoCartesianEdge_evaluation t))
  obtain ⟨R, hR⟩ := exists_hom_sectionsWith (π := target p' g) (m := target p g ≫ ψ)
    (P := PreservesArrows p p' g) a ha (fun m e he => isCoCartesianEdge_proj_of_start hp' (by
      rw [isCoCartesianEdge_proj_iff hp, ← lift_zero_evaluation_fst] at he
      have h₁ : a ≫ start p' g = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l := by
        rw [← hal, lift_const_uncurry, Category.assoc]
      refine (congrArg (IsCoCartesianEdge p') ?_).mpr (hM m _
        (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback p (uncurry g)) he))
      exact congrArg (fun χ => χ.app _ ((lift (𝟙 _) (SSet.const m)).app _ e)) h₁))
  exact ⟨R, by rw [hR, hal]⟩

end InfinityCat.coCartesianArrowsOver
