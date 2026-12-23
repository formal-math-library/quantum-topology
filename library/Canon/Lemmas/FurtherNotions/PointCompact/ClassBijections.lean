import Canon.Lemmas.InfinityCat.LeftStraighten.SystemsToNerve
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits
import Canon.Lemmas.FurtherNotions.PointCompact.ConstantFibration

/-!
# Restriction of diagrams of spaces and base change of left fibrations

Diagrams in the universe of left families are left fibrations over their shape, and restriction of
diagrams is base change.  So a map of shapes induces bijections on classes of transformations of
diagrams exactly when it does on classes of morphisms of left fibrations.  If a colimit cocone
restricts to a colimit cocone, this is so for transformations to constant diagrams.

## Main results

* `FurtherNotions.isClassBijection_pre_iff`: restriction of diagrams and base change.
* `FurtherNotions.isClassBijection_pre_of_isColimitCocone`: restriction of colimit cocones.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityFoundations CoherentNerve InfinityCat.LeftStraighten
  InfinityCat.LeftStraighten.Family
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherNotions

/-- In a square of functors with two full and faithful sides, the other two are bijective on the
same morphisms. -/
theorem bijective_map_iff_of_iso {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] {F : C ⥤ C'} {G : D ⥤ D'} {e : C ⥤ D} {e' : C' ⥤ D'} [e.Full] [e.Faithful]
    [e'.Full] [e'.Faithful] (α : F ⋙ e' ≅ e ⋙ G) (x y : C) :
    Function.Bijective (fun f : x ⟶ y => F.map f) ↔
      Function.Bijective (fun f : e.obj x ⟶ e.obj y => G.map f) := by
  have he : Function.Bijective fun f : x ⟶ y => e.map f := ⟨e.map_injective, e.map_surjective⟩
  have he' : Function.Bijective fun f : F.obj x ⟶ F.obj y => e'.map f :=
    ⟨e'.map_injective, e'.map_surjective⟩
  rw [← Function.Bijective.of_comp_iff _ he, ← Function.Bijective.of_comp_iff' he',
    ← Equiv.comp_bijective _ ((α.app x).homCongr (α.app y))]
  refine iff_of_eq (congrArg Function.Bijective (funext fun f => ?_))
  simpa [Iso.homCongr] using α.inv.app x ≫= α.hom.naturality f

/-- In a square of maps of simplicial sets with two sides full and faithful on homotopy categories,
the other two are bijective on the same classes. -/
theorem isClassBijection_iff_of_square {A A' B B' : SSet.{u}} {f : A ⟶ A'} {g : B ⟶ B'} {e : A ⟶ B}
    {e' : A' ⟶ B'} [(hoFunctor.map e).toFunctor.IsEquivalence]
    [(hoFunctor.map e').toFunctor.IsEquivalence] (w : f ≫ e' = e ≫ g) (x y : A _⦋0⦌) :
    IsClassBijection f x y ↔ IsClassBijection g (e.app _ x) (e.app _ y) := by
  have h : (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map e').toFunctor =
      (hoFunctor.map e).toFunctor ⋙ (hoFunctor.map g).toFunctor := by
    have := congrArg (fun φ => (hoFunctor.map φ).toFunctor) w
    rwa [hoFunctor.map_comp, hoFunctor.map_comp] at this
  exact bijective_map_iff_of_iso (eqToIso h) (LeftClass.hoObj x) (LeftClass.hoObj y)

/-- Restriction of functors to the universe is bijective on the same classes as base change of left
fibrations. -/
theorem isClassBijection_pre_iff {S T : SSet.{u}} (i : S ⟶ T) (r s : (leftSystems T) _⦋0⦌) :
    IsClassBijection
        ((MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map i)).app leftUniverse.{u})
        ((leftSystemsToFunctors T).app _ r) ((leftSystemsToFunctors T).app _ s) ↔
      IsClassBijection (leftFibrationPullback i) ((leftSystemsToNerve T).app _ r)
        ((leftSystemsToNerve T).app _ s) := by
  have key : ∀ {A B : SSet.{u + 1}} {f : A ⟶ B}, trivialFibrations f → Quasicategory A →
      (hoFunctor.map f).toFunctor.IsEquivalence := fun {A B f} hf hA => by
    have := quasicategory_target_of_trivialFibrations hf
    exact isEquivalence_hoFunctor_map (isEquivalence_of_trivialFibration f fun n =>
      hf _ (MorphismProperty.monomorphisms.infer_property _))
  have hQ : ∀ V : SSet.{u}, Quasicategory (leftSystems V) := fun V =>
    have : Quasicategory (leftFibrationCategory V) := SSet.LFib.quasicategory_nerve V
    quasicategory_of_trivialFibrations (trivialFibrations_leftSystemsToNerve V)
  have := fun V => key (trivialFibrations_leftSystemsToNerve V) (hQ V)
  have := fun V => key (trivialFibrations_leftSystemsToFunctors V) (hQ V)
  rw [← isClassBijection_iff_of_square (leftSystemsBaseChange_toFunctors i),
    ← isClassBijection_iff_of_square (leftSystemsBaseChange_toNerve i)]

/-- **If a colimit cocone restricts to a colimit cocone, the transformations from its diagram to
constant diagrams are those from the restriction.** -/
theorem isClassBijection_pre_of_isColimitCocone {K L E : SSet.{u}} [Quasicategory E] (i : K ⟶ L)
    {c : L ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌} (hc : IsColimitCocone c x)
    (hc' : IsColimitCocone (i ▷ Δ[1] ≫ c) x) (b : E _⦋0⦌) :
    IsClassBijection ((MonoidalClosed.pre i).app E) (MapEdge.mapVertex (ι₀ ≫ c))
      ((constFunctor L E).app _ b) := by
  have edge : ∀ {M : SSet.{u}} {d : M ⊗ Δ[1] ⟶ E}, ι₁ ≫ d = SSet.const x →
      ∃ e : SSet.Edge (MapEdge.mapVertex (ι₀ ≫ d)) ((constFunctor M E).app _ x),
        e.edge = TwoCells.funSimplex d := fun {M d} h =>
    ⟨SSet.Edge.mk (MapEdge.mapEdge d rfl h).edge (MapEdge.mapEdge d rfl h).src_eq
      ((MapEdge.mapEdge d rfl h).tgt_eq.trans (constFunctor_app x).symm), rfl⟩
  obtain ⟨e, he⟩ := edge hc.1
  obtain ⟨e', he'⟩ := edge hc'.1
  have hu := GluedExcision.isUniversalArrow_of_isColimitCocone hc he
  have hu' : IsUniversalArrow (constFunctor L E ≫ (MonoidalClosed.pre i).app E)
      (e.map ((MonoidalClosed.pre i).app E)) := by
    refine (GluedExcision.isUniversalArrow_congr ?_ ?_).2
      (GluedExcision.isUniversalArrow_of_isColimitCocone hc' he')
    · rw [MonoidalClosed.curry_pre_app, whiskerRight_snd]
    · exact (congrArg _ he).trans ((TwoCells.pre_app_funSimplex i c).trans he'.symm)
  refine (Function.Bijective.of_comp_iff _ (hu.bijective_homMk b)).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp (hu'.bijective_homMk b)
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq g
  exact (CategoryTheory.Functor.map_comp (hoFunctor.map ((MonoidalClosed.pre i).app E)).toFunctor
    (HomotopyCategory.homMk e.toTruncated)
    (HomotopyCategory.homMk (a.map (constFunctor L E)).toTruncated)).symm

end FurtherNotions

end
