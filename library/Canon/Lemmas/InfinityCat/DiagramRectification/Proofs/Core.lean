import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoherentCore.Proofs.Nerve
import Canon.Lemmas.InfinityCat.CoreComparison
import Canon.Lemmas.InfinityCat.DiagramRectification.Equivalences
import Canon.Lemmas.InfinityCat.LeftStraighten.CanonicalSpan

/-!
# Equivalences of diagrams of spaces and the core of functors to spaces

For a small category `I` the nerve of the category of diagrams of Kan complexes on `I` with the
objectwise homotopy equivalences is weakly equivalent to the core of the infinity-category of
functors from `I` to spaces.

See more: Lurie, *Higher topos theory*, 4.2.4.4; *Higher algebra*, 1.3.4.7.

## Main results

* `InfinityCat.DiagramRectification.exists_isWeakEquivalence_core`
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalClosed

noncomputable section

namespace InfinityCat.DiagramRectification

open LeftStraighten

variable (I : Type u) [SmallCategory I]

/-- **The nerve of the equivalences of diagrams of spaces is the core of functors to spaces.** -/
theorem exists_isWeakEquivalence_core :
    ∃ w : nerve (WideSubcategory (objectwiseHomotopyEquivalences (I := I))) ⟶
        (core ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve I))).obj
          SSet.infinityCategoryOfSpaces.{u}) : SSet.{u + 1}),
      w ≫ (core _).ι = nerveMap (wideSubcategoryInclusion _) ≫
          curry (evalChains (𝟙 (nerve I)) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u}) ∧
        HigherCat.IsWeakEquivalence w := by
  obtain ⟨Φ, hΦ, hnat⟩ := exists_straightening_of_diagrams (𝟙 (nerve I : SSet.{u}))
  obtain ⟨F, hF, hFw⟩ := exists_isWeakEquivalence_nerveMap_sections I
  let P : CoherentNerve.Powers (SSet.LFib (nerve I : SSet.{u})) :=
    { pow := SSet.LFib.power
      ev := SSet.LFib.powerEval
      bijective := SSet.LFib.bijective_sComp_powerEval }
  have hP : ∀ Y m t, P.proj Y m t = SSet.LFib.powerProj Y m t := fun Y m t => by
    ext c x
    rfl
  obtain ⟨w, hw, hι⟩ := CoherentNerve.exists_isWeakEquivalence_core P fun Y m t =>
    (SSet.LFib.isInvertibleEdge_nerveEdge_iff _).2
      (hP Y m t ▸ SSet.LFib.fibrewiseWeakEquivalences_powerProj Y m t)
  have e : (nerveMap F ≫ w) ≫ (core (SimplicialNerve (SSet.LFib (nerve I : SSet.{u})))).ι =
      nerveMap (wideSubcategoryInclusion _) ≫ nerveMap sectionsFunctor ≫ CoherentNerve.ofNerve _ :=
    (Category.assoc _ _ _).trans ((congrArg (nerveMap F ≫ ·) hι).trans
      (congrArg (fun G => nerveMap G ≫ CoherentNerve.ofNerve _) hF))
  have : (InfinityFoundations.leftFibrationCategory (nerve I : SSet.{u})).Quasicategory := hΦ.2.1
  have h := (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv hnat).comp_left
    (nerveMap (wideSubcategoryInclusion (objectwiseHomotopyEquivalences (I := I))))
  exact exists_isWeakEquivalence_core_of_isEquivalence hΦ (hFw.comp hw)
    ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) e).mpr h)

end InfinityCat.DiagramRectification

end
