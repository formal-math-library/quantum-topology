import Canon.Lemmas.InfinityCat.DiscreteValuesComponents
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.RepresentableTwoPoints
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.FurtherNotions.AccessibleNerve.DiscretePoints

/-!
# Functors to discrete spaces with a universal element

Let `b` be an object of an infinity-category such that the maps out of it form sets, as in the nerve
of a category.  Any two functors to spaces with a universal point over `b` are equivalent: their
values are discrete, and both functors of components are corepresented by `b`.

## Main results

* `FurtherNotions.AccessibleNerve.nonempty_corepresentableBy`
* `FurtherNotions.AccessibleNerve.areNaturallyEquivalent_of_isUniversalArrow`
-/

universe w

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace FurtherNotions.AccessibleNerve

/-- Components, as a functor from the homotopy category of spaces to sets. -/
abbrev spaceComponents :
    ((truncation 2).obj infinityCategoryOfSpaces.{w}).HomotopyCategory ⥤ Type w :=
  indexFunctor componentsMap

/-- Between discrete spaces the classes of maps are the maps of components. -/
theorem bijective_spaceComponents_map {x y : infinityCategoryOfSpaces.{w} _⦋0⦌} {S T : Type w}
    {s : Edge x (discreteSpaceVertex S)} (hs : IsInvertibleEdge s)
    {t : Edge y (discreteSpaceVertex T)} (ht : IsInvertibleEdge t) :
    Function.Bijective
      (spaceComponents.map : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) → _) := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨hi, hsu⟩ := bijective_componentsOfEdge hs ht
  refine ⟨fun g g' h ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g'
    rw [indexFunctor_map, indexFunctor_map] at h
    exact hi e e' h
  · obtain ⟨e, rfl⟩ := hsu f
    exact ⟨HomotopyCategory.homMk e.toTruncated, indexFunctor_map _ _⟩

/-- The point has one component. -/
theorem nonempty_unique_point :
    Nonempty (Unique (spaceComponents.obj (HomotopyCategory.mk kanComplexNerve.point.{w}))) := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨p, hp⟩ := RepresentableTwoPoints.exists_isInvertibleEdge_point.{w}
  have := (CoreKan.isInvertibleEdge_iff_isIso p).1 hp
  let e : spaceComponents.obj (HomotopyCategory.mk kanComplexNerve.point.{w}) ≃ PUnit.{w + 1} :=
    (spaceComponents.mapIso (asIso (HomotopyCategory.homMk p.toTruncated))).toEquiv.trans
      (componentsConstantIso.app PUnit.{w + 1}).toEquiv
  exact ⟨e.unique⟩

variable {K : SSet.{w + 1}} [Quasicategory K] {G G' : K ⟶ infinityCategoryOfSpaces.{w}}
  {b : K _⦋0⦌}

/-- The components of the values of a functor to spaces. -/
abbrev componentsOn (G : K ⟶ infinityCategoryOfSpaces.{w}) :
    ((truncation 2).obj K).HomotopyCategory ⥤ Type w :=
  mapHomotopyCategory ((truncation 2).map G) ⋙ spaceComponents

/-- The components of a functor with discrete values and a universal point over `b` are
corepresented by `b`. -/
theorem nonempty_corepresentableBy {u : Edge kanComplexNerve.point (G.app _ b)}
    (hu : IsUniversalArrow G u)
    (hG : ∀ k, ∃ (T : Type w) (e : Edge (G.app _ k) (discreteSpaceVertex T)), IsInvertibleEdge e) :
    Nonempty ((componentsOn G).CorepresentableBy (HomotopyCategory.mk b)) := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨p, hp⟩ := RepresentableTwoPoints.exists_isInvertibleEdge_point.{w}
  obtain ⟨hpt⟩ := nonempty_unique_point.{w}
  let t : (componentsOn G).obj (HomotopyCategory.mk b) :=
    spaceComponents.map (HomotopyCategory.homMk u.toTruncated) default
  refine ⟨{ homEquiv := fun {y} ↦ Equiv.ofBijective (fun g ↦ (componentsOn G).map g t) ?_
            homEquiv_comp := fun g f ↦ ?_ }⟩
  · obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    obtain ⟨T, s, hs⟩ := hG y
    have h := (bijective_spaceComponents_map hp hs).comp (hu.bijective_homMk y)
    have hev : Function.Bijective fun φ : spaceComponents.obj
        (HomotopyCategory.mk kanComplexNerve.point) ⟶ spaceComponents.obj
          (HomotopyCategory.mk (G.app _ y)) ↦ φ default :=
      ⟨fun φ ψ h ↦ by
        ext z
        rw [Unique.eq_default z]
        exact h, fun z ↦ ⟨↾fun _ ↦ z, rfl⟩⟩
    refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr (hev.comp h)
    exact (ConcreteCategory.congr_hom (spaceComponents.map_comp _ _) _).symm
  · exact ConcreteCategory.congr_hom ((componentsOn G).map_comp f g) t

omit [Quasicategory K] in
/-- The value of the components at the class of an edge. -/
theorem componentsOn_map_homMk (G : K ⟶ infinityCategoryOfSpaces.{w}) {x y : K _⦋0⦌}
    (e : Edge x y) : (componentsOn G).map (HomotopyCategory.homMk e.toTruncated) =
      componentsOfEdge (e.map G) :=
  (congrArg spaceComponents.map (Truncated.mapHomotopyCategory_homMk _ _)).trans
    (indexFunctor_map componentsMap (e.map G))

omit [Quasicategory K] in
/-- A functor to spaces with a universal point over `b` has a discrete value where the maps out of
`b` form a set. -/
theorem exists_isInvertibleEdge_discrete {u : Edge kanComplexNerve.point (G.app _ b)}
    (hu : IsUniversalArrow G u) {y : K _⦋0⦌} {E : Type (w + 1)}
    (i : SSet.mapSpace K b y ≅ (Functor.const SimplexCategoryᵒᵖ).obj E) :
    ∃ (T : Type w) (e : Edge (G.app _ y) (discreteSpaceVertex T)), IsInvertibleEdge e := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨φ, -, ψ, h₁, h₂⟩ := hu y
  have hψ : IsHomotopyEquivalence ψ := ⟨φ, h₂, h₁⟩
  obtain ⟨T, ⟨m⟩⟩ := mem_imageClosure_discreteMap
    ((IsHomotopyEquivalence.isWeakEquivalence hψ).comp (HigherCat.isWeakEquivalence_of_isIso i.hom))
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective T
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso m.symm
  exact ⟨T, e, he⟩

/-- **Functors to spaces with universal points over one object are equivalent** if the maps out
of that object form sets. -/
theorem areNaturallyEquivalent_of_isUniversalArrow {u : Edge kanComplexNerve.point (G.app _ b)}
    (hu : IsUniversalArrow G u) {u' : Edge kanComplexNerve.point (G'.app _ b)}
    (hu' : IsUniversalArrow G' u') (hb : ∀ y : K _⦋0⦌, ∃ E : Type (w + 1),
      Nonempty (SSet.mapSpace K b y ≅ (Functor.const SimplexCategoryᵒᵖ).obj E)) :
    AreNaturallyEquivalent G G' := by
  have hG y := exists_isInvertibleEdge_discrete hu (hb y).choose_spec.some
  have hG' y := exists_isInvertibleEdge_discrete hu' (hb y).choose_spec.some
  obtain ⟨R⟩ := nonempty_corepresentableBy hu hG
  obtain ⟨R'⟩ := nonempty_corepresentableBy hu' hG'
  let θ (k : K _⦋0⦌) : (componentsOn G).obj (HomotopyCategory.mk k) ≃
      (componentsOn G').obj (HomotopyCategory.mk k) := R.homEquiv.symm.trans R'.homEquiv
  refine areNaturallyEquivalent_of_componentsIso G G' hG hG' (fun k ↦ ↾(θ k))
    (fun k ↦ (isIso_iff_bijective _).2 (θ k).bijective) fun {j k} e ↦ ?_
  rw [← componentsOn_map_homMk, ← componentsOn_map_homMk]
  ext x
  exact (congrArg R'.homEquiv (R.homEquiv_symm_comp (Y := HomotopyCategory.mk j) x
    (HomotopyCategory.homMk e.toTruncated))).symm.trans (R'.homEquiv_comp _ _)

end FurtherNotions.AccessibleNerve

end
