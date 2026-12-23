import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful

/-!
# Universal arrows along an equivalence of the source

If `j : D ⟶ E` is an equivalence of quasicategories that is surjective on vertices, a universal
arrow to `j ≫ H` is a universal arrow to `H`: a comparison map for `H` precomposed with the map
of mapping spaces of `j` is a comparison map for `j ≫ H`.

## Main results

* `InfinityCat.IsUniversalArrow.of_equivalence_comp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D E : SSet.{u}}

/-- The tautological family is carried to the tautological family. -/
theorem whiskerRight_mapSpaceMap_comp_eval (j : D ⟶ E) (d y : D _⦋0⦌) :
    (mapSpaceMap j d y ▷ Δ[1]) ≫ mapSpaceEval E (j.app _ d) (j.app _ y) =
      mapSpaceEval D d y ≫ j := by
  change MapSpace.family (mapSpaceMap j d y) = _
  rw [MapSpace.family_eq, show mapSpaceMap j d y ≫ MapSpace.toArrows =
      MapSpace.toArrows ≫ (ihom Δ[1]).map j from Limits.pullback.lift_fst _ _ _,
    ← MapSpace.family_id, MapSpace.family_eq, Category.id_comp, comp_whiskerRight,
    Category.assoc, Category.assoc, Category.assoc]
  congr 1

/-- A universal arrow to `j ≫ H`, for an equivalence `j` surjective on vertices, is one to `H`. -/
theorem IsUniversalArrow.of_equivalence_comp [Quasicategory C] [Quasicategory D] [Quasicategory E]
    {j : D ⟶ E} (hj : IsEquivalence j) (hsurj : ∀ z : E _⦋0⦌, ∃ y, j.app _ y = z)
    {H : E ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c ((j ≫ H).app _ d)}
    (he : IsUniversalArrow (j ≫ H) e) : IsUniversalArrow H (d := j.app _ d) e := by
  intro z
  obtain ⟨y, rfl⟩ := hsurj z
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap (G := H) (d := j.app _ d) e (j.app _ y)
  let m := mapSpaceMap j d y
  obtain ⟨σ, h₂, h₀, h₁⟩ := id hφ
  have hm : IsComparisonMap (j ≫ H) e y (m ≫ φ) := by
    refine ⟨(m ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, h₂, whiskerRight_snd_assoc]
      rfl
    · rw [whisker_exchange_assoc, h₀, ← Category.assoc, whiskerRight_mapSpaceMap_comp_eval,
        Category.assoc]
    · rw [whisker_exchange_assoc, h₁, ← Category.assoc, ← comp_whiskerRight]
      rfl
  refine ⟨φ, hφ, (MapSpace.isHomotopyEquivalence_iff φ).2 ?_⟩
  obtain ⟨g, hg, hg'⟩ := (MapSpace.isHomotopyEquivalence_iff _).1 (he.isHomotopyEquivalence hm)
  obtain ⟨n, -, hn⟩ :=
    (MapSpace.isHomotopyEquivalence_iff _).1 (isFullyFaithful_iff.1 hj.isFullyFaithful_mapSpace d y)
  refine ⟨g ≫ m, ?_, Eq.trans (congrArg MapSpace.cls (Category.assoc g m φ)) hg'⟩
  have h₁' : MapSpace.cls ((n ≫ m) ≫ φ ≫ g ≫ m) = MapSpace.cls (φ ≫ g ≫ m) :=
    (MapSpace.cls_comp_eq hn _).trans (congrArg MapSpace.cls (Category.id_comp _))
  have h₂' : MapSpace.cls (((m ≫ φ) ≫ g) ≫ m) = MapSpace.cls m :=
    (MapSpace.cls_comp_eq hg m).trans (congrArg MapSpace.cls (Category.id_comp _))
  refine h₁'.symm.trans (Eq.trans ?_ ((MapSpace.comp_cls_eq h₂' n).trans hn))
  exact congrArg MapSpace.cls (congrArg (n ≫ ·) ((Category.assoc m φ (g ≫ m)).symm.trans
    (Category.assoc (m ≫ φ) g m).symm))

end InfinityCat
