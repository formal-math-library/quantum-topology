import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport

/-!
# Universal arrows are reflected by fully faithful functors

An arrow whose image under a fully faithful functor `H` is universal for a composite `G ≫ H` is
universal for `G`.

## Main results

* `InfinityCat.IsUniversalArrow.of_map_fullyFaithful`.
* `InfinityCat.IsUniversalArrow.of_map_of_isHomotopyEquivalence`: the same for an `H` that is
  fully faithful on the mapping spaces from the source of the arrow to the values of `G`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {V W X : SSet.{u}} [Quasicategory V] [Quasicategory W] [Quasicategory X] {G : X ⟶ W}
  {H : W ⟶ V} {c : W _⦋0⦌} {d : X _⦋0⦌} {e : Edge c (G.app _ d)}

/-- An arrow is universal for `G` when its image under `H` is universal for `G ≫ H` and `H`
induces equivalences of the mapping spaces from its source to the values of `G`. -/
theorem IsUniversalArrow.of_map_of_isHomotopyEquivalence
    (hH : ∀ y : X _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap H c (G.app _ y)))
    (he : IsUniversalArrow (c := H.app _ c) (d := d) (G ≫ H) (e.map H)) : IsUniversalArrow G e := by
  intro y
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap e y
  let m := mapSpaceMap H c (G.app _ y)
  obtain ⟨σ, h₂, h₀, h₁⟩ := id hφ
  have hm : IsComparisonMap (G ≫ H) (e.map H) y (φ ≫ m) := by
    refine ⟨σ ≫ H, ?_, ?_, ?_⟩
    · rw [reassoc_of% h₂, SSet.yonedaEquiv_symm_comp]
      rfl
    · rw [reassoc_of% h₀]
    · rw [reassoc_of% h₁]
      exact ((comp_whiskerRight_assoc _ _ _ _).trans (congrArg (φ ▷ _ ≫ ·)
        (whiskerRight_mapSpaceMap_comp_eval H c (G.app _ y)))).symm
  refine ⟨φ, hφ, (MapSpace.isHomotopyEquivalence_iff φ).2 ?_⟩
  obtain ⟨g, hg, hg'⟩ := (MapSpace.isHomotopyEquivalence_iff _).1 (he.isHomotopyEquivalence hm)
  obtain ⟨n, hn, -⟩ := (MapSpace.isHomotopyEquivalence_iff _).1 (hH y)
  refine ⟨m ≫ g, Eq.trans (congrArg MapSpace.cls (Category.assoc φ m g).symm) hg, ?_⟩
  have k₁ : MapSpace.cls (((m ≫ g) ≫ φ) ≫ m) = MapSpace.cls m :=
    (congrArg MapSpace.cls ((Category.assoc (m ≫ g) φ m).trans (Category.assoc m g (φ ≫ m)))).trans
      ((MapSpace.comp_cls_eq hg' m).trans (congrArg MapSpace.cls (Category.comp_id m)))
  have k₂ : MapSpace.cls ((((m ≫ g) ≫ φ) ≫ m) ≫ n) = MapSpace.cls ((m ≫ g) ≫ φ) :=
    (congrArg MapSpace.cls (Category.assoc ((m ≫ g) ≫ φ) m n)).trans
      ((MapSpace.comp_cls_eq hn ((m ≫ g) ≫ φ)).trans (congrArg MapSpace.cls (Category.comp_id _)))
  exact k₂.symm.trans ((MapSpace.cls_comp_eq k₁ n).trans hn)

/-- An arrow is universal for `G` when its image under a fully faithful `H` is universal for
`G ≫ H`. -/
theorem IsUniversalArrow.of_map_fullyFaithful (hH : IsFullyFaithful H)
    (he : IsUniversalArrow (c := H.app _ c) (d := d) (G ≫ H) (e.map H)) : IsUniversalArrow G e :=
  he.of_map_of_isHomotopyEquivalence fun _ => isFullyFaithful_iff.1 hH _ _

end InfinityCat
