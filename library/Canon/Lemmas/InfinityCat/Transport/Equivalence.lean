import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityFoundations.AccessibleCategory
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationPresentable
import Canon.Lemmas.InfinityCat.Transport.UliftPresentable

/-!
# Invariance under equivalence

An equivalence of quasicategories is a span of trivial fibrations, so it keeps and reflects
colimit cocones and compact objects, and equivalent quasicategories, of possibly different
universes, are presentable, and have small colimits, together.

## Main results

* `InfinityCat.IsEquivalence.mapsToColimit_iff`,
  `InfinityCat.IsEquivalence.isCardinalCompact_iff`.
* `InfinityCat.IsEquivalence.isPresentableRelativeTo_iff`,
  `InfinityCat.IsEquivalence.isPresentable_iff`, `InfinityCat.IsEquivalentTo.isPresentable_iff`.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y Z : SSet.{u}} {F : X ⟶ Y}

/-- An equivalence keeps and reflects colimit cylinders. -/
theorem IsEquivalence.isColimitCocone_comp_iff (hF : IsEquivalence F) {K : SSet.{u}}
    {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hx : ι₁ ≫ h = const x) :
    IsColimitCocone (h ≫ F) (F.app _ x) ↔ IsColimitCocone h x := by
  obtain ⟨Z, a, b, i, ha, hb, hia, rfl⟩ := hF.exists_trivialFibrations
  have hi : ι₁ ≫ h ≫ i = const (i.app _ x) := ι₁_comp_comp_eq_const i hx
  have e₁ := isColimitCocone_comp_iff_of_trivialFibration hb hi
  have e₂ := isColimitCocone_comp_iff_of_trivialFibration ha hi
  rw [Category.assoc, hia, Category.comp_id,
    show a.app _ (i.app _ x) = x from congrArg (fun φ : X ⟶ X ↦ φ.app _ x) hia] at e₂
  rw [Category.assoc] at e₁
  exact e₁.trans e₂.symm

/-- An equivalence carries exactly the colimit cocones to colimit cocones. -/
theorem IsEquivalence.mapsToColimit_iff (hF : IsEquivalence F) {K : SSet.{u}} {p : K ⟶ X}
    (c : (coconeSpace p) _⦋0⦌) : MapsToColimit F c ↔ SSet.IsColimitCocone c := by
  have := hF.1
  have := hF.2.1
  rw [mapsToColimit_iff_isColimitCocone, hF.isColimitCocone_comp_iff (ι₁_coconeCylinder c)]
  exact ⟨IsColimitCocone.sset, isColimitCocone_of_sset⟩

/-- An object is compact exactly when its image under an equivalence is. -/
theorem IsEquivalence.isCardinalCompact_iff (hF : IsEquivalence F) (κ : Cardinal.{w})
    (x : X _⦋0⦌) :
    SSet.IsCardinalCompact.{w} κ (F.app _ x) ↔ SSet.IsCardinalCompact.{w} κ x := by
  have := hF.1
  have := hF.2.1
  obtain ⟨Z, a, b, i, ha, hb, hia, rfl⟩ := hF.exists_trivialFibrations
  have : Quasicategory Z := quasicategory_of_trivialFibrations hb
  refine (isCardinalCompact_iff_of_trivialFibration hb κ (i.app _ x)).trans ?_
  rw [← isCardinalCompact_iff_of_trivialFibration ha κ,
    show a.app _ (i.app _ x) = x from congrArg (fun φ : X ⟶ X ↦ φ.app _ x) hia]

/-- Equivalent quasicategories have small colimits together. -/
theorem IsEquivalence.hasSmallColimits_iff (hF : IsEquivalence F) :
    HasSmallColimits.{w} X ↔ HasSmallColimits.{w} Y := by
  have := hF.1
  have := hF.2.1
  obtain ⟨Z, a, b, i, ha, hb, -, -⟩ := hF.exists_trivialFibrations
  have : Quasicategory Z := quasicategory_of_trivialFibrations hb
  exact (hasSmallColimits_iff_of_trivialFibration ha).symm.trans
    (hasSmallColimits_iff_of_trivialFibration hb)

/-- Equivalent quasicategories are presentable together. -/
theorem IsEquivalence.isPresentable_iff [Quasicategory X] [Quasicategory Y] (hF : IsEquivalence F) :
    IsPresentable.{w} X ↔ IsPresentable.{w} Y := by
  obtain ⟨Z, a, b, i, ha, hb, -, -⟩ := hF.exists_trivialFibrations
  have : Quasicategory Z := quasicategory_of_trivialFibrations hb
  exact (isPresentable_iff_of_trivialFibration ha).symm.trans
    (isPresentable_iff_of_trivialFibration hb)

/-- Equivalent quasicategories are presentable relative to the same cardinals. -/
theorem IsEquivalence.isPresentableRelativeTo_iff (hF : IsEquivalence F) (κ : Cardinal.{w}) :
    IsPresentableRelativeTo κ X ↔ IsPresentableRelativeTo κ Y := by
  have := hF.1
  have := hF.2.1
  obtain ⟨Z, a, b, i, ha, hb, -, -⟩ := hF.exists_trivialFibrations
  have : Quasicategory Z := quasicategory_of_trivialFibrations hb
  exact (isPresentableRelativeTo_iff_of_trivialFibration ha κ).symm.trans
    (isPresentableRelativeTo_iff_of_trivialFibration hb κ)

/-- A composite of maps, the second one an equivalence, is accessible with the first. -/
theorem IsEquivalence.isAccessibleFunctor_comp_iff {G : Z ⟶ X} [Quasicategory X]
    (hF : IsEquivalence F) : IsAccessibleFunctor.{w} (G ≫ F) ↔ IsAccessibleFunctor.{w} G := by
  have := hF.2.1
  have key : ∀ {K : SSet.{u}} {p : K ⟶ Z} (c : (coconeSpace p) _⦋0⦌),
      MapsToColimit (G ≫ F) c ↔ MapsToColimit G c := fun {K p} c ↦ by
    rw [mapsToColimit_iff_isColimitCocone, mapsToColimit_iff_isColimitCocone, ← Category.assoc]
    exact hF.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const G (ι₁_coconeCylinder c))
  exact exists_congr fun κ ↦ and_congr_right fun _ ↦ forall₄_congr fun K hK p c ↦
    forall₂_congr fun _ _ ↦ key c

/-- The composite of an equivalence with an accessible map is accessible. -/
theorem IsEquivalence.isAccessibleFunctor_comp {G : Y ⟶ Z} [Quasicategory Z]
    (hF : IsEquivalence F) (hG : IsAccessibleFunctor.{w} G) :
    IsAccessibleFunctor.{w} (F ≫ G) := by
  have := hF.1
  have := hF.2.1
  obtain ⟨κ, hκ, h⟩ := hG
  refine ⟨κ, hκ, fun K hK p c hf hc ↦ ?_⟩
  obtain ⟨c', ha, hl, hc'⟩ := (hF.mapsToColimit_iff c).2 hc
  have := (mapsToColimit_iff_isColimitCocone G c').1 (h K hK _ c' hf hc')
  rw [mapsToColimit_iff_isColimitCocone]
  have e : c' = (coconeSpaceMap F p).app _ c := coconeSpace_vertex_ext
    (hl.trans (coconeLegs_coconeSpaceMap F p c).symm)
    (ha.trans (coconeApex_coconeSpaceMap F p c).symm)
  rw [e, coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap, Category.assoc] at this
  exact this

/-- Equivalent quasicategories of possibly different universes are presentable together. -/
theorem IsEquivalentTo.isPresentable_iff {C : SSet.{u}} {D : SSet.{v}} [Quasicategory C]
    [Quasicategory D] [UnivLE.{w, u}] [UnivLE.{w, v}] (h : IsEquivalentTo C D) :
    IsPresentable.{w} C ↔ IsPresentable.{w} D := by
  obtain ⟨F, hF⟩ := h
  exact (isPresentable_ulift_iff.{w, v, u} (X := C)).symm.trans (hF.isPresentable_iff.trans
    (isPresentable_ulift_iff.{w, u, v} (X := D)))

/-- Equivalent quasicategories of possibly different universes have small colimits together. -/
theorem IsEquivalentTo.hasSmallColimits_iff {C : SSet.{u}} {D : SSet.{v}} [Quasicategory C]
    [Quasicategory D] [UnivLE.{w, u}] [UnivLE.{w, v}] (h : IsEquivalentTo C D) :
    HasSmallColimits.{w} C ↔ HasSmallColimits.{w} D := by
  obtain ⟨F, hF⟩ := h
  exact (hasSmallColimits_ulift_iff.{w, v, u} (X := C)).symm.trans (hF.hasSmallColimits_iff.trans
    (hasSmallColimits_ulift_iff.{w, u, v} (X := D)))

end InfinityCat
