import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.Filtered.IndElements
import Canon.Lemmas.InfinityCat.Filtered.LexOfFiltered
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Comparison
import Canon.Lemmas.FurtherNotions.PointCompact.Point
import Canon.Lemmas.SatakeTheory.IndCompletion.SpacesColimits

/-!
# Ind-objects are left exact presheaves

Every space is the colimit of a constant diagram at the point, and the point is compact.  So the
elements of an Ind-object are cofiltered, and a presheaf with cofiltered elements takes finite
colimits to limits (Lurie, *Higher topos theory*, Corollary 5.3.5.4).

## Main results

* `SSet.presheaves.isLeftExact_of_mem_indCategory`: Ind-objects are left exact.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat FoundationalLemmas.SigmaInfinity

namespace SSet

attribute [local instance] quasicategory_infinityCategoryOfSpaces

/-- Every space is the colimit of a constant diagram at the point. -/
theorem exists_isColimitCocone_ι₀_eq_const_point (x : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (h : K ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u}),
      ι₀ ≫ h = const kanComplexNerve.point.{u} ∧ InfinityCat.IsColimitCocone h x := by
  obtain ⟨hW, Φ, E, hE, hΦ, hP, ⟨i⟩⟩ := exists_universe_equivalence.{u}
  obtain ⟨-, -, Ψ, -, hΨ⟩ := id hΦ
  obtain ⟨K, c, hK, hc₀, hc⟩ := exists_isColimitCocone_universe (hE := hE) hP (Ψ.app _ x)
  have hΦc := (preservesSmallColimits_iff Φ).1 hΦ.preservesSmallColimits K hK c _ hc
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent hΨ x
  obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i
  obtain ⟨d, hd⟩ := InfinityCat.exists_isInvertibleEdge_of_iso j
  obtain ⟨h, h₀, hh⟩ := hΦc.exists_of_invertible_edge d hd
  obtain ⟨h', h₀', hh'⟩ := hh.exists_of_areNaturallyEquivalent_of_apex
    (p' := const kanComplexNerve.point.{u}) (by
      rw [h₀, ← Category.assoc, hc₀, const_comp]
      exact areNaturallyEquivalent_const_of_edge e he)
  exact ⟨K, h', h₀', hh'⟩

/-- The arrows from the point to the stages of a small filtered diagram of spaces are those to its
colimit, up to weak equivalence. -/
theorem isWeakEquivalence_arrows_point {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    (hf : IsCardinalFiltered.{u} Cardinal.aleph0 K)
    {h : K ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u}} {a : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h a) :
    HigherCat.IsWeakEquivalence (pullback.fst (comma.toProd
      (const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) h ≫ snd _ _) ι₀) := by
  obtain ⟨c, hcyl, hapex⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h a rfl hh.1
  have hc : SSet.IsColimitCocone c := InfinityCat.IsColimitCocone.sset (by rwa [hcyl, hapex])
  have hw := (isWeakEquivalence_legArrows_iff _ h c hcyl).1
    (FurtherNotions.isCardinalCompact_point K hK _ c hf hc)
  obtain ⟨r, sq⟩ := exists_isPullback_commaProj kanComplexNerve.point.{u} h
    (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1]) rfl
  have : IsIso (snd (Δ[0] : SSet.{u + 1}) K) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K), CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
  have := sq.isIso_fst_of_isIso
  have sq' : IsPullback (pullback.fst (legProj kanComplexNerve.point.{u} h) ι₀ ≫ r)
      (pullback.snd (legProj kanComplexNerve.point.{u} h) ι₀ ≫ snd (Δ[0] : SSet.{u + 1}) K)
      (comma.toProd _ h ≫ snd _ _) ι₀ :=
    ((IsPullback.of_hasPullback _ ι₀).paste_horiz sq).of_iso (Iso.refl _) (Iso.refl _)
      (asIso (snd (Δ[0] : SSet.{u + 1}) K)) (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [ι₀_comp])
  rw [← sq'.isoPullback_inv_fst]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (hw.comp (HigherCat.isWeakEquivalence_of_isIso r))

/-- **Ind-objects are left exact**: a presheaf in the Ind-category takes finite colimits to
limits. -/
theorem presheaves.isLeftExact_of_mem_indCategory {C : SSet.{u + 1}} [Quasicategory C]
    {hκ : (Cardinal.aleph0.{u}).IsRegular} {F : (presheaves.{u} C) _⦋0⦌}
    (hF : F ∈ (indCategory C Cardinal.aleph0 hκ).obj (op ⦋0⦌)) :
    IsLeftExact (homOfVertex F) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have hX := isCardinalFiltered_elements_op_of_mem_indCategory
    (fun K hK => SatakeTheory.IndCompletion.hasColimitsOfShape_spaces hK)
    (fun K hK hf h a hh => isWeakEquivalence_arrows_point hK hf hh) hF
  obtain ⟨Φ, hΦ⟩ := exists_comma_to_underObjects (homOfVertex F) kanComplexNerve.point.{u}
  refine isLeftExact_of_finite_cones (fun N _ v => ?_) exists_isColimitCocone_ι₀_eq_const_point
  obtain ⟨v', rfl⟩ := hΦ v
  obtain ⟨y, H, hH₀, hH₁⟩ := exists_cone_of_isCardinalFiltered_op hX N v'
  exact ⟨Φ.app _ y, H ≫ Φ, by rw [reassoc_of% hH₀, const_comp], by rw [reassoc_of% hH₁]⟩

end SSet
