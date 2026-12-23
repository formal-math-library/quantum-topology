import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationFibre
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap

/-!
# Relative sections along an isomorphism of the family with the base

When the family is the base, the sections over it are the values at the constant arrows: the
triples of a point deform onto the pair of the point with its image.

## Main results

* `LanglandsSpectral.exists_isEquivalence_endsPushforward_of_isIso`: sections are values.
* `LanglandsSpectral.isAffineMorphism_endsPushforward_of_isIso`: they are affine over the base
  when the target is.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {K Z W : SSet.{u}} (z : Z ⟶ K) [IsIso z] (p : W ⟶ Z)

/-- The values of pairs along an isomorphism are the values at the points. -/
theorem isIso_pairsPush_fst (T : Over K)
    (hc₀ : pullback.fst (p ≫ z) z ≫ p = pullback.snd (p ≫ z) z) :
    IsIso (pairsPush (pullback.fst (p ≫ z) z) hc₀ T) := by
  have hval : ∀ (n : SimplexCategoryᵒᵖ) (h : (mapOver T.hom (p ≫ z)).obj n),
      ((pairsPush (pullback.fst (p ≫ z) z) hc₀ T).app n h).1 =
        (pullback.fst T.hom z ▷ _) ≫ h.1 := by
    intro n h
    change mappingFibration.cylinderPair T.hom z _ ≫ pairsMap h.1 h.2 z ≫ pullback.fst _ _ = _
    rw [pairsMap, pullback.lift_fst, ← Category.assoc, mappingFibration.cylinderPair_fst']
  suffices ∀ n, Function.Bijective ((pairsPush (pullback.fst (p ≫ z) z) hc₀ T).app n) from by
    have : ∀ n, IsIso ((pairsPush (pullback.fst (p ≫ z) z) hc₀ T).app n) :=
      fun n ↦ (isIso_iff_bijective _).2 (this n)
    exact NatIso.isIso_of_isIso_app _
  refine fun n ↦ ⟨fun a b h ↦ Subtype.ext ?_, fun g ↦ ?_⟩
  · rw [← cancel_epi (pullback.fst T.hom z ▷ SSet.stdSimplex.obj n.unop)]
    exact (hval n a).symm.trans ((congrArg Subtype.val h).trans (hval n b))
  · refine ⟨⟨(inv (pullback.fst T.hom z) ▷ _) ≫ g.1, ?_⟩, Subtype.ext ?_⟩
    · rw [Category.assoc, ← Category.assoc g.1, g.2, Category.assoc,
        ← pullback.condition, whiskerRight_fst_assoc, IsIso.inv_hom_id_assoc]
    · refine (hval n _).trans ?_
      rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, MonoidalCategory.id_whiskerRight,
        Category.id_comp]

/-- **Sections along an isomorphism are values.**  The target is equivalent over the base to the
sections. -/
theorem exists_isEquivalence_endsPushforward_of_isIso [SSet.Quasicategory K]
    (hp : SSet.leftFibrations p) :
    ∃ φ : Over.mk (p ≫ z) ⟶ endsPushforward z p, IsEquivalence φ.left := by
  have hm : SSet.leftFibrations (p ≫ z) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u}.rlp _ _ hp
      (MorphismProperty.of_isIso SSet.leftHornInclusions.{u}.rlp z)
  have hc₀ : pullback.fst (p ≫ z) z ≫ p = pullback.snd (p ≫ z) z := by
    rw [← cancel_mono z, Category.assoc, pullback.condition]
  obtain ⟨c, hc, hcc⟩ := exists_triples_extension hm (pullback.fst (p ≫ z) z) hc₀
  let φ := endsPushforward.lift (Over.mk (p ≫ z)) c hc
  have hφ : φ.left ≫ (endsPushforward z p).hom = p ≫ z := Over.w φ
  have hy : ∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (triplesPush c hc (Over.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K))) := by
    intro y
    let q : (Δ[0] : SSet.{u}) ⟶ K := SSet.const y
    let e : arrowTriples q z ⟶ arrowPairs q := pullback.fst _ _
    have he : constTriple q z ≫ e = pullback.fst q z ≫ constPair q := by
      refine pullback.hom_ext ?_ ?_
      · rw [constPair, Category.assoc, Category.assoc, pullback.lift_fst]
        exact (mappingFibration.constTriple_point q z).trans (Category.comp_id _).symm
      · rw [constPair, Category.assoc, Category.assoc, pullback.lift_snd]
        exact mappingFibration.constTriple_arrow q z
    have hla : SSet.leftAnodyne (constTriple q z) :=
      (SSet.leftAnodyne.cancel_right_of_respectsIso _ e).1
        (he ▸ (SSet.leftAnodyne.cancel_left_of_respectsIso _ _).2 (leftAnodyne_constPair q))
    have := mono_constPair q
    have : Mono (constTriple q z) := by
      have : Mono (constTriple q z ≫ e) := he ▸ mono_comp _ _
      exact mono_of_mono _ e
    refine (hp.isWeakEquivalence_precomp _ hla
      (mappingFibration.constTriple_end q z)).of_comp_right ?_
    refine cast (congrArg _ (triplesPush_precomp_constTriple c hc (Over.mk q)).symm) ?_
    simp only [hcc]
    have := isIso_pairsPush_fst z p (Over.mk q) hc₀
    exact HigherCat.isWeakEquivalence_of_isIso _
  have hE := endsPushforward.leftFibrations_hom (z := z) hp
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩⟩ :=
    hm.exists_inverse_over hE φ.left hφ fun y ↦ by
      refine (HigherCat.isWeakEquivalence_of_isIso
        (mapOver.pointIso (p ≫ z) y).hom).of_comp_left ?_
      rw [← mapOver.pointIso_hom_naturality]
      exact ((HigherCat.isWeakEquivalence_of_isIso (endsPushforward.curriedMap z p
        (Over.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K)))).of_comp_right (hy y)).comp
          (HigherCat.isWeakEquivalence_of_isIso _)
  have : SSet.Quasicategory (Over.mk (p ≫ z)).left := quasicategory_of_leftFibrations hm
  have : SSet.Quasicategory W := quasicategory_of_leftFibrations hm
  have : SSet.Quasicategory (endsPushforward z p).left := quasicategory_of_leftFibrations hE
  exact ⟨φ, inferInstance, inferInstance, g,
    (hm.areNaturallyEquivalent_of_homotopy Φ hΦ hΦ₀ hΦ₁).symm,
    (hE.areNaturallyEquivalent_of_homotopy Ψ hΨ hΨ₀ hΨ₁).symm⟩

/-- **Sections along an isomorphism are affine** over the base when the target is. -/
theorem isAffineMorphism_endsPushforward_of_isIso [SSet.Quasicategory K]
    (hp : SSet.leftFibrations p) (h : IsAffineMorphism (p ≫ z)) :
    IsAffineMorphism (endsPushforward z p).hom := by
  obtain ⟨φ, hφ⟩ := exists_isEquivalence_endsPushforward_of_isIso z p hp
  exact IsAffineMorphism.of_isEquivalence_comp ((Over.w φ).symm ▸ h) hφ

end LanglandsSpectral

end
