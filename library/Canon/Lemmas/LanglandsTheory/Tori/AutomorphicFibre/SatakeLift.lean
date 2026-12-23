import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.Equivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# The lift of the half-twisted crystals to the family over the sources of a Satake map

Over the module without labels there are no colours, so the family with the sources of a map as
colours has the fibre of the automorphic family, and the lift of the half-twisted crystals on
bundles is an equivalence.

## Main results

* `LanglandsTheory.isIso_fibreMap_moduleVertex`
* `LanglandsTheory.isEquivalence_moduleVertex_lift`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory AlgebraicGeometry InfinityCat
  DerivedGeometry ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
open LanglandsSpectral (globalProjection)

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The fibres over the module without labels agree**: it has no colours. -/
theorem isIso_fibreMap_moduleVertex
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG) :
    IsIso (fibreMap (p := satakeFamily.proj hχ S) (q := globalAutomorphicFamily.proj χ hχ)
      (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S) rfl moduleVertex) := by
  set θ := fibreMap (p := satakeFamily.proj hχ S) (q := globalAutomorphicFamily.proj χ hχ)
    (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S) rfl moduleVertex
  let X₀ := HeckeActionOperad.algebraPart.obj (HeckeActionOperad.moduleObject.{u + 1} 0)
  obtain ⟨v, hv⟩ : ∃ v : (representationFamily X BG) _⦋0⦌,
      (representationFamily.proj X BG).app _ v = ComposableArrows.mk₀ X₀ :=
    exists_proj_eq_of_card_eq_zero _ _ _ rfl
  let a := (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι
  have hcol : a ≫ globalAutomorphicFamily.keepColours χ hχ ≫ automorphicFamily.proj k H X =
      SSet.const (ComposableArrows.mk₀ X₀) := by
    refine (a ≫= globalAutomorphicFamily.keepColours_proj χ hχ).trans ?_
    refine ((reassoc_of% (fibre_ι_comp (globalAutomorphicFamily.proj χ hχ) moduleVertex))
      (nerveMap HeckeActionOperad.algebraPart)).trans ?_
    erw [SSet.const_comp]
    rfl
  have hsq : a ≫ globalAutomorphicFamily.keepColours χ hχ =
      (SSet.const v : _ ⟶ representationFamily X BG) ≫ S := by
    rw [← cancel_mono (automorphicFamily k H X).ι]
    refine hom_ext_of_card_eq_zero _ _ _ (X := X₀) rfl ?_ ?_
    · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hcol)
    · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((_ ≫= hS).trans ?_))
      rw [SSet.const_comp, hv]
  let m : (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex : SSet.{u + 1}) ⟶
      satakeFamily hχ S := pullback.lift a (SSet.const v) hsq
  have hm : m ≫ satakeFamily.proj hχ S = SSet.const moduleVertex :=
    (pullback.lift_fst_assoc _ _ _ _).trans (fibre_ι_comp _ moduleVertex)
  let ν := SSet.Subcomplex.lift m (range_le_fibre _ _ _ hm)
  have h₁ : ν ≫ θ = 𝟙 _ := by
    rw [← cancel_mono (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι]
    simp only [θ, ν, fibreMap, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.Subcomplex.lift_ι_assoc, Category.id_comp, m, a, pullback.lift_fst]
  have hθ : θ ≫ (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι =
      (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S :=
    SSet.Subcomplex.lift_ι _ _
  refine ⟨ν, ?_, h₁⟩
  rw [← cancel_mono (fibre (satakeFamily.proj hχ S) moduleVertex).ι]
  simp only [ν, Category.assoc, SSet.Subcomplex.lift_ι, Category.id_comp]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst]
    exact hθ
  · rw [Category.assoc, pullback.lift_snd, SSet.comp_const]
    refine hom_ext_of_card_eq_zero _ _ _ (X := X₀) rfl ?_ ?_
    · exact (SSet.const_comp _ _).trans (congrArg _ hv)
    · have hsnd : pullback.snd _ S ≫ representationFamily.proj X BG =
          satakeFamily.proj hχ S ≫ nerveMap HeckeActionOperad.algebraPart :=
        (pullback.snd _ S ≫= hS.symm).trans ((Category.assoc _ _ _).symm.trans
          ((pullback.condition.symm =≫ _).trans ((Category.assoc _ _ _).trans
            ((pullback.fst _ S ≫= globalAutomorphicFamily.keepColours_proj χ hχ).trans
              (Category.assoc _ _ _).symm))))
      refine (Category.assoc _ _ _).trans ((_ ≫= hsnd).trans ?_)
      refine ((reassoc_of% (fibre_ι_comp (satakeFamily.proj hχ S) moduleVertex))
        (nerveMap HeckeActionOperad.algebraPart)).trans ?_
      erw [SSet.const_comp]
      rfl

/-- **The lift over the module without labels is an equivalence.** -/
theorem isEquivalence_moduleVertex_lift
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
    [InnerFibration (globalProjection χ hχ)]
    {e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex}
    (he : e ≫ (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫
        (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι) :
    InfinityCat.IsEquivalence e := by
  have := isIso_fibreMap_moduleVertex (hχ := hχ) hS
  set θ := fibreMap (p := satakeFamily.proj hχ S) (q := globalAutomorphicFamily.proj χ hχ)
    (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S) rfl moduleVertex
  have h : e ≫ θ = globalAutomorphicFamily.fromBunSheaves χ hχ := by
    refine (cancel_mono (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι).1 ?_
    exact (Category.assoc _ _ _).trans ((_ ≫= SSet.Subcomplex.lift_ι _ _).trans he)
  have hF := isEquivalence_fromBunSheaves χ hχ
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex : SSet.{u + 1}) :=
    hF.2.1
  have := quasicategory_of_iso (asIso θ).symm
  exact IsEquivalence.of_comp_right (isEquivalence_of_isIso θ) (h ▸ hF)

end LanglandsTheory

end
