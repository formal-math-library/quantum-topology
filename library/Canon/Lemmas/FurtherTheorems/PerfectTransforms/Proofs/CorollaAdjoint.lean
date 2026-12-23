import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExchangeOfGenerators

/-!
# Right adjoints over the corolla without presentability

A symmetric monoidal functor whose underlying functor has a right adjoint has one over the corolla
of the monoidal infinity-categories, preserving small colimits with it when the target of the right
adjoint is cocomplete.  So values of right adjoints go to values of right adjoints along a square
with base change; for sheaves on arbitrary prestacks no presentability is known.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_adjunction_corolla`: right adjoints.
* `FurtherTheorems.PerfectTransforms.isRightAdjointValue_map_of_exchange`: their values.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace FurtherTheorems.PerfectTransforms

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)
  {h : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal D.proj}
  (hh : h ≫ associativeMonoidal D.proj = associativeMonoidal C.proj)
  (hhf : h ≫ Limits.pullback.fst D.proj (NDelta.cut 1) =
    Limits.pullback.fst C.proj (NDelta.cut 1) ≫ f)

include hhf in
/-- The monoidal functor of a symmetric monoidal functor has over the corolla a right adjoint when
the underlying functor has one, preserving small colimits with it. -/
theorem exists_adjunction_corolla
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G)
    [hC₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})]
    [hD₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u})] :
    ∃ G' : (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩, Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap h hh (NDelta.corolla 1)) :
          (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩) G') ∧
      (SSet.IsCocomplete.{w} (underlying C.proj : SSet.{u}) →
        SSet.PreservesSmallColimits.{w} G.hom → SSet.PreservesSmallColimits.{w} G'.hom) := by
  have := C.isSymmetricMonoidal
  have := D.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  have := isIso_associativeUnderlying D.proj
  have : Quasicategory (underlying C.proj : SSet.{u}) := (underlyingQCat C).property
  have : Quasicategory (underlyingQCat C).obj := (underlyingQCat C).property
  have : Quasicategory (underlying D.proj : SSet.{u}) := (underlyingQCat D).property
  let ΦC : (⟨_, hC₀⟩ : QCat.{u}) ⟶ underlyingQCat C :=
    ObjectProperty.homMk (associativeUnderlying C.proj)
  let ΦD : (⟨_, hD₀⟩ : QCat.{u}) ⟶ underlyingQCat D :=
    ObjectProperty.homMk (associativeUnderlying D.proj)
  have hΦC : InfinityCat.IsEquivalence ΦC.hom :=
    isEquivalence_of_isIso (associativeUnderlying C.proj)
  have hΦD : InfinityCat.IsEquivalence ΦD.hom :=
    isEquivalence_of_isIso (associativeUnderlying D.proj)
  obtain ⟨G', hG'a, hG'⟩ := exists_rightAdjoint_square (ObjectProperty.homMk
    (fibreMap h hh (NDelta.corolla 1)) : (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩) adj hΦC hΦD
    (fibreMap_associativeUnderlying hf hh hhf ▸ areNaturallyEquivalent_refl _)
  exact ⟨G', hG'a, fun hC hG => preservesSmallColimits_of_comp_isEquivalence hΦC
    (preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hasColimitsOfShape_of_isCocomplete hC hK)
      (PresentableObj.preservesSmallColimits_comp hΦD.preservesSmallColimits hG) hG'.symm)⟩

variable {P T P' T' : SymmetricMonoidalInfinityCategory.{u}} {cf : P.total ⟶ T.total}
  {a : P.total ⟶ P'.total} {b : T.total ⟶ T'.total} {c' : P'.total ⟶ T'.total}
  (hcf : IsSymmetricMonoidalFunctor P T cf) (ha : IsSymmetricMonoidalFunctor P P' a)
  (hb : IsSymmetricMonoidalFunctor T T' b) (hc' : IsSymmetricMonoidalFunctor P' T' c')
  {hC : associativeMonoidalTotal P.proj ⟶ associativeMonoidalTotal T.proj}
  {hC' : associativeMonoidalTotal P'.proj ⟶ associativeMonoidalTotal T'.proj}
  {v : associativeMonoidalTotal P.proj ⟶ associativeMonoidalTotal P'.proj}
  {k : associativeMonoidalTotal T.proj ⟶ associativeMonoidalTotal T'.proj}
  {h : hC ≫ associativeMonoidal T.proj = associativeMonoidal P.proj}
  {h' : hC' ≫ associativeMonoidal T'.proj = associativeMonoidal P'.proj}

/-- **Values of right adjoints along a square with base change on underlying categories.** -/
theorem isRightAdjointValue_map_of_exchange
    (hCc : hC ≫ Limits.pullback.fst T.proj (NDelta.cut 1) =
      Limits.pullback.fst P.proj (NDelta.cut 1) ≫ cf)
    (hCc' : hC' ≫ Limits.pullback.fst T'.proj (NDelta.cut 1) =
      Limits.pullback.fst P'.proj (NDelta.cut 1) ≫ c')
    (hv : v ≫ associativeMonoidal P'.proj = associativeMonoidal P.proj)
    (hk : k ≫ associativeMonoidal T'.proj = associativeMonoidal T.proj)
    (hva : v ≫ Limits.pullback.fst P'.proj (NDelta.cut 1) =
      Limits.pullback.fst P.proj (NDelta.cut 1) ≫ a)
    (hkb : k ≫ Limits.pullback.fst T'.proj (NDelta.cut 1) =
      Limits.pullback.fst T.proj (NDelta.cut 1) ≫ b)
    (hsq : hC ≫ k = v ≫ hC')
    {Gc : underlyingQCat T ⟶ underlyingQCat P}
    (adjc : InfinityCat.Adjunction (underlyingFunctor hcf) Gc)
    {Gc' : underlyingQCat T' ⟶ underlyingQCat P'}
    (adjc' : InfinityCat.Adjunction (underlyingFunctor hc') Gc')
    (hex : IsExchangeEquivalence adjc adjc' (underlyingFunctor ha) (underlyingFunctor hb)
      (fst _ Δ[1] ≫ (underlyingFunctor ha ≫ underlyingFunctor hc').hom))
    {c : associativeMonoidalTotal P.proj _⦋0⦌} {e : associativeMonoidalTotal T.proj _⦋1⦌}
    (he : IsRightAdjointValue hC h c e) :
    IsRightAdjointValue hC' h' (v.app _ c) (k.app _ e) := by
  have := P.isSymmetricMonoidal
  have := T.isSymmetricMonoidal
  have := P'.isSymmetricMonoidal
  have := T'.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have := (isDeltaMonoidal_associativeMonoidal P.proj).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal T.proj).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal P'.proj).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal T'.proj).isCoCartesianFibration.1
  have hP₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal P.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hT₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal T.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hP₁ : Quasicategory (deltaUnderlying 1 (associativeMonoidal P'.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hT₁ : Quasicategory (deltaUnderlying 1 (associativeMonoidal T'.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying P.proj
  have := isIso_associativeUnderlying T.proj
  have := isIso_associativeUnderlying P'.proj
  have := isIso_associativeUnderlying T'.proj
  obtain ⟨G, ⟨adj⟩, -⟩ := exists_adjunction_corolla.{u} hcf h hCc adjc
  obtain ⟨G', ⟨adj'⟩, -⟩ := exists_adjunction_corolla.{u} hc' h' hCc' adjc'
  have w₀ : fibreMap hC h (NDelta.corolla.{u} 1) ≫ fibreMap k hk (NDelta.corolla 1) =
      fibreMap v hv (NDelta.corolla 1) ≫ fibreMap hC' h' (NDelta.corolla 1) := by
    rw [← cancel_mono (deltaUnderlying 1 (associativeMonoidal T'.proj)).ι]
    simp only [InfinityCat.fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    rw [hsq]
  have eC := fibreMap_associativeUnderlying hcf h hCc
  have eC' := fibreMap_associativeUnderlying hc' h' hCc'
  have ev := fibreMap_associativeUnderlying ha hv hva
  have ek := fibreMap_associativeUnderlying hb hk hkb
  have w : (underlyingFunctor hcf).hom ≫ (underlyingFunctor hb).hom =
      (underlyingFunctor ha).hom ≫ (underlyingFunctor hc').hom := by
    rw [← cancel_epi (associativeUnderlying P.proj), ← reassoc_of% eC, ← ek,
      reassoc_of% w₀, eC', reassoc_of% ev]
  refine IsRightAdjointValue.map_of_isExchangeEquivalence hv hk hsq adj adj' ?_ he
  refine Adjunction.isExchangeEquivalence_of_isIso_square adjc adjc' _ _ w adj adj'
    (ObjectProperty.homMk (fibreMap v hv (NDelta.corolla 1)))
    (ObjectProperty.homMk (fibreMap k hk (NDelta.corolla 1))) w₀
    (inv (associativeUnderlying P.proj)) (inv (associativeUnderlying T.proj))
    (inv (associativeUnderlying P'.proj)) (inv (associativeUnderlying T'.proj)) ?_ ?_ ?_ ?_ hex
  all_goals rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  · exact eC.symm
  · exact eC'.symm
  · exact ev.symm
  · exact ek.symm

end FurtherTheorems.PerfectTransforms
