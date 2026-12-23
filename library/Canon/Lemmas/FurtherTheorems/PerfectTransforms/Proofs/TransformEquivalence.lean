import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EquivalenceOfPerfect
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.FreeAdjunction

/-!
# Integral transforms are equivalences, without conditions on the base

Let `A ⟶ B ⟶ E` and `A ⟶ C ⟶ E` be a commutative square of symmetric monoidal functors, `B`
compactly generated with the dualisable objects as compact ones.  If the functors `A ⟶ B` and
`C ⟶ E` have right adjoints that preserve small colimits and satisfy the projection formula, the
square has invertible exchange maps and tensor products of images from `B` and `C` detect zero
objects, then every integral transform is an equivalence.  Nothing is required of `A`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.14.

## Main results

* `FurtherTheorems.PerfectTransforms.isEquivalence_of_projectionFormulas`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsCompactlyGenerated
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

namespace FurtherTheorems.PerfectTransforms

open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open InfinityCat.leftModuleOfFunctor

variable {A B C E : SymmetricMonoidalInfinityCategory.{u}}
  {af : A.total ⟶ B.total} {ag : A.total ⟶ C.total} {bf : B.total ⟶ E.total}
  {cf : C.total ⟶ E.total} (haf : IsSymmetricMonoidalFunctor A B af)
  (hag : IsSymmetricMonoidalFunctor A C ag) (hbf : IsSymmetricMonoidalFunctor B E bf)
  (hcf : IsSymmetricMonoidalFunctor C E cf)
  {fA : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal B.proj}
  {gA : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal C.proj}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}

/-- **Free generators.**  The right adjoints of free linear functors at compact generators of `B`
are linear, and the values at the unit are dualisable and generate. -/
theorem exists_free_generators_of_projectionFormula
    (hf : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal B.proj) fA)
    (hfA : fA ≫ pullback.fst B.proj (NDelta.cut 1) = pullback.fst A.proj (NDelta.cut 1) ≫ af)
    (hBp : B.IsPresentablySymmetricMonoidal.{w})
    (hBgen : IsCompactlyGenerated.{w} (underlyingSSet B))
    (hBd : ∀ x : (InfinityCat.underlying B.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} ℵ₀ x ↔ IsDualisable B.proj x)
    {Gf : underlyingQCat B ⟶ underlyingQCat A}
    (adjf : InfinityCat.Adjunction (underlyingFunctor haf) Gf)
    (hGf : SSet.PreservesSmallColimits.{w} Gf.hom) (hpff : SatisfiesProjectionFormula haf adjf)
    [hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal A.proj) (𝟙 _))]
    [hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal B.proj) fA)]
    {U : (fibre (associativeMonoidal A.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      (deltaUnderlying 1 (associativeMonoidal A.proj) : SSet.{u})}
    {y : (fibre (associativeMonoidal A.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal A.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor (associativeMonoidal A.proj)
      (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source (associativeMonoidal A.proj) (𝟙 _)).app _ u₀.1 = (U.app _ y).1) :
    ∃ (κ : Type w) (_ : Small.{u} κ) (F : κ → ((⟨_, hM⟩ : QCat.{u}) ⟶ ⟨_, hN⟩))
      (G : κ → ((⟨_, hN⟩ : QCat.{u}) ⟶ ⟨_, hM⟩)) (adj : ∀ i, InfinityCat.Adjunction (F i) (G i))
      (hl : ∀ i, IsLinearAdjunction (associativeMonoidal A.proj) (toAlgebra _ (𝟙 _))
        (toAlgebra _ fA) (adj i)),
      (∀ i, SSet.PreservesSmallColimits.{w} (hl i).2.1.underlying) ∧
      (∀ i, IsDualisable B.proj ((associativeUnderlying B.proj).app _
        ((fibreSource hf.1 0).app _ ((hl i).1.underlying.app _ u₀)))) ∧
      GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
        (Set.range fun i => (hl i).1.underlying.app _ u₀) := by
  have := A.isSymmetricMonoidal
  have := B.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have hqA := isDeltaMonoidal_associativeMonoidal A.proj
  have hqB := isDeltaMonoidal_associativeMonoidal B.proj
  have := hqA.isCoCartesianFibration.1
  have := hqB.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (InfinityCat.underlying B.proj : SSet.{u}) := (underlyingQCat B).property
  have := (hf.isLeftTensored_module hqA hqB).isCoCartesianFibration.1
  have hTU : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal B.proj) fA) : SSet.{u}) := quasicategory_fibre _ _
  have := isIso_associativeUnderlying B.proj
  have hS := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hqA hqB hf)
  have hΦ := isEquivalence_of_isIso (associativeUnderlying B.proj)
  have hgen : IsCompactlyGenerated.{w} (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal B.proj) fA) : SSet.{u}) :=
    ⟨hTU, (hS.isPresentableRelativeTo_iff _).2 ((hΦ.isPresentableRelativeTo_iff _).2 hBgen.2)⟩
  have hcpt : ∀ m, IsCardinalCompact.{w} ℵ₀ m ↔ IsDualisable B.proj
      ((associativeUnderlying B.proj).app _ ((fibreSource hf.1 0).app _ m)) := fun m =>
    (hS.isCardinalCompact_iff _ m).symm.trans ((hΦ.isCardinalCompact_iff _ _).symm.trans (hBd _))
  obtain ⟨S, hSsmall, hSc, hSgen⟩ := hgen.exists_generatesUnderColimits
  obtain ⟨T, hT⟩ : ∃ T, B.IsTensorProduct T := by
    obtain ⟨⟨_, -⟩, -⟩ := id hBp
    exact B.exists_isTensorProduct_of_isPresentable
  let e := equivShrink.{w} S
  choose F G hF hG adj hl hGc hFc using fun i =>
    exists_free_linearAdjunction_of_projectionFormula haf hf hfA hBp hBgen
      (fun x hx => (hBd x).1 hx) hT adjf hGf hpff ((hcpt _).1 (hSc _ (e.symm i).2))
  have hval : ∀ i, ∃ v : Edge ((hl i).1.underlying.app _ u₀) (e.symm i).1, IsInvertibleEdge v :=
    fun i => hf.exists_invertibleEdge_free_unit hqA hqB hU hu hT.isMonoidalProduct (hl i).1
      (hFc i hT.isMonoidalProduct)
  refine ⟨_, small_map e.symm, F, G, adj, hl, hGc, fun i => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hval i
    have := (isInvertibleEdge_iff_isIso_class v).1 hv
    let j := asIso (HomotopyCategory.homMk v.toTruncated)
    exact (hcpt _).1 (isCardinalCompact_of_retract ⟨j.hom, j.inv, j.hom_inv_id⟩
      (hSc _ (e.symm i).2))
  · refine hSgen.of_invertible_edges fun s hs => ?_
    obtain ⟨v, hv⟩ := hval (e ⟨s, hs⟩)
    have hes : (e.symm (e ⟨s, hs⟩)).1 = s := congrArg Subtype.val (e.symm_apply_apply _)
    exact ⟨_, v.ofEq rfl hes, ⟨e ⟨s, hs⟩, rfl⟩, isInvertibleEdge_of_edge_eq (f := v) rfl hv⟩

/-- **Integral transforms are equivalences**, without conditions on the base. -/
theorem isEquivalence_of_projectionFormulas
    (hf : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal B.proj) fA)
    (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) gA)
    (hhB : IsMonoidalFunctor (associativeMonoidal B.proj) (associativeMonoidal E.proj) hB)
    (hhC : IsMonoidalFunctor (associativeMonoidal C.proj) (associativeMonoidal E.proj) hC)
    (hfA : fA ≫ pullback.fst B.proj (NDelta.cut 1) = pullback.fst A.proj (NDelta.cut 1) ≫ af)
    (hgA : gA ≫ pullback.fst C.proj (NDelta.cut 1) = pullback.fst A.proj (NDelta.cut 1) ≫ ag)
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hfg : fA ≫ hB = gA ≫ hC) (hBp : B.IsPresentablySymmetricMonoidal.{w})
    (hCp : C.IsPresentablySymmetricMonoidal.{w}) (hEp : E.IsPresentablySymmetricMonoidal.{w})
    (hEs : IsStableCategory (underlyingSSet E))
    (hBgen : IsCompactlyGenerated.{w} (underlyingSSet B))
    (hBd : ∀ x : (InfinityCat.underlying B.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} ℵ₀ x ↔ IsDualisable B.proj x)
    (hagc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hag).hom)
    (hbfc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hbf).hom)
    {Gf : underlyingQCat B ⟶ underlyingQCat A}
    (adjf : InfinityCat.Adjunction (underlyingFunctor haf) Gf)
    (hGf : SSet.PreservesSmallColimits.{w} Gf.hom) (hpff : SatisfiesProjectionFormula haf adjf)
    {Gc : underlyingQCat E ⟶ underlyingQCat C}
    (adjc : InfinityCat.Adjunction (underlyingFunctor hcf) Gc)
    (hGc : SSet.PreservesSmallColimits.{w} Gc.hom) (hpf : SatisfiesProjectionFormula hcf adjc)
    (hexch : ∀ {g'} (adjg : entryColours hf.1 ⊣ g') {p'} (adjp : colourMap hcf ⊣ p')
      (h : entryColours hg.1 ⋙ colourMap hcf = entryColours hf.1 ⋙ colourMap hbf) x,
      IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom h) x))
    (hdet : ∀ Z : Colours (isOperatorCategory_homotopyIndex E),
      (∀ (m : Colours (isOperatorCategory_homotopyIndex B))
        (n : Colours (isOperatorCategory_homotopyIndex C)),
        (∃ d, Nonempty (ExactPairing m d)) →
          Subsingleton ((colourMap hbf).obj m ⊗ (colourMap hcf).obj n ⟶ Z)) →
      Limits.IsZero Z)
    {Ψ : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} (associativeMonoidal A.proj)
        (toAlgebra (associativeMonoidal B.proj) fA) (toAlgebra (associativeMonoidal C.proj) gA)}
    (hΨ : IsIntegralTransform.{w} (associativeMonoidal A.proj) (associativeMonoidal B.proj)
      fA gA hB hC hhC.1 Ψ) :
    InfinityCat.IsEquivalence Ψ := by
  have := A.isSymmetricMonoidal
  have := B.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := E.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have hp := isDeltaMonoidal_associativeMonoidal A.proj
  have hqB := isDeltaMonoidal_associativeMonoidal B.proj
  have hqC := isDeltaMonoidal_associativeMonoidal C.proj
  have hqE := isDeltaMonoidal_associativeMonoidal E.proj
  have := hp.isCoCartesianFibration.1
  have := hqC.isCoCartesianFibration.1
  have := hqE.isCoCartesianFibration.1
  have hA₁ := (isIsofibration_toAlgebra (f := 𝟙 _) hp.isCoCartesianFibration
    hp.isCoCartesianFibration).1
  have hB₁ := (isIsofibration_toAlgebra (f := fA) hp.isCoCartesianFibration
    hqB.isCoCartesianFibration).1
  have hC₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hE₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying E.proj
  obtain ⟨U, y, u₀, hU, hu⟩ := hp.exists_unit_underlying
  obtain ⟨κ, _, F, G, adj, hl, hGlc, hFd, hgen⟩ :=
    exists_free_generators_of_projectionFormula.{w} haf hf hfA hBp hBgen hBd adjf hGf hpff hU hu
  obtain ⟨T, hT⟩ : ∃ T, E.IsTensorProduct T := by
    obtain ⟨⟨_, -⟩, -⟩ := id hEp
    exact E.exists_isTensorProduct_of_isPresentable
  obtain ⟨S, hSdet, hS⟩ :=
    exists_detectsInvertible_dual_images hbf hcf hf hhB.1 hhC.1 hBb hCc hT hEs hdet
  have hgc := preservesSmallColimits_fibreMap_corolla hag hg.1 hgA hagc
  have hBc := preservesSmallColimits_fibreMap_corolla hbf hhB.1 hBb hbfc
  obtain ⟨φ, hφa, hM, hN, R, a, ha, hR⟩ :=
    exists_moduleMap_rightAdjoint_of_projectionFormula hcf hCc hg hhC adjc hGc hpf
  obtain ⟨_, PC, hCP, hPC, hPCc⟩ := hCp.exists_product
  obtain ⟨_, -, hEP, -, -⟩ := hEp.exists_product
  have hCN := hg.isPresentablyLeftTensored_module hp hCP hgc hPC hPCc
  have hgE : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal E.proj)
      (gA ≫ hC) := ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  let PE := (associativeUnderlying E.proj ⊗ₘ associativeUnderlying E.proj) ≫ T ≫
    (inv (associativeUnderlying E.proj) :
      (InfinityCat.underlying E.proj : SSet.{u}) ⟶ deltaUnderlying 1 (associativeMonoidal E.proj))
  have hPE : IsMonoidalProduct (associativeMonoidal E.proj) PE := hT.isMonoidalProduct
  have hPEc : PreservesColimitsInEachVariable.{w} PE := by
    have := hEp.1.1
    have hi := (isEquivalence_of_isIso (associativeUnderlying E.proj)).preservesSmallColimits
    have hj := (isEquivalence_of_isIso (inv (associativeUnderlying E.proj))).preservesSmallColimits
    exact ((hEp.2 T hT).comp hj).tensorHom_comp hi hi
  obtain ⟨Φ, hΦ, ⟨k, Tf, hk, hTA, hTk, hTl, hΦT⟩, T₀, hΦ₀, hval⟩ :=
    exists_isIntegralTransform_of_linearAdjunction hp hqB hqC hqE hf hg hhB hhC hfg hφa ha hR hBc
      (fun K hK => hEP.hasColimitsOfShape hK) hPE fun K => hPEc.1 K
  have hΦcol := preservesSmallColimits_transform_of_family hp hqB hqE hf hhB hgE hCN
    (fun K hK => hEP.hasColimitsOfShape hK) hPEc.2 hR hΦ₀ hval
  have hΦc : IsConservative Φ := isConservative_transform_of_detectsInvertible hT hp hqB hqC hf hg
    hhB hhC hφa ha hΦ₀ hval hSdet hS
  have : (colourMap hcf).IsLeftAdjoint := isLeftAdjoint_colourFunctor _ adjc
  have : (colourMap haf).IsLeftAdjoint := isLeftAdjoint_colourFunctor _ adjf
  have : (assocColours A).IsEquivalence := isEquivalence_assocColours _
  have : (entryColours hf.1).IsLeftAdjoint :=
    (congrArg CategoryTheory.Functor.IsLeftAdjoint
      (assocColours_comp_colourFunctor haf hf.1 hfA)).mp
        (inferInstanceAs (assocColours A ⋙ colourMap haf).IsLeftAdjoint)
  let adjg := CategoryTheory.Adjunction.ofIsLeftAdjoint (entryColours hf.1)
  let adjp := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hcf)
  refine (isEquivalence_transform_of_generators hp hqC hqE hf hg hhB.1 hgE ha hU hu hT hΦ₀ hval
    hEP.1 hΦcol hΦc hqB hCN (hg.preservesSmallColimits_underlying hp hqC
      (fun _ hK => hCP.hasColimitsOfShape hK) hgc hPC hPCc) hl hGlc
    (fun i => ?_) hgen fun i x b₀ ν hν b w hw => ?_).of_areNaturallyEquivalent
    (hΦ.areNaturallyEquivalent hp hqB hqC hqE hΨ)
  · have h := isDualisable_map (C := B) (D := E) hbf (hFd i)
    have e := congrArg (fun m => m.app _ ((fibreSource hf.1 0).app _
      ((hl i).1.underlying.app _ u₀))) (fibreMap_associativeUnderlying hbf hhB.1 hBb)
    exact (congrArg (fun z => IsDualisable E.proj z) e).mpr h
  · obtain ⟨n', ⟨hpn⟩⟩ := isDualisable_iff_exactPairing.1 (hFd i)
    have : ExactPairing ((markedColours hf.1).obj
      (HomotopyCategory.mk ((hl i).1.underlying.app _ u₀))) n' := hpn
    exact transformFamily.isIso_transpose_freeObject (n' := n') hf hg hhB hhC hbf hcf hBb hCc hfg
      adjg adjp (hexch adjg adjp _) (fun M N => isIso_projectionMapRight _ adjc hpf adjp _ N)
      hU hu (hl i) hφa ha hk hTA hTk hTl hΦT x b₀ ν hν b w hw

end FurtherTheorems.PerfectTransforms
