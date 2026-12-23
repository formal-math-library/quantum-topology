import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationFibre
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.DiscSlices
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.FamilyModel
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.FibreComparison

/-!
# The dilatation is universal among extensions of a family

Over a cell extension `A` of `R` let a family of maps out of the Koszul algebra of `g` be
restriction along `β : E ⟶ A[e]`.  Its dilatation carries an extension of the family to the disc,
and this is universal at representables.

## Main results

* `LanglandsSpectral.Dilatation.discExtend_act_discPairs`
* `LanglandsSpectral.Dilatation.isWeakEquivalence_extensionMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial
  SimplicialCategory HomotopicalAlgebra DerivedGeometry DerivedGeometry.CellExtension CommDGAlgCat
  CoherentNerve InfinityCat InfinityCat.KanExtensions InfinityCat.mappingFibration
  SSet.ArrowRetraction
open SSet.modelCategoryQuillen
open LanglandsSpectral.SliceNerve
open LanglandsSpectral.MappingFamilies

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k]

/-- Composites of maps carry a cycle to the image of its image. -/
theorem zeroCyclesMap_comp_eq {A B C : CommDGAlgCat.{u} k} {f : A ⟶ B} {f' : B ⟶ C}
    {a : zeroCycles A} {b : zeroCycles B} (h : zeroCyclesMap f a = b) :
    zeroCyclesMap (f ≫ f') a = zeroCyclesMap f' b := by
  subst h
  exact Subtype.ext rfl

variable [Algebra ℚ k] {R A X : (semifreeAlgebras k).Obj} {g : zeroCycles R.1} (ι : R.1 ⟶ A.1)
  {gA : zeroCycles A.1} (hι : zeroCyclesMap ι g = gA) (x : A.1 ⟶ X.1) {gX : zeroCycles X.1}
  (hx : zeroCyclesMap x gA = gX)

/-- The pairs of a map out of an extension, seen in the discs. -/
theorem discExtend_act_discPairs (P : CellExtension A.1) :
    (underSlice (discObj X gX) ◁ discExtend x hx P) ≫ act (extensionDisc gA P) (discObj X gX) ≫
        discPairs (X := semifreeTotal P) (ι ≫ P.incl) (zeroCyclesMap_comp_eq hι) =
      (discPairs (ι ≫ x) ((zeroCyclesMap_comp_eq hι).trans hx) ▷ _) ≫
        (pullback (sliceOver (ι ≫ x)).hom (discOver g).hom ◁
          (sliceMaps (homOfMap (X := A) (Y := semifreeTotal P) P.incl) (homOfMap x) ≫
            mapOver.forgetLift (sliceOverMap (Y := semifreeTotal P) ι P.incl).left
              (Over.w (sliceOverMap (Y := semifreeTotal P) ι P.incl)) (sliceOverMap ι x).left
                (Over.w (sliceOverMap ι x)))) ≫
          evaluationPair (sliceOver (ι ≫ x)) := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, evaluationPair_fst]
    rw [discPairs, pullback.lift_fst, act_restrictSlice,
      ← MonoidalCategory.whiskerLeft_comp_assoc, discExtend_discIncl,
      MonoidalCategory.whiskerLeft_comp_assoc, ← restrictSlice_act, whisker_exchange_assoc,
      whisker_exchange_assoc, ← comp_whiskerRight_assoc, discPairs, pullback.lift_fst,
      ← whisker_exchange_assoc]
    have key : (underSlice X ◁ (sliceMaps (homOfMap (X := A) (Y := semifreeTotal P) P.incl)
        (homOfMap x) ≫ mapOver.forgetLift (sliceOverMap (Y := semifreeTotal P) ι P.incl).left
          (Over.w (sliceOverMap (Y := semifreeTotal P) ι P.incl)) (sliceOverMap ι x).left
            (Over.w (sliceOverMap ι x)))) ≫ mapOver.ev (sliceOver (ι ≫ x)).hom
              (sliceOver (X := semifreeTotal P) (ι ≫ P.incl)).hom =
        (underSlice X ◁ pullback.fst _ _) ≫ act (semifreeTotal P) X := by
      refine ((congrArg (· ≫ mapOver.ev _ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
        (Category.assoc _ _ _)).trans ?_
      exact (congrArg (_ ≫ ·) (mapOver.whiskerLeft_curry_ev _ _ _ _)).trans
        (whiskerLeft_sliceMaps_ev _ _)
    exact (whisker_exchange_assoc _ _ _).trans
      (congrArg (restrictSlice (homOfMap (X := X) (Y := discObj X gX) (discIncl gX)) ▷
        homFibre (homOfMap (X := A) (Y := semifreeTotal P) P.incl) (homOfMap x) ≫ ·) key.symm)
  · simp only [Category.assoc, evaluationPair_snd, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc]
    rw [discPairs, pullback.lift_snd, discPairs, pullback.lift_snd,
      ← restrictSlice_homOfMap_comp (X := discObj R g) (Y := discObj A gA)
        (Z := extensionDisc gA P) (discMap_comp hι rfl (zeroCyclesMap_comp_eq hι)),
      ← Category.assoc (act _ _), act_restrictSlice, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, discExtend_discMap,
      show (underSlice (discObj X gX) ◁ SSet.const (CoherentNerve.mapVertex (homOfMap
          (X := discObj A gA) (Y := discObj X gX) (discMap x hx)))) =
        lift (fst _ (homFibre (homOfMap (X := A) (Y := semifreeTotal P) P.incl) (homOfMap x)))
          (SSet.const (CoherentNerve.mapVertex (homOfMap (X := discObj A gA) (Y := discObj X gX)
            (discMap x hx)))) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const]),
      ← Category.assoc (lift _ _), act_const, Category.assoc,
      restrictSlice_homOfMap_comp (X := discObj R g) (Y := discObj A gA) (Z := discObj X gX)
        (discMap_comp hι hx ((zeroCyclesMap_comp_eq hι).trans hx))]

variable {E : CellExtension R.1} {W : Over (underSlice R)}
  (ε : sliceOver (X := semifreeTotal E) E.incl ⟶ W) {β : E.total ⟶ (oneCell gA.2.1 gA.2.2).total}
  (hβ : E.incl ≫ β = (ι ≫ discIncl gA) ≫ toKoszul gA)
  {ψ : (discCells hβ).total ⟶ disc (zeroCyclesMap (extension hβ).incl gA)}
  (hψ₁ : (discCells hβ).incl ≫ ψ = discMap (extension hβ).incl rfl)

include hψ₁ in
theorem incl_fromCells_comp :
    E.incl ≫ fromCells (isSplitQuotient_toKoszul gA) E hβ ≫ ψ =
      (ι ≫ (extension hβ).incl) ≫ discIncl (zeroCyclesMap (extension hβ).incl gA) := by
  rw [← Category.assoc, incl_fromCells, Category.assoc, hψ₁, Category.assoc, discIncl_discMap,
    ← Category.assoc]

variable {φ : pullback (sliceOver (X := semifreeTotal (extension hβ))
    (ι ≫ (extension hβ).incl)).hom (discOver g).hom ⟶ W.left}
  (hφ : discPairs (X := semifreeTotal (extension hβ)) (ι ≫ (extension hβ).incl)
      (zeroCyclesMap_comp_eq hι) ≫ φ =
    restrictSlice (homOfMap (X := semifreeTotal E) (Y := extensionDisc gA (extension hβ))
      (fromCells (isSplitQuotient_toKoszul gA) E hβ ≫ ψ)) ≫ ε.left)

include ε hψ₁ hφ in
/-- The extension lies over the base. -/
theorem extensionFamily_hom :
    φ ≫ W.hom = pullback.snd _ _ ≫ (discOver g).hom := by
  have := isIso_discPairs (X := semifreeTotal (extension hβ)) (ι ≫ (extension hβ).incl)
    (zeroCyclesMap_comp_eq hι)
  rw [← cancel_epi (discPairs (X := semifreeTotal (extension hβ)) (ι ≫ (extension hβ).incl)
    (zeroCyclesMap_comp_eq hι)), reassoc_of% hφ, Over.w ε, discPairs, pullback.lift_snd_assoc]
  exact (restrictSlice_homOfMap_comp (X := R) (Y := semifreeTotal E)
    (Z := extensionDisc gA (extension hβ)) (incl_fromCells_comp ι hβ hψ₁)).trans
    (restrictSlice_homOfMap_comp (X := R) (Y := discObj R g)
      (Z := extensionDisc gA (extension hβ)) (discIncl_discMap _)).symm

variable {σ : sliceOver ι ⟶ mappingFibration (koszulOver g) W}
  (hσ : koszulPairs ι hι ≫ familyEval σ =
    restrictSlice (homOfMap (X := semifreeTotal E) (Y := koszulCellObj A gA) β) ≫ ε.left)

include hψ₁ hφ hσ in
/-- **The extension restricts to the family.** -/
theorem extensionFamily_pairsEnd :
    pairsEnd (quotientEnd g) _ ≫ φ =
      pairsMap (sliceOverMap (Y := semifreeTotal (extension hβ)) ι (extension hβ).incl).left
          (Over.w (sliceOverMap (Y := semifreeTotal (extension hβ)) ι (extension hβ).incl))
          (koszulOver g).hom ≫ familyEval σ := by
  have := isIso_koszulPairs (X := semifreeTotal (extension hβ)) (ι ≫ (extension hβ).incl)
    (zeroCyclesMap_comp_eq hι)
  rw [← cancel_epi (koszulPairs (X := semifreeTotal (extension hβ)) (ι ≫ (extension hβ).incl)
    (zeroCyclesMap_comp_eq hι)), reassoc_of% koszulPairs_pairsEnd, hφ,
    reassoc_of% koszulPairs_pairsMap (Y := semifreeTotal (extension hβ)) ι hι
      (extension hβ).incl rfl (zeroCyclesMap_comp_eq hι), hσ]
  refine (Category.assoc _ _ _).symm.trans
    (Eq.trans (congrArg (· ≫ ε.left) ?_) (Category.assoc _ _ _))
  refine (restrictSlice_homOfMap_comp (X := semifreeTotal E)
    (Y := extensionDisc gA (extension hβ))
    (Z := koszulCellObj (semifreeTotal (extension hβ)) (zeroCyclesMap (extension hβ).incl gA))
    ((Category.assoc _ _ _).trans (fromCells_comp_quotient (isSplitQuotient_toKoszul gA) E hβ
      (isSplitQuotient_toKoszul _) (discMap_discVar rfl) (discMap_toKoszul rfl) ψ hψ₁))).trans ?_
  exact (restrictSlice_homOfMap_comp (X := semifreeTotal E) (Y := koszulCellObj A gA)
    (Z := koszulCellObj (semifreeTotal (extension hβ)) (zeroCyclesMap (extension hβ).incl gA))
    rfl).symm

include hψ₁ hφ hσ hx in
/-- **The extension is universal at representables.** -/
theorem isWeakEquivalence_extensionMap (hW : SSet.leftFibrations W.hom)
    (hε : IsStronglyInitial (ε.left.app _ (sliceVertex (𝟙 (semifreeTotal E)))))
    (hψ₂ : ψ ≫ collapse _ = (discCells hβ).pushHom (collapse gA))
    (h₁ : φ ≫ W.hom = pullback.snd _ _ ≫ (discOver g).hom)
    (h₂ : pairsEnd (quotientEnd g) _ ≫ φ =
      pairsMap (sliceOverMap (Y := semifreeTotal (extension hβ)) ι (extension hβ).incl).left
          (Over.w (sliceOverMap (Y := semifreeTotal (extension hβ)) ι (extension hβ).incl))
          (koszulOver g).hom ≫ familyEval σ) :
    HigherCat.IsWeakEquivalence (extensionMap (j := quotientEnd g) (σ := σ) (sliceOverMap ι x)
      (sliceOverMap (Y := semifreeTotal (extension hβ)) ι (extension hβ).incl) φ h₁ h₂) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  let gB := zeroCyclesMap (extension hβ).incl gA
  let hιx : zeroCyclesMap (ι ≫ x) g = gX := (zeroCyclesMap_comp_eq hι).trans hx
  let i := homOfMap (X := R) (Y := semifreeTotal E) E.incl
  let a := homOfMap (X := A) (Y := semifreeTotal (extension hβ)) (extension hβ).incl
  let vX : R.1 ⟶ disc gX := (ι ≫ x) ≫ discIncl gX
  let v' : R.1 ⟶ (oneCell gX.2.1 gX.2.2).total := vX ≫ toKoszul gX
  let qX := homOfMap (X := discObj X gX) (Y := koszulCellObj X gX) (toKoszul gX)
  have hu' : homOfMap (X := R) (Y := discObj X gX) vX ≫ qX =
      homOfMap (X := R) (Y := koszulCellObj X gX) v' := homOfMap_comp_eq rfl
  have hi : SSet.leftFibrations (restrictSlice i) := leftFibrations_restrictSlice_incl E
  have ha : SSet.leftFibrations (restrictSlice a) :=
    leftFibrations_restrictSlice_incl (R := A) (extension hβ)
  have := fibration_preHom (A := R) E (discObj X gX)
  have := fibration_preHom (A := R) E (koszulCellObj X gX)
  have := fibration_preHom (A := A) (extension hβ) X
  have := isIso_discPairs (ι ≫ x) hιx
  have := isIso_koszulPairs (ι ≫ x) hιx
  let χN := discPairs (ι ≫ x) hιx
  let χK := koszulPairs (ι ≫ x) hιx
  have hN : inv χN ≫ restrictSlice (homOfMap (X := R) (Y := discObj X gX) vX) =
      pullback.snd _ _ ≫ (discOver g).hom := by
    rw [IsIso.inv_comp_eq]
    simp only [χN, discPairs, pullback.lift_snd_assoc]
    exact (restrictSlice_homOfMap_comp (X := R) (Y := discObj R g) (Z := discObj X gX)
      (discIncl_discMap hιx)).symm
  have hK : inv χK ≫ restrictSlice (homOfMap (X := R) (Y := koszulCellObj X gX) v') =
      pullback.snd _ _ ≫ (koszulOver g).hom := by
    rw [IsIso.inv_comp_eq]
    simp only [χK, koszulPairs, pullback.lift_snd_assoc]
    refine (restrictSlice_homOfMap_comp (X := R) (Y := koszulCellObj R g)
      (Z := koszulCellObj X gX) ?_).symm
    exact (incl_oneCellMap (ι ≫ x) g.2.1 g.2.2 gX.2.1 gX.2.2
      (congrArg Subtype.val hιx :)).trans
        ((congrArg ((ι ≫ x) ≫ ·) (discIncl_toKoszul gX).symm).trans (Category.assoc _ _ _).symm)
  let ΘN := sliceMaps i (homOfMap (X := R) (Y := discObj X gX) vX) ≫
    mapOver.postcomp _ ε.left (Over.w ε) ≫ mapOver.precomp (inv χN) hN W.hom
  let ΘK := sliceMaps i (homOfMap (X := R) (Y := koszulCellObj X gX) v') ≫
    mapOver.postcomp _ ε.left (Over.w ε) ≫ mapOver.precomp (inv χK) hK W.hom
  have hΘN : HigherCat.IsWeakEquivalence ΘN := by
    have := isIso_precomp (inv χN) hN W.hom
    exact (isWeakEquivalence_sliceMaps i _ hi).comp
      ((isWeakEquivalence_postcomp_of_isStronglyInitial hi hW ε.left (Over.w ε)
        (isStronglyInitial_sliceVertex_id _) hε _).comp (HigherCat.isWeakEquivalence_of_isIso _))
  have hΘK : HigherCat.IsWeakEquivalence ΘK := by
    have := isIso_precomp (inv χK) hK W.hom
    exact (isWeakEquivalence_sliceMaps i _ hi).comp
      ((isWeakEquivalence_postcomp_of_isStronglyInitial hi hW ε.left (Over.w ε)
        (isStronglyInitial_sliceVertex_id _) hε _).comp (HigherCat.isWeakEquivalence_of_isIso _))
  have hf : homFibrePost i qX hu' ≫ ΘK =
      ΘN ≫ mapOver.precomp (pairsEnd (quotientEnd g) (sliceOver (ι ≫ x)))
        (pairsEnd_hom _ _) W.hom := by
    simp only [ΘK, ΘN, Category.assoc]
    rw [← Category.assoc (homFibrePost i qX hu'), ← sliceMaps_precomp, Category.assoc,
      ← Category.assoc (mapOver.precomp (restrictSlice qX) _ _), ← mapOver.postcomp_precomp,
      Category.assoc, precomp_comp, precomp_comp]
    congr 3
    rw [IsIso.eq_comp_inv, Category.assoc, IsIso.inv_comp_eq]
    exact (koszulPairs_pairsEnd (ι ≫ x) hιx).symm
  let c : E.total ⟶ (oneCell gX.2.1 gX.2.2).total :=
    β ≫ oneCellMap x gA.2.1 gA.2.2 gX.2.1 gX.2.2 (congrArg Subtype.val hx :)
  have hc : E.incl ≫ c = v' := by
    rw [← Category.assoc, hβ, Category.assoc, ← discMap_toKoszul hx, ← Category.assoc,
      Category.assoc ι, discIncl_discMap, ← Category.assoc ι]
  let b : (Δ[0] : SSet.{u + 1}) ⟶ homFibre i (homOfMap (X := R) (Y := koszulCellObj X gX) v') :=
    pullback.lift (SSet.const (CoherentNerve.mapVertex (homOfMap (X := semifreeTotal E)
      (Y := koszulCellObj X gX) c))) (𝟙 _) (by
        rw [const_preHom, Category.id_comp, homOfMap_comp_eq hc])
  have hb : b ≫ ΘK = 𝟙 _ ≫ familyPoint σ (sliceOverMap ι x) := by
    refine mapOver.hom_ext _ _ ?_
    simp only [ΘK, familyPoint, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, mapOver.whiskerLeft_precomp_ev, mapOver.whiskerLeft_curry_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_postcomp_ev]
    rw [reassoc_of% whiskerLeft_sliceMaps_ev, ← MonoidalCategory.whiskerLeft_comp_assoc,
      pullback.lift_fst, ← Category.assoc (underSlice _ ◁ _),
      show (underSlice (koszulCellObj X gX) ◁ SSet.const (CoherentNerve.mapVertex (homOfMap
          (X := semifreeTotal E) (Y := koszulCellObj X gX) c))) =
        lift (fst _ (Δ[0] : SSet.{u + 1})) (SSet.const (CoherentNerve.mapVertex (homOfMap
          (X := semifreeTotal E) (Y := koszulCellObj X gX) c))) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const]),
      act_const, Category.assoc, whiskerRight_fst_assoc]
    refine congrArg (fst _ _ ≫ ·) ((IsIso.inv_comp_eq _).2 ?_)
    rw [reassoc_of% koszulPairs_pairsMap ι hι x hx hιx, hσ, ← Category.assoc]
    exact congrArg (· ≫ ε.left) (restrictSlice_homOfMap_comp (X := semifreeTotal E)
      (Y := koszulCellObj A gA) (Z := koszulCellObj X gX) rfl).symm
  let fcψ := homOfMap (X := semifreeTotal E) (Y := extensionDisc gA (extension hβ))
    (fromCells (isSplitQuotient_toKoszul gA) E hβ ≫ ψ)
  let ν : homFibre a (homOfMap x) ⟶ homFibre i (homOfMap (X := R) (Y := discObj X gX) vX) :=
    pullback.lift (discExtend x hx (extension hβ) ≫ preHom fcψ _) (pullback.snd _ _) (by
      have e : i ≫ fcψ = homOfMap (X := R) (Y := discObj A gA) (ι ≫ discIncl gA) ≫
          extensionDiscMap gA (extension hβ) := by
        refine (homOfMap_comp_eq ((incl_fromCells_comp ι hβ hψ₁).trans ?_)).trans
          (homOfMap_comp (X := R) (Y := discObj A gA) _ _)
        rw [Category.assoc, Category.assoc, discIncl_discMap]
      rw [Category.assoc, ← preHom_comp, e, preHom_comp, ← Category.assoc, discExtend_discMap,
        const_preHom, SSet.comp_const]
      refine congrArg (fun v => SSet.const (CoherentNerve.mapVertex v)) (homOfMap_comp_eq ?_)
      rw [Category.assoc, discIncl_discMap, ← Category.assoc])
  obtain ⟨w, hw⟩ := isWeakEquivalence_comparison hβ x hx hψ₁ hψ₂
    (vX := vX) (Category.assoc _ _ _).symm hu' ν (pullback.lift_fst _ _ _) b
    (pullback.lift_fst _ _ _)
  have := kanComplex_homFibre i (homOfMap (X := R) (Y := discObj X gX) vX)
  have := kanComplex_homFibre i (homOfMap (X := R) (Y := koszulCellObj X gX) v')
  have := hW.kanComplex_mapOver (pullback.snd (sliceOver (ι ≫ x)).hom (discOver g).hom ≫
    (discOver g).hom)
  have := hW.kanComplex_mapOver (pullback.snd (sliceOver (ι ≫ x)).hom (koszulOver g).hom ≫
    (koszulOver g).hom)
  have := fibration_homCorner (R := R) E (S := discObj X gX) (T := koszulCellObj X gX)
    (toKoszul gX) (isSplitQuotient_toKoszul gX)
  have := fibration_homFibrePost i qX hu'
  have := mono_quotientEnd g
  have := mono_pairsEnd (quotientEnd g) (sliceOver (ι ≫ x))
  have := hW.fibration_precomp (pairsEnd (quotientEnd g) (sliceOver (ι ≫ x))) (pairsEnd_hom _ _)
  have : SSet.KanComplex (Δ[0] : SSet.{u + 1}) := HigherCat.kanComplex_stdSimplex_zero
  let ω := pullback.map (homFibrePost i qX hu') b
    (mapOver.precomp (pairsEnd (quotientEnd g) (sliceOver (ι ≫ x))) (pairsEnd_hom _ _) W.hom)
    (familyPoint σ (sliceOverMap ι x)) ΘN (𝟙 _) ΘK hf hb
  have hω : HigherCat.IsWeakEquivalence ω := Export.isWeakEquivalence_pullback_map hΘN
    (HigherCat.isWeakEquivalence_of_isIso (𝟙 _)) hΘK hf hb
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_sliceMaps a (homOfMap x) ha) ?_
  suffices e : sliceMaps a (homOfMap x) ≫ extensionMap (j := quotientEnd g) (σ := σ)
      (sliceOverMap ι x) (sliceOverMap (Y := semifreeTotal (extension hβ)) ι (extension hβ).incl)
      φ h₁ h₂ = pullback.lift ν (SSet.stdSimplex.isTerminalObj₀.from _) w ≫ ω by
    exact (congrArg HigherCat.IsWeakEquivalence e).mpr (hw.comp hω)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ((Category.assoc _ _ _).trans (congrArg (sliceMaps a (homOfMap x) ≫ ·)
    (pullback.lift_fst _ _ _))).trans (Eq.trans ?_ (((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm)))
  rw [← Category.assoc (pullback.lift ν _ w), pullback.lift_fst]
  refine mapOver.hom_ext _ _ ?_
  simp only [ΘN, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc,
    mapOver.whiskerLeft_postcomp_ev]
  rw [reassoc_of% whiskerLeft_sliceMaps_ev, ← MonoidalCategory.whiskerLeft_comp_assoc,
    pullback.lift_fst, MonoidalCategory.whiskerLeft_comp_assoc,
    ← reassoc_of% act_restrictSlice fcψ (discObj X gX), ← hφ,
    reassoc_of% discExtend_act_discPairs ι hι x hx (extension hβ), ← comp_whiskerRight_assoc,
    IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]
  exact (congrArg (fun m => (_ ◁ m) ≫ mapOver.ev _ _) (Category.assoc _ _ _).symm).trans
    (((congrArg (· ≫ mapOver.ev _ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) (whiskerLeft_evaluationMap_ev φ h₁ _)))

end LanglandsSpectral.Dilatation
