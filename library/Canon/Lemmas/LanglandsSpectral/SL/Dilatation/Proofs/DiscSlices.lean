import Canon.Lemmas.InfinityCat.CoherentSlicePushout
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.LiftedMaps
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.RestrictionCriterion

/-!
# Slices under discs and Koszul algebras

The slice under the disc of a cycle of `R` and that under its Koszul algebra lie over the slice
under `R`, the second inside the first.  Their fibre products with the slice under an `R`-algebra
`X` are the slices under the disc and the Koszul algebra of the image of the cycle in `X`.

## Main definitions and results

* `LanglandsSpectral.Dilatation.quotientEnd`, with `mono_quotientEnd`.
* `LanglandsSpectral.Dilatation.isIso_discPairs`, `isIso_koszulPairs`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory SSet.ArrowRetraction
  DerivedGeometry DerivedGeometry.CellExtension CommDGAlgCat CoherentNerve InfinityCat
  InfinityCat.KanExtensions InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k]

/-- The composite of restrictions along maps of semifree algebras. -/
theorem restrictSlice_homOfMap_comp {X Y Z : (semifreeAlgebras k).Obj} {f : X.1 ⟶ Y.1}
    {f' : Y.1 ⟶ Z.1} {f'' : X.1 ⟶ Z.1} (h : f ≫ f' = f'') :
    restrictSlice (homOfMap f') ≫ restrictSlice (homOfMap f) = restrictSlice (homOfMap f'') := by
  rw [restrictSlice_comp, homOfMap_comp_eq h]

/-- The slice under an algebra over `R`, over the slice under `R`. -/
abbrev sliceOver {R X : (semifreeAlgebras k).Obj} (φ : R.1 ⟶ X.1) : Over (underSlice R) :=
  Over.mk (restrictSlice (homOfMap φ))

/-- Simplices of maps out of a square of algebras whose mapping spaces form a pullback. -/
theorem existsUnique_sHom_of_isPullback {A B C P : (semifreeAlgebras k).Obj} {f : A.1 ⟶ B.1}
    {f' : A.1 ⟶ C.1} {i : B.1 ⟶ P.1} {j : C.1 ⟶ P.1} (Z : (semifreeAlgebras k).Obj)
    (sq : IsPullback (mapsPrecomp Z.1 i) (mapsPrecomp Z.1 j) (mapsPrecomp Z.1 f)
      (mapsPrecomp Z.1 f'))
    (d : SimplexCategoryᵒᵖ) (wc : (sHom C Z).obj d) (wb : (sHom B Z).obj d)
    (h : sComp (constSimplex (homOfMap f') d) wc = sComp (constSimplex (homOfMap f) d) wb) :
    ∃! x : (sHom P Z).obj d, sComp (constSimplex (homOfMap j) d) x = wc ∧
      sComp (constSimplex (homOfMap i) d) x = wb := by
  have e : ∀ {X Y : (semifreeAlgebras k).Obj} (g : X.1 ⟶ Y.1) (y : (sHom Y Z).obj d),
      sComp (constSimplex (homOfMap g) d) y = (mapsPrecomp Z.1 g).app d y := fun g y => by
    rw [← DerivedGeometry.sPrecomp_homOfMap g Z]
    rfl
  have h' := ((e f' wc).symm.trans h).trans (e f wb)
  have sqd := sq.map ((CategoryTheory.evaluation _ _).obj d)
  obtain ⟨x, hxb, hxc⟩ := (Types.isPullback_iff _ _ _ _).1 sqd |>.2.2 wb wc h'.symm
  exact ⟨x, ⟨(e j x).trans hxc, (e i x).trans hxb⟩, fun x' hx' =>
    ((Types.isPullback_iff _ _ _ _).1 sqd).2.1 x' x
      ⟨((e i x').symm.trans hx'.2).trans hxb.symm, ((e j x').symm.trans hx'.1).trans hxc.symm⟩⟩

/-- **Slices under such a square are fibre products of slices.** -/
theorem isIso_lift_restrictSlice {A B C P : (semifreeAlgebras k).Obj} {f : A.1 ⟶ B.1}
    {f' : A.1 ⟶ C.1} {i : B.1 ⟶ P.1} {j : C.1 ⟶ P.1}
    (sq : ∀ Z : (semifreeAlgebras k).Obj,
      IsPullback (mapsPrecomp Z.1 i) (mapsPrecomp Z.1 j) (mapsPrecomp Z.1 f) (mapsPrecomp Z.1 f'))
    (χ : underSlice P ⟶ pullback (restrictSlice (homOfMap f')) (restrictSlice (homOfMap f)))
    (hj : χ ≫ pullback.fst _ _ = restrictSlice (homOfMap j))
    (hi : χ ≫ pullback.snd _ _ = restrictSlice (homOfMap i)) (hw : f ≫ i = f' ≫ j) :
    IsIso χ := by
  obtain ⟨χ', hχ', h₁, h₂⟩ := exists_isIso_pullback_restrictSlice (homOfMap j) (homOfMap i)
    ((homOfMap_comp_eq hw.symm).trans (homOfMap_comp f i))
    fun y d wc wb h => existsUnique_sHom_of_isPullback y (sq y) d wc wb h
  rwa [show χ = χ' from pullback.hom_ext (hj.trans h₁.symm) (hi.trans h₂.symm)]

/-- Restriction of slices along a surjection is a monomorphism. -/
theorem mono_restrictSlice_of_surjective {A B : (semifreeAlgebras k).Obj} (q : A.1 ⟶ B.1)
    (hq : Function.Surjective q.hom.toAlgHom) : Mono (restrictSlice (homOfMap q)) := by
  obtain ⟨χ, hχ, h₁, h₂⟩ := exists_isIso_pullback_restrictSlice (𝟙 B) (𝟙 B)
    (fa := homOfMap q) (fb := homOfMap q) rfl fun Z d wa wb h => by
      have hwab : wa = wb := by
        refine (mapsUnderFormsEquiv B.1 Z.1 d).injective
          (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_)))
        obtain ⟨a, rfl⟩ := hq x
        exact congrArg (fun F : A.1 ⟶ _ => F.hom.toAlgHom a)
          ((mapsUnderFormsEquiv_sPrecomp q d wa).symm.trans
            ((congrArg (mapsUnderFormsEquiv A.1 Z.1 d) h).trans
              (mapsUnderFormsEquiv_sPrecomp q d wb)))
      subst hwab
      have hid : ∀ x : (sHom B Z).obj d, sComp (constSimplex (𝟙 B) d) x = x := fun x =>
        (mapsUnderFormsEquiv B.1 Z.1 d).injective (by
          rw [← homOfMap_id]
          exact (mapsUnderFormsEquiv_sPrecomp (𝟙 B.1) d x).trans (Category.id_comp _))
      exact ⟨wa, ⟨hid wa, hid wa⟩, fun x hx => (hid x).symm.trans hx.1⟩
  exact ⟨fun {Z} a b h => by
    have e : (pullback.lift a b h) = (pullback.lift a b h ≫ inv χ) ≫ χ := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have ea := congrArg (· ≫ pullback.fst _ _) e
    have eb := congrArg (· ≫ pullback.snd _ _) e
    simp only [pullback.lift_fst, pullback.lift_snd, Category.assoc, h₁, h₂] at ea eb
    exact ea.trans eb.symm⟩

variable [Algebra ℚ k] {R : (semifreeAlgebras k).Obj}

/-- The slice under the disc of a cycle. -/
abbrev discOver (g : zeroCycles R.1) : Over (underSlice R) :=
  sliceOver (X := discObj R g) (discIncl g)

/-- The slice under the Koszul algebra of a cycle. -/
abbrev koszulOver (g : zeroCycles R.1) : Over (underSlice R) :=
  sliceOver (X := koszulCellObj R g) (oneCell g.2.1 g.2.2).incl

/-- The slice under the Koszul algebra inside that under the disc. -/
def quotientEnd (g : zeroCycles R.1) : koszulOver g ⟶ discOver g :=
  Over.homMk (restrictSlice (homOfMap (X := discObj R g) (Y := koszulCellObj R g) (toKoszul g)))
    (restrictSlice_homOfMap_comp (X := R) (Y := discObj R g) (Z := koszulCellObj R g)
      (discIncl_toKoszul g))

theorem mono_quotientEnd (g : zeroCycles R.1) : Mono (quotientEnd g).left :=
  mono_restrictSlice_of_surjective (A := discObj R g) (B := koszulCellObj R g) (toKoszul g)
    (isSplitQuotient_toKoszul g).surjective

variable {g : zeroCycles R.1} {X : (semifreeAlgebras k).Obj} (φ : R.1 ⟶ X.1) {gX : zeroCycles X.1}
  (hφ : zeroCyclesMap φ g = gX)

/-- The slice under the disc of `X`, in the fibre product. -/
def discPairs : underSlice (discObj X gX) ⟶ pullback (sliceOver φ).hom (discOver g).hom :=
  pullback.lift (restrictSlice (homOfMap (X := X) (Y := discObj X gX) (discIncl gX)))
    (restrictSlice (homOfMap (X := discObj R g) (Y := discObj X gX) (discMap φ hφ)))
    ((restrictSlice_homOfMap_comp (X := R) (Y := X) (Z := discObj X gX) rfl).trans
      (restrictSlice_homOfMap_comp (X := R) (Y := discObj R g) (Z := discObj X gX)
        (discIncl_discMap hφ)).symm)

/-- The slice under the Koszul algebra of `X`, in the fibre product. -/
def koszulPairs : underSlice (koszulCellObj X gX) ⟶
    pullback (sliceOver φ).hom (koszulOver g).hom :=
  pullback.lift (restrictSlice (homOfMap (X := X) (Y := koszulCellObj X gX)
      (oneCell gX.2.1 gX.2.2).incl))
    (restrictSlice (homOfMap (X := koszulCellObj R g) (Y := koszulCellObj X gX)
      (oneCellMap φ g.2.1 g.2.2 gX.2.1 gX.2.2 (congrArg Subtype.val hφ :))))
    ((restrictSlice_homOfMap_comp (X := R) (Y := X) (Z := koszulCellObj X gX) rfl).trans
      (restrictSlice_homOfMap_comp (X := R) (Y := koszulCellObj R g) (Z := koszulCellObj X gX)
        (incl_oneCellMap φ g.2.1 g.2.2 gX.2.1 gX.2.2 (congrArg Subtype.val hφ :))).symm)

theorem isIso_discPairs : IsIso (discPairs φ hφ) :=
  isIso_lift_restrictSlice (A := R) (B := discObj R g) (C := X) (P := discObj X gX)
    (fun Z => isPullback_mapsPrecomp_discMap hφ Z.1) _ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (discIncl_discMap hφ)

theorem isIso_koszulPairs : IsIso (koszulPairs φ hφ) :=
  isIso_lift_restrictSlice (A := R) (B := koszulCellObj R g) (C := X) (P := koszulCellObj X gX)
    (fun Z => isPullback_mapsPrecomp_oneCellMap φ g.2.1 g.2.2 gX.2.1 gX.2.2
      (congrArg Subtype.val hφ :) Z.1) _ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)
    (incl_oneCellMap φ g.2.1 g.2.2 gX.2.1 gX.2.2 (congrArg Subtype.val hφ :))

/-- The inclusion of the Koszul algebra in the disc, on pairs. -/
theorem koszulPairs_pairsEnd :
    koszulPairs φ hφ ≫ pairsEnd (quotientEnd g) (sliceOver φ) =
      restrictSlice (homOfMap (X := discObj X gX) (Y := koszulCellObj X gX) (toKoszul gX)) ≫
        discPairs φ hφ := by
  refine pullback.hom_ext ?_ ?_
  · simp only [koszulPairs, discPairs, pairsEnd, Category.assoc, pullback.lift_fst]
    exact (restrictSlice_homOfMap_comp (X := X) (Y := discObj X gX) (Z := koszulCellObj X gX)
      (discIncl_toKoszul gX)).symm
  · simp only [koszulPairs, discPairs, pairsEnd, quotientEnd, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    exact (restrictSlice_homOfMap_comp (X := discObj R g) (Y := koszulCellObj R g)
        (Z := koszulCellObj X gX) (discMap_toKoszul hφ).symm).trans
      (restrictSlice_homOfMap_comp (X := discObj R g) (Y := discObj X gX)
        (Z := koszulCellObj X gX) rfl).symm

variable {Y : (semifreeAlgebras k).Obj} (ψ : X.1 ⟶ Y.1) {gY : zeroCycles Y.1}
  (hψ : zeroCyclesMap ψ gX = gY) (hφψ : zeroCyclesMap (φ ≫ ψ) g = gY)

/-- The map of slices of a map of algebras over `R`. -/
abbrev sliceOverMap : sliceOver (φ ≫ ψ) ⟶ sliceOver φ :=
  Over.homMk (restrictSlice (homOfMap ψ)) (restrictSlice_homOfMap_comp rfl)

/-- Pairs are natural in the algebra over `R`. -/
theorem koszulPairs_pairsMap :
    koszulPairs (φ ≫ ψ) hφψ ≫
        pairsMap (sliceOverMap φ ψ).left (Over.w (sliceOverMap φ ψ)) (koszulOver g).hom =
      restrictSlice (homOfMap (X := koszulCellObj X gX) (Y := koszulCellObj Y gY)
          (oneCellMap ψ gX.2.1 gX.2.2 gY.2.1 gY.2.2 (congrArg Subtype.val hψ :))) ≫
        koszulPairs φ hφ := by
  refine pullback.hom_ext ?_ ?_
  · simp only [koszulPairs, pairsMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact (restrictSlice_homOfMap_comp (X := X) (Y := Y) (Z := koszulCellObj Y gY) rfl).trans
      (restrictSlice_homOfMap_comp (X := X) (Y := koszulCellObj X gX) (Z := koszulCellObj Y gY)
        (incl_oneCellMap ψ gX.2.1 gX.2.2 gY.2.1 gY.2.2 (congrArg Subtype.val hψ :))).symm
  · simp only [koszulPairs, pairsMap, Category.assoc, pullback.lift_snd]
    refine (restrictSlice_homOfMap_comp (X := koszulCellObj R g) (Y := koszulCellObj X gX)
      (Z := koszulCellObj Y gY) (CellExtension.hom_ext (E := oneCell g.2.1 g.2.2) ?_ ?_)).symm
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (incl_oneCellMap φ g.2.1 g.2.2 gX.2.1 gX.2.2 (congrArg Subtype.val hφ :))).trans
          ((Category.assoc _ _ _).trans ((congrArg (φ ≫ ·)
            (incl_oneCellMap ψ gX.2.1 gX.2.2 gY.2.1 gY.2.2 (congrArg Subtype.val hψ :))).trans
              ((Category.assoc _ _ _).symm.trans (incl_oneCellMap (φ ≫ ψ) g.2.1 g.2.2 gY.2.1
                gY.2.2 (congrArg Subtype.val hφψ :)).symm))))
    · intro i
      exact (congrArg (oneCellMap ψ gX.2.1 gX.2.2 gY.2.1 gY.2.2
          (congrArg Subtype.val hψ :)).hom.toAlgHom
        (oneCellMap_gen φ g.2.1 g.2.2 gX.2.1 gX.2.2 (congrArg Subtype.val hφ :))).trans
        ((oneCellMap_gen ψ gX.2.1 gX.2.2 gY.2.1 gY.2.2 (congrArg Subtype.val hψ :)).trans
          (oneCellMap_gen (φ ≫ ψ) g.2.1 g.2.2 gY.2.1 gY.2.2 (congrArg Subtype.val hφψ :)).symm)

end LanglandsSpectral.Dilatation
