import Canon.HigherFusion.Ribbon.Proofs.MonochromeSections

/-!
# The values of a ribbon category as twisted sections

A braided functor from the truncation of a ribbon (∞,1)-category to a braided category that carries
the twist to a twist `θ` reads every value on a picture as a section that turns by `θ`, naturally in
the picture.  So when the readings of the double delooping are weak equivalences, the twisted
sections are the ribbon (∞,1)-category.

## Main definitions

* `HigherFusion.RotatedPictureExtension.twistedReadings thC F hF`: the natural transformation from
  the values on pictures to the twisted sections.

## Main results

* `HigherFusion.RotatedPictureExtension.twistedReadings_comp_component`: its values on boxes.
* `HigherFusion.RotatedPictureExtension.isWeakEquivalence_twistedReadings`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat SSet
open CobordismGeneral.NerveFamily

noncomputable section

namespace HigherFusion

/-- A map to the nerve of a category whose vertices lie in a full subcategory is one to the nerve of
this subcategory. -/
def nerveLift {C : Type} [SmallCategory C] (P : ObjectProperty C) {K : SSet.{0}} (f : K ⟶ nerve C)
    (h : ∀ x : K _⦋0⦌, P (ComposableArrows.left (f.app (op ⦋0⦌) x))) :
    K ⟶ nerve P.FullSubcategory where
  app n := ↾fun x => P.lift (f.app n x) fun i => by
    have e := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op) x
    exact (congrArg (fun y : ComposableArrows C 0 => P y.left) e).mp (h _)
  naturality n n' g := ConcreteCategory.hom_ext _ _ fun x => by
    have key : ∀ {F G : ComposableArrows C n'.unop.len} (_ : F = G) (hF : ∀ i, P (F.obj i))
        (hG : ∀ i, P (G.obj i)), P.lift F hF = P.lift G hG := by
      rintro F _ rfl _ _
      rfl
    exact key (ConcreteCategory.congr_hom (f.naturality g) x) _ _

/-- The nerve of a full subcategory is included in that of the category. -/
instance mono_nerveMap_ι {C : Type} [SmallCategory C] (P : ObjectProperty C) :
    Mono (nerveMap P.ι) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 ?_
  have key : ∀ {m : ℕ} (F G : ComposableArrows P.FullSubcategory m), F ⋙ P.ι = G ⋙ P.ι → F = G :=
    fun F G h => CategoryTheory.Functor.ext
      (fun a => ObjectProperty.FullSubcategory.ext (Functor.congr_obj h a))
      fun a b f => P.ι.map_injective (by simpa [eqToHom_map] using Functor.congr_hom h f)
  exact key

namespace RotatedPictureExtension

variable {C : RotatedPictureExtension} {E : Type} [SmallCategory E] [MonoidalCategory E]
  [BraidedCategory E] {F : BraidedTruncation C.Y ⥤ E} (A : AlongComparisons F)

/-- The readings of all values on boxes are coherent. -/
theorem isCoherent_comparisonFamily_postcomp :
    (C.comparisonFamily.postcomp (boxReading A)).IsCoherent :=
  C.comparison.2.postcomp (boxReading A)

/-- The values on pictures as transformations out of the pictures. -/
def readingTransformations :
    C.G ⟶ coherentRan BoxCell.toPicture.op (cellGroupoids E ⋙ nerveFunctor) :=
  lift (𝟙 C.G) { app := fun _ => stdSimplex.isTerminalObj₀.from _
                 naturality := fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _ } ≫
    coherentRan.ofFamily (isCoherent_comparisonFamily_postcomp A)

/-- The values on pictures as sections. -/
def readingSections (X : PictureCell) :
    C.G.obj (op X) ⟶ nerve (PseudoSection (pictureSet X) (cellGroupoids E)) :=
  (readingTransformations A).app (op X) ≫
    PseudoSection.toSections (pictureSet X) (cellGroupoids E)

/-- At a vertex it is the family of its readings. -/
theorem readingTransformations_vertex {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌) :
    ((readingTransformations A).app (op X)).app (op ⦋0⦌) a =
      ⟨readingFamily A a, isCoherent_readingFamily A a⟩ := by
  refine Subtype.ext (funext fun n => funext fun τ => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun ⟨h, t, v⟩ => ?_)
  refine congrArg (fun y => ((boxReading A).app _).app Δ ((C.comparisonFamily n τ).app Δ y))
    (Prod.ext ?_ (Prod.ext rfl
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))))
  exact (congrArg (fun e => (C.G.map h.down).app Δ ((C.G.obj (op X)).map (Quiver.Hom.op e) a))
    (SimplexCategory.isTerminalZero.hom_ext (stdSimplex.objEquiv v)
      (SimplexCategory.const Δ.unop ⦋0⦌ 0))).trans
    (NatTrans.naturality_apply (C.G.map h.down) (SimplexCategory.const Δ.unop ⦋0⦌ 0).op a)

/-- At a vertex it is the section of its readings. -/
theorem readingSections_left {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌) :
    ComposableArrows.left ((readingSections A X).app (op ⦋0⦌) a) = readingSection A a :=
  congrArg (fun φ : {φ : CoherentFamily (pictureSet X ⋙ discrete) (cellGroupoids E ⋙ nerveFunctor)
    (Δ[0] : SSet.{0}) // φ.IsCoherent} => PseudoSection.sectionAt φ.2 (chainVertex 0 0))
      (readingTransformations_vertex A a)

variable [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)]
  {η : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)} (thC : C.FullTurnTwistComparisons η)
  {θ : 𝟭 E ≅ 𝟭 E} (F : BraidedTruncation C.Y ⥤ E) [F.Braided] (hF : TensorCat.PreservesTwist F η θ)

/-- The values on a picture as twisted sections. -/
def twistedReadingsApp (X : PictureCell) : C.G.obj (op X) ⟶ (sectionDiagram θ).obj (op X) :=
  nerveLift _ (readingSections (thC.braided.push F) X) fun a => by
    rw [readingSections_left]
    exact isTwisted_readingSection thC F hF a

/-- As transformations they are the readings. -/
theorem twistedReadingsApp_comp (X : PictureCell) :
    twistedReadingsApp thC F hF X ≫ (sectionInclusion θ).app (op X) =
      (readingTransformations (thC.braided.push F)).app (op X) := by
  have := PseudoSection.isIso_toSections (P := pictureSet X) (A := cellGroupoids E)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.hom_inv_id
    (PseudoSection.toSections (pictureSet X) (cellGroupoids E)))).trans (Category.comp_id _))

/-- Twisted sections are among all transformations. -/
instance mono_sectionInclusion (X : PictureCellᵒᵖ) : Mono ((sectionInclusion θ).app X) :=
  have : Mono (sectionsToTransformations E (pictureSet X.unop)) := inferInstance
  @mono_comp _ _ _ _ _ _ (mono_nerveMap_ι _) _ this

/-- **The values of a ribbon category as twisted sections.** -/
def twistedReadings : C.G ⟶ sectionDiagram θ where
  app X := twistedReadingsApp thC F hF X.unop
  naturality X Y f := by
    refine (cancel_mono ((sectionInclusion θ).app Y)).1 ?_
    rw [Category.assoc, Category.assoc, (sectionInclusion θ).naturality,
      reassoc_of% (twistedReadingsApp_comp thC F hF X.unop)]
    exact (congrArg (C.G.map f ≫ ·) (twistedReadingsApp_comp thC F hF Y.unop)).trans
      ((readingTransformations (thC.braided.push F)).naturality f)

/-- On boxes it is the comparison followed by the reading of the delooping. -/
theorem twistedReadings_comp_component (J : BoxCellᵒᵖ) :
    (twistedReadings thC F hF).app (BoxCell.toPicture.op.obj J) ≫
        coherentNat.component (sectionComparison θ) J =
      coherentNat.component C.comparison J ≫ (boxReading (thC.braided.push F)).app J := by
  rw [component_sectionComparison]
  have he := PseudoSection.toSections_eval (P := pictureSet (BoxCell.toPicture.obj J.unop))
    (A := cellGroupoids E) (d := J) (ULift.up (𝟙 (BoxCell.toPicture.op.obj J)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans ?_)
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg (fun y => ((boxReading (thC.braided.push F)).app _).app Δ
    ((C.comparisonFamily 0 (ComposableArrows.mk₀ J)).app Δ y)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show (C.G.map (𝟙 (BoxCell.toPicture.op.obj J))).app Δ
      ((C.G.obj (BoxCell.toPicture.op.obj J)).map (𝟙 Δ) a) = a
    rw [C.G.map_id, CategoryTheory.Functor.map_id]
    rfl
  · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- It is a weak equivalence where the readings of the delooping are, if the values of twisted
sections are equivalences. -/
theorem isWeakEquivalence_twistedReadings
    (hv : ∀ J : BoxCell,
      (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence)
    (hr : ∀ k, HigherCat.IsWeakEquivalence ((readingMap (thC.braided.push F) C.isPresentation.1
      C.isPresentation.2.1).app k)) (X : PictureCellᵒᵖ) :
    HigherCat.IsWeakEquivalence ((twistedReadings thC F hF).app X) := by
  obtain ⟨J, rfl⟩ : ∃ J : BoxCellᵒᵖ, BoxCell.toPicture.op.obj J = X :=
    ⟨op (show BoxCell from X.unop.cell), rfl⟩
  refine (isWeakEquivalence_sectionComparison θ hv J).of_comp_right ?_
  rw [twistedReadings_comp_component]
  exact (C.isWeakEquivalence_comparison J).comp (hr _)

end RotatedPictureExtension

end HigherFusion
