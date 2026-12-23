/- The inert arrows of a left-tensored infinity-category over `LM^⊗` -/
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Finish
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.InertArrows

/-!
# The inert arrows of a coCartesian fibration over `LM^⊗`

For a map `q : O ⟶ LM^⊗` the simplicial set `M^⊛` consists of the inert arrows of `O` over the maps
`([n], 0) ⟶ ([n], 1)`, which forget the module entry.  If `q` is a coCartesian fibration, then `M^⊛`
is a coCartesian fibration over `N(Δᵒᵖ)`, and the map that sends an inert arrow to its target is an
isofibration to the monoidal infinity-category of `q`.

## Main definitions

* `InfinityCat.LMLinear.baseIso`: the nerve of `Δᵒᵖ` is that of the opposite of `Δ¹`.
* `InfinityCat.LMLinear.algebraProj q`: the monoidal infinity-category of `q`, over `N(Δᵒᵖ)`.
* `InfinityCat.LMLinear.arrowsIso`: `M^⊛` as an infinity-category of coCartesian arrows.

## Main results

* `InfinityCat.LMLinear.isCoCartesianFibration_toAlgebraPart`
* `InfinityCat.LMLinear.isCoCartesianEdge_toAlgebraPart_iff`
* `InfinityCat.LMLinear.isIsofibration_toAlgebraPart`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

/-- The nerve of `Δᵒᵖ` is that of the opposite of `Δ¹`. -/
def baseIso : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ≅ NDelta.{u} 1 where
  hom :=
    { app _ := ↾fun x => x ⋙ AsSmall.down ⋙ AssociativeCut.ofSimplexOp
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun x => x ⋙ AssociativeCut.toSimplexOp ⋙ AsSmall.up
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    ext n x
    exact congrArg (fun F => x ⋙ F) AssociativeCut.toSimplexOp_comp_ofSimplexOp

variable {O : SSet.{u}} (q : O ⟶ lmNerve.{u})

/-- The monoidal infinity-category of `q`, over the nerve of the opposite of `Δ¹`. -/
def algebraProj : algebraPart q ⟶ NDelta.{u} 1 :=
  pullback.snd _ _ ≫ baseIso.hom

/-- The maps `([n], 0) ⟶ ([n], 1)`, which forget the module entry, as a family of arrows of `LM^⊗`
over the nerve of the opposite of `Δ¹`. -/
def forgetArrows : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj lmNerve.{u} :=
  baseIso.inv ≫ lmArrow

/-- The simplicial set `M^⊛` as an infinity-category of coCartesian arrows. -/
def arrowsIso : (lmNaturalInert q : SSet.{u}) ≅ coCartesianArrowsOver q forgetArrows :=
  inertArrowsIso q ≪≫ asIso (pullback.map _ _ _ _ (𝟙 _) baseIso.hom (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (baseIso.hom_inv_id_assoc _).symm))

/-- The isomorphism lies over `N(Δᵒᵖ)`. -/
theorem arrowsIso_proj :
    (arrowsIso q).hom ≫ coCartesianArrowsOver.proj q forgetArrows = basePart q ≫ baseIso.hom := by
  rw [← toCoCartesianArrows_proj, Category.assoc]
  exact congrArg (toCoCartesianArrows q ≫ ·) (pullback.lift_snd _ _ _)

/-- The isomorphism keeps the arrows. -/
theorem arrowsIso_arrow :
    (arrowsIso q).hom ≫ coCartesianArrowsOver.arrow q forgetArrows = arrowPart q := by
  rw [← toCoCartesianArrows_arrow]
  refine (Category.assoc _ _ _).trans (congrArg (toCoCartesianArrows q ≫ ·) ?_)
  rw [coCartesianArrowsOver.arrow, asIso_hom, pullback.lift_fst_assoc, Category.comp_id]

variable {q}

/-- The map to the monoidal infinity-category lies over `N(Δᵒᵖ)`. -/
theorem toAlgebraPart_algebraProj :
    toAlgebraPart q ≫ algebraProj q = basePart q ≫ baseIso.hom := by
  rw [algebraProj, toAlgebraPart, pullback.lift_snd_assoc]

/-- The coCartesian edges of `M^⊛` do not depend on the copy of `N(Δᵒᵖ)`. -/
theorem isCoCartesianEdge_algebraProj_iff (e : (lmNaturalInert q : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (toAlgebraPart q ≫ algebraProj q) e ↔ IsCoCartesianEdge (basePart q) e :=
  SatakeTheory.isCoCartesianEdge_iff_of_iso (Iso.refl _) baseIso
    ((Category.id_comp _).trans toAlgebraPart_algebraProj) e

variable (q) in
/-- The isomorphism as a base change. -/
theorem isPullback_arrowsIso :
    IsPullback (arrowsIso q).hom (toAlgebraPart q ≫ algebraProj q)
      (coCartesianArrowsOver.proj q forgetArrows) (𝟙 _) :=
  isPullback_iso_over (arrowsIso q) ((arrowsIso_proj q).trans toAlgebraPart_algebraProj.symm)

/-- **The simplicial set `M^⊛` is a coCartesian fibration over `N(Δᵒᵖ)`.** -/
theorem isCoCartesianFibration_toAlgebraPart (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (toAlgebraPart q ≫ algebraProj q) :=
  (coCartesianArrowsOver.isCoCartesianFibration_proj hq).of_isPullback (isPullback_arrowsIso q)

/-- The coCartesian edges of `M^⊛` are the edges of inert arrows whose edge of sources is
coCartesian in `O`. -/
theorem isCoCartesianEdge_toAlgebraPart_iff (hq : IsCoCartesianFibration q)
    (e : (lmNaturalInert q : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (toAlgebraPart q ≫ algebraProj q) e ↔
      IsCoCartesianEdge q ((arrowPart q ≫ arrowEnd O 0).app _ e) :=
  (isCoCartesianEdge_algebraProj_iff e).trans (isCoCartesianEdge_basePart_iff hq)

/-- The targets of the arrows of the family. -/
theorem forgetArrows_arrowEnd_one : forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 1 =
    baseIso.{u}.inv ≫ deltaOpArrowEnd 1 ≫ lcutGammaNerve.{u} := by
  rw [forgetArrows, Category.assoc, curry_arrowEnd, ← Category.assoc (lift _ _),
    intervalTimesDeltaOp_end]

variable (q) in
/-- The monoidal infinity-category as a base change along the targets of the family. -/
theorem isPullback_algebraPart : IsPullback (pullback.fst _ _) (algebraProj q) q
    (forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 1) :=
  (IsPullback.of_hasPullback q _).of_iso (Iso.refl _) (Iso.refl _) baseIso (Iso.refl _)
    (by simp) (Category.id_comp _).symm (by simp) (by
      rw [forgetArrows_arrowEnd_one, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])

/-- The target of a coCartesian arrow, in the monoidal infinity-category. -/
def target : coCartesianArrowsOver q forgetArrows ⟶ algebraPart q :=
  (isPullback_algebraPart q).lift (coCartesianArrowsOver.finish q forgetArrows)
    (coCartesianArrowsOver.proj q forgetArrows) coCartesianArrowsOver.finish_comp

/-- The target as an object of `O`. -/
theorem target_fst : target (q := q) ≫ pullback.fst _ _ =
    coCartesianArrowsOver.finish q forgetArrows :=
  (isPullback_algebraPart q).lift_fst _ _ _

/-- The target lies over the same object of `N(Δᵒᵖ)`. -/
theorem target_proj : target ≫ algebraProj q = coCartesianArrowsOver.proj q forgetArrows :=
  (isPullback_algebraPart q).lift_snd _ _ _

variable (q) in
/-- The isomorphism keeps the targets. -/
theorem arrowsIso_target : (arrowsIso q).hom ≫ target = toAlgebraPart q := by
  refine (isPullback_algebraPart q).hom_ext ?_ ?_
  · rw [Category.assoc, target_fst, ← Category.assoc, arrowsIso_arrow, toAlgebraPart,
      pullback.lift_fst]
  · rw [Category.assoc, target_proj, arrowsIso_proj, toAlgebraPart_algebraProj]

/-- **The map that sends an inert arrow to its target is an isofibration.** -/
theorem isIsofibration_toAlgebraPart (hq : IsCoCartesianFibration q) :
    InfinityCat.IsIsofibration (toAlgebraPart q) := by
  have := quasicategory_nDelta_one.{u}
  have h := coCartesianArrowsOver.isIsofibration_of_isPullback hq (isPullback_algebraPart q)
    target_fst target_proj
  have := h.2.1
  exact h.of_isPullback (t := (arrowsIso q).hom) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨(arrowsIso_target q).trans (Category.comp_id _).symm⟩)

end InfinityCat.LMLinear
