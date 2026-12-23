import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.LMLinear.InertEdges
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.SSet.UliftUniverse
import Canon.Lemmas.SatakeTheory.NerveCartesian
import Canon.Models.FurtherTheory.WeakEnrichment.Parts

/-!
# The inert arrows of a tensored infinity-category as coCartesian arrows

For a map `q : O ⟶ LM^⊗` the simplicial set `M^⊛` of the inert arrows over the edges
`([n], 0) ⟶ ([n], 1)` is that of the coCartesian arrows over these edges.  If `q` is a coCartesian
fibration, an edge of `M^⊛` is coCartesian over `N(Δᵒᵖ)` exactly when its start is a coCartesian
edge of `O`.

## Main definitions

* `InfinityCat.LMLinear.inertArrowsIso`: the isomorphism.

## Main results

* `InfinityCat.LMLinear.isCoCartesianEdge_basePart_iff`: the coCartesian edges of `M^⊛`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open FurtherTheory FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

variable {O : SSet.{u}} (q : O ⟶ lmNerve.{u})

/-- The edges `([n], 0) ⟶ ([n], 1)` of the interval over `N(Δᵒᵖ)`, in `LM^⊗`. -/
abbrev lmArrow : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (ihom (Δ[1] : SSet.{u})).obj lmNerve :=
  curry (intervalTimesDeltaOp ≫ lcutGammaNerve)

variable {q} in
/-- An arrow of `O` over `([n], 0) ⟶ ([n], 1)` is inert exactly when it is coCartesian. -/
theorem isInertOver_ihomEdge_iff {v : ((ihom (Δ[1] : SSet.{u})).obj O) _⦋0⦌}
    {y : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌}
    (hv : ((ihom (Δ[1] : SSet.{u})).map q).app _ v = lmArrow.app _ y) :
    IsInertOver (q ≫ lmProj) (edgeOfArrowVertex v) ↔ IsCoCartesianEdge q (ihomEdge v) := by
  obtain ⟨a, b, f, hf, hfe⟩ := exists_inert_edge y
  have h : q.app _ (ihomEdge v) = lmEdge f := by
    rw [← ihomEdge_map_app, hv, ihomEdge_app, MonoidalClosed.uncurry_curry, SSet.yonedaEquiv_comp,
      yonedaEquiv_lift_id_const]
    exact hfe
  rw [edgeOfArrowVertex_eq, isInertOver_comp_iff, h]
  exact and_iff_right ⟨hf, isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) f
    (LM.isCoCartesian_of_inert f hf)⟩

/-- The inert arrows are coCartesian. -/
theorem range_arrowPart_le : Subcomplex.range (arrowPart q) ≤ coCartesianArrows q :=
  range_le_fullSubcomplex _ fun x =>
    (isInertOver_ihomEdge_iff (congrArg (fun φ => φ.app (op ⦋0⦌) x) (arrowPart_map q))).1
      ((vertex_mem_fullSubcomplex_iff_pred _ _).1 x.2)

/-- The inert arrows as coCartesian arrows. -/
def toCoCartesianArrows : (lmNaturalInert q : SSet.{u}) ⟶ coCartesianArrowsOver q lmArrow :=
  pullback.lift (Subcomplex.lift _ (range_arrowPart_le q)) (basePart q)
    ((congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map q)
      (Subcomplex.lift_ι _ (range_arrowPart_le q))).trans (arrowPart_map q))

/-- The coCartesian arrows over the edges `([n], 0) ⟶ ([n], 1)`, as arrows of `O`. -/
def toNatural : coCartesianArrowsOver q lmArrow ⟶ lmNatural q :=
  pullback.lift (coCartesianArrowsOver.arrow q lmArrow) (coCartesianArrowsOver.proj q lmArrow)
    coCartesianArrowsOver.arrow_map

/-- The coCartesian arrows are inert. -/
theorem range_toNatural_le : Subcomplex.range (toNatural q) ≤ lmNaturalInert q := by
  rintro n _ ⟨x, rfl⟩
  refine (mem_fullSubcomplex_iff_vertices _ _).2 fun v => ?_
  rw [← NatTrans.naturality_apply]
  let y := (coCartesianArrowsOver q lmArrow).map v.op x
  have h := (isInertOver_ihomEdge_iff (congrArg (fun φ => φ.app (op ⦋0⦌) y)
    (coCartesianArrowsOver.arrow_map (p := q) (g := lmArrow)))).2
      (coCartesianArrowsOver.isCoCartesianEdge_arrow y)
  refine (congrArg (fun e => IsInertOver (q ≫ lmProj) (edgeOfArrowVertex e)) ?_).mpr h
  exact congrArg (fun φ => φ.app (op ⦋0⦌) y)
    (pullback.lift_fst _ _ _ : toNatural q ≫ pullback.fst _ _ = _)

/-- The coCartesian arrows as inert arrows. -/
def ofCoCartesianArrows : coCartesianArrowsOver q lmArrow ⟶ (lmNaturalInert q : SSet.{u}) :=
  Subcomplex.lift _ (range_toNatural_le q)

theorem ofCoCartesianArrows_arrowPart :
    ofCoCartesianArrows q ≫ arrowPart q = coCartesianArrowsOver.arrow q lmArrow :=
  (congrArg (· ≫ pullback.fst _ _) (Subcomplex.lift_ι _ (range_toNatural_le q))).trans
    (pullback.lift_fst _ _ _)

theorem ofCoCartesianArrows_basePart :
    ofCoCartesianArrows q ≫ basePart q = coCartesianArrowsOver.proj q lmArrow :=
  (congrArg (· ≫ pullback.snd _ _) (Subcomplex.lift_ι _ (range_toNatural_le q))).trans
    (pullback.lift_snd _ _ _)

theorem toCoCartesianArrows_arrow :
    toCoCartesianArrows q ≫ coCartesianArrowsOver.arrow q lmArrow = arrowPart q :=
  (congrArg (· ≫ (coCartesianArrows q).ι) (pullback.lift_fst _ _ _)).trans
    (Subcomplex.lift_ι _ (range_arrowPart_le q))

theorem toCoCartesianArrows_proj :
    toCoCartesianArrows q ≫ coCartesianArrowsOver.proj q lmArrow = basePart q :=
  pullback.lift_snd _ _ _

/-- **The inert arrows over the edges `([n], 0) ⟶ ([n], 1)` are the coCartesian arrows over
them.** -/
def inertArrowsIso : (lmNaturalInert q : SSet.{u}) ≅ coCartesianArrowsOver q lmArrow where
  hom := toCoCartesianArrows q
  inv := ofCoCartesianArrows q
  hom_inv_id := by
    rw [← cancel_mono (lmNaturalInert q).ι, Category.id_comp]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc]
      exact (congrArg (_ ≫ ·) (ofCoCartesianArrows_arrowPart q)).trans (toCoCartesianArrows_arrow q)
    · rw [Category.assoc, Category.assoc]
      exact (congrArg (_ ≫ ·) (ofCoCartesianArrows_basePart q)).trans (toCoCartesianArrows_proj q)
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (coCartesianArrows q).ι, Category.id_comp, Category.assoc, Category.assoc]
      exact (congrArg (_ ≫ ·) (toCoCartesianArrows_arrow q)).trans (ofCoCartesianArrows_arrowPart q)
    · rw [Category.id_comp, Category.assoc]
      exact (congrArg (_ ≫ ·) (toCoCartesianArrows_proj q)).trans (ofCoCartesianArrows_basePart q)

variable {q}

/-- **An edge of `M^⊛` is coCartesian over `N(Δᵒᵖ)` exactly when its start is a coCartesian edge of
`O`.** -/
theorem isCoCartesianEdge_basePart_iff (hq : IsCoCartesianFibration q)
    {e : (lmNaturalInert q : SSet.{u}) _⦋1⦌} :
    IsCoCartesianEdge (basePart q) e ↔
      IsCoCartesianEdge q ((arrowPart q ≫ arrowEnd O 0).app _ e) := by
  rw [← SatakeTheory.isCoCartesianEdge_iff_of_iso (p := coCartesianArrowsOver.proj q lmArrow)
    (inertArrowsIso q) (Iso.refl _)
    ((toCoCartesianArrows_proj q).trans (Category.comp_id _).symm),
    coCartesianArrowsOver.isCoCartesianEdge_proj_iff hq,
    ← NatTrans.comp_app_apply, coCartesianArrowsOver.start, ← Category.assoc]
  exact iff_of_eq (congrArg (fun φ => IsCoCartesianEdge q ((φ ≫ arrowEnd O 0).app _ e))
    (toCoCartesianArrows_arrow q))

end InfinityCat.LMLinear
