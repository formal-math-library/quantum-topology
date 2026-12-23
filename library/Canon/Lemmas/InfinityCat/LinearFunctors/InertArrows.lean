import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Point
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.LinearFunctors.GammaSquares
import Canon.Lemmas.InfinityCat.LMInert
import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# The inert edges that forget the module

For a map `q : M^⊗ ⟶ LM^⊗` the infinity-category `M^⊛` consists of the inert edges of `M^⊗` over the
morphisms that forget the module.  These are the coCartesian edges over these morphisms, so `M^⊛` is
the infinity-category of coCartesian arrows over them.

## Main definitions and results

* `InfinityCat.LinearFunctors.isInertOver_iff_of_inert`: inert and coCartesian edges.
* `InfinityCat.LinearFunctors.arrowsIso`: the isomorphism of the two infinity-categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat.LinearFunctors

/-- The values of the family of morphisms that forget the module. -/
theorem ihomEdge_lcutGammaNerve (t : AsSmall.{u} SimplexCategoryᵒᵖ) :
    ihomEdge ((curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u})).app _ (ComposableArrows.mk₀ t)) =
      lmEdge (LCut.gammaApp (AsSmall.down.obj t).unop.len) := by
  refine (ihomEdge_app _ _).trans ?_
  rw [MonoidalClosed.uncurry_curry, SSet.yonedaEquiv_comp]
  refine (congrArg _ (yonedaEquiv_lift_id_const _)).trans ?_
  refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm))
  refine Eq.trans (show _ = lcutGammaFunctor.map (X := (AsSmall.down.obj t, 0))
    (Y := (AsSmall.down.obj t, 1)) (𝟙 _, homOfLE (by decide : (0 : Fin 2) ≤ 1)) from rfl) ?_
  simp only [lcutGammaFunctor, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id]
  rfl

/-- The morphisms that forget the module are inert. -/
theorem exists_inert_lcutGammaNerve (y : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌) :
    ∃ (a b : LM) (f : a ⟶ b), FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f) ∧
      ihomEdge ((curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u})).app _ y) = lmEdge f := by
  obtain ⟨t, rfl⟩ := ComposableArrows.mk₀_surjective y
  refine ⟨_, _, LCut.gammaApp (AsSmall.down.obj t).unop.len,
    fun j => ⟨some (Fin.castSucc j), dif_pos j.isLt, fun i hi => ?_⟩, ihomEdge_lcutGammaNerve t⟩
  cases i with
  | none => exact absurd (show none = some j from hi) (by simp)
  | some k =>
    change LCut.thetaFun _ k = some j at hi
    unfold LCut.thetaFun at hi
    split_ifs at hi with h
    exact congrArg some (Fin.ext (congrArg Fin.val (Option.some.inj hi) :))

variable {M : SSet.{u}} {q : M ⟶ lmNerve.{u}}

/-- Over an inert morphism of `LM^⊗` the inert edges are the coCartesian ones. -/
theorem isInertOver_iff_of_inert {e : M _⦋1⦌} {a b : LM} {f : a ⟶ b}
    (hf : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f)) (he : q.app _ e = lmEdge f) :
    IsInertOver (q ≫ lmProj) e ↔ IsCoCartesianEdge q e := by
  have hc := isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) f
    (LM.isCoCartesian_of_inert _ hf)
  constructor
  · exact fun h => (ComplementaryLemmas.isCocartesianEdge_iff _ _).1
      (isCocartesianEdge_of_comp_uliftFunctor_nerveMap q (LM.toAss ⋙ Ass.toFinPointed) f
        (LM.isCoCartesian_of_inert _ hf) he h.2)
  · refine fun h => ⟨?_, (ComplementaryLemmas.isCocartesianEdge_iff _ _).2
      (h.comp_of_app (he ▸ (ComplementaryLemmas.isCocartesianEdge_iff _ _).1 hc))⟩
    rw [NatTrans.comp_app_apply, he]
    exact hf

/-- A coCartesian fibration over `LM^⊗` is one over the nerve of a category. -/
theorem isCoCartesianFibration_comp_lmNerveIso (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (q ≫ lmNerveIso.hom) :=
  hq.of_isPullback (IsPullback.of_horiz_isIso ⟨by simp⟩ :
    IsPullback (𝟙 M) (q ≫ lmNerveIso.hom) q lmNerveIso.inv)

/-- The coCartesian edges do not depend on the form of the nerve of `LM^⊗`. -/
theorem isCoCartesianEdge_comp_lmNerveIso_iff (e : M _⦋1⦌) :
    IsCoCartesianEdge (q ≫ lmNerveIso.hom) e ↔ IsCoCartesianEdge q e :=
  ⟨IsCoCartesianEdge.of_isPullback (IsPullback.of_horiz_isIso ⟨by simp⟩ :
      IsPullback (𝟙 M) q (q ≫ lmNerveIso.hom) lmNerveIso.hom),
    IsCoCartesianEdge.of_isPullback (IsPullback.of_horiz_isIso ⟨by simp⟩ :
      IsPullback (𝟙 M) (q ≫ lmNerveIso.hom) q lmNerveIso.inv)⟩

variable (q)

/-- The inert edges over the morphisms that forget the module are the coCartesian ones. -/
theorem isInertOver_edge_iff (v : (lmNatural q) _⦋0⦌) :
    IsInertOver (q ≫ lmProj) (edgeOfArrowVertex ((pullback.fst _ _ : lmNatural q ⟶ _).app _ v)) ↔
      IsCoCartesianEdge (q ≫ lmNerveIso.hom)
        (ihomEdge ((pullback.fst _ _ : lmNatural q ⟶ _).app _ v)) := by
  have h (v : ((ihom (Δ[1] : SSet.{u})).obj M) _⦋0⦌) : edgeOfArrowVertex v = ihomEdge v := by
    rw [edgeOfArrowVertex, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
      SSet.yonedaEquiv_symm_zero, comp_const]
    rfl
  obtain ⟨a, b, f, hf, hfe⟩ :=
    exists_inert_lcutGammaNerve ((pullback.snd _ _ : lmNatural q ⟶ _).app _ v)
  rw [h, isCoCartesianEdge_comp_lmNerveIso_iff]
  refine isInertOver_iff_of_inert hf ?_
  rw [← hfe, ← ihomEdge_map_app, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    pullback.condition]

/-- The coCartesian arrows over the morphisms that forget the module. -/
abbrev forgetArrows : SSet.{u} := coCartesianArrowsOver (q ≫ lmNerveIso.hom) gammaArrows

/-- These arrows, among all arrows over the morphisms that forget the module. -/
def arrowsToNatural : forgetArrows q ⟶ lmNatural q :=
  pullback.lift (coCartesianArrowsOver.arrow _ gammaArrows)
    (coCartesianArrowsOver.proj _ gammaArrows) (by
      rw [← cancel_mono ((ihom _).map lmNerveIso.hom), Category.assoc, ← Functor.map_comp,
        Category.assoc]
      exact coCartesianArrowsOver.arrow_map.trans (congrArg (_ ≫ ·) gammaArrows_eq))

theorem arrowsToNatural_fst : arrowsToNatural q ≫ pullback.fst _ _ =
    coCartesianArrowsOver.arrow _ gammaArrows :=
  pullback.lift_fst _ _ _

theorem arrowsToNatural_snd : arrowsToNatural q ≫ pullback.snd _ _ =
    coCartesianArrowsOver.proj _ gammaArrows :=
  pullback.lift_snd _ _ _

theorem range_arrowsToNatural : Subcomplex.range (arrowsToNatural q) ≤ lmNaturalInert q := by
  rintro n _ ⟨x, rfl⟩ v
  refine (isInertOver_edge_iff q _).2 ?_
  rw [← NatTrans.naturality_apply, ← NatTrans.comp_app_apply, arrowsToNatural_fst]
  exact coCartesianArrowsOver.isCoCartesianEdge_arrow _

theorem range_inertArrow : Subcomplex.range (inertArrow q) ≤
    coCartesianArrows (q ≫ lmNerveIso.hom) := by
  rintro n _ ⟨x, rfl⟩ v
  have h := (isInertOver_edge_iff q _).1 (x.2 v)
  rwa [NatTrans.naturality_apply] at h

/-- The objects of `M^⊛`, as coCartesian arrows. -/
def naturalToArrows : (lmNaturalInert q : SSet.{u}) ⟶ forgetArrows q :=
  pullback.lift (Subcomplex.lift _ (range_inertArrow q))
    ((lmNaturalInert q).ι ≫ lmNaturalProj q) (by
      rw [← Category.assoc, Subcomplex.lift_ι, Functor.map_comp, inertArrow, Category.assoc,
        pullback.condition_assoc, lmNaturalProj, gammaArrows_eq, Category.assoc])

theorem naturalToArrows_arrow :
    naturalToArrows q ≫ coCartesianArrowsOver.arrow _ gammaArrows = inertArrow q := by
  rw [coCartesianArrowsOver.arrow, naturalToArrows, pullback.lift_fst_assoc, Subcomplex.lift_ι]

theorem naturalToArrows_proj : naturalToArrows q ≫ coCartesianArrowsOver.proj _ gammaArrows =
    (lmNaturalInert q).ι ≫ lmNaturalProj q :=
  pullback.lift_snd _ _ _

/-- The infinity-category `M^⊛` is that of the coCartesian arrows over the morphisms that forget
the module. -/
def arrowsIso : forgetArrows q ≅ (lmNaturalInert q : SSet.{u}) where
  hom := Subcomplex.lift (arrowsToNatural q) (range_arrowsToNatural q)
  inv := naturalToArrows q
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (coCartesianArrows (q ≫ lmNerveIso.hom)).ι, Category.id_comp,
        Category.assoc, Category.assoc]
      refine (congrArg (_ ≫ ·) (naturalToArrows_arrow q)).trans ?_
      rw [inertArrow, Subcomplex.lift_ι_assoc, arrowsToNatural_fst]
    · rw [Category.id_comp, Category.assoc]
      refine (congrArg (_ ≫ ·) (naturalToArrows_proj q)).trans ?_
      rw [Subcomplex.lift_ι_assoc, lmNaturalProj, arrowsToNatural_snd]
  inv_hom_id := by
    rw [← cancel_mono (lmNaturalInert q).ι, Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, arrowsToNatural_fst, naturalToArrows_arrow, inertArrow]
    · rw [Category.assoc, arrowsToNatural_snd, naturalToArrows_proj, lmNaturalProj]

end InfinityCat.LinearFunctors
