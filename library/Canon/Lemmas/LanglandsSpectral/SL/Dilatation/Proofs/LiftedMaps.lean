import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPullback
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.HigherCat.SphereLiftEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.DiscMaps
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.MappingSpaces
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.HomFibre
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Maps of semifree algebras on lifted mapping objects

Precomposition and composition at the end on the lifted mapping objects are those of algebras; the
fibrations and weak equivalences of mapping spaces used in the dilatation lift.

## Main results

* `LanglandsSpectral.Dilatation.fibration_homCorner`
* `LanglandsSpectral.Dilatation.isWeakEquivalence_postHom_collapse`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory HomotopicalAlgebra
  DerivedGeometry DerivedGeometry.CellExtension CommDGAlgCat CoherentNerve InfinityCat
  InfinityCat.KanExtensions
open SSet.modelCategoryQuillen
open LanglandsSpectral.SliceNerve

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k]

/-- Composable maps of semifree algebras. -/
theorem homOfMap_comp_eq {X Y Z : (semifreeAlgebras k).Obj} {f : X.1 ⟶ Y.1} {f' : Y.1 ⟶ Z.1}
    {f'' : X.1 ⟶ Z.1} (h : f ≫ f' = f'') : homOfMap f ≫ homOfMap f' = homOfMap f'' :=
  (homOfMap_comp f f').symm.trans (congrArg (fun e : X.1 ⟶ Z.1 => homOfMap e) h)

/-- Precomposition on lifted mapping objects is precomposition of algebras. -/
theorem preHom_homOfMap {X Y : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1)
    (Z : (semifreeAlgebras k).Obj) :
    preHom (homOfMap f) Z = SSet.uliftFunctor.{u + 1, u}.map (mapsPrecomp Z.1 f) :=
  congrArg SSet.uliftFunctor.{u + 1, u}.map (DerivedGeometry.sPrecomp_homOfMap f Z)

/-- The underlying map of a precomposed simplex. -/
theorem equiv_preHom {X Y : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1)
    (Z : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) (y : (liftedHom Y Z).obj d) :
    mapsUnderFormsEquiv X.1 Z.1 d ((preHom (homOfMap f) Z).app d y).down =
      f ≫ mapsUnderFormsEquiv Y.1 Z.1 d y.down :=
  (congrArg (fun F : sHom Y Z ⟶ sHom X Z => mapsUnderFormsEquiv X.1 Z.1 d (F.app d y.down))
    (DerivedGeometry.sPrecomp_homOfMap f Z)).trans
      (mapsUnderFormsEquiv_mapsPrecomp Z.1 f d y.down)

/-- The underlying map of a simplex composed at the end. -/
theorem equiv_postHom (B : (semifreeAlgebras k).Obj) {Y Z : (semifreeAlgebras k).Obj}
    (f : Y.1 ⟶ Z.1) (d : SimplexCategoryᵒᵖ) (y : (liftedHom B Y).obj d) :
    mapsUnderFormsEquiv B.1 Z.1 d ((postHom B (homOfMap f)).app d y).down =
      mapsUnderFormsEquiv B.1 Y.1 d y.down ≫ (tensorFormsHom f).app d :=
  mapsUnderFormsEquiv_sComp y.down _

/-- Composition on lifted mapping objects is composition of algebras. -/
theorem postHom_homOfMap (B : (semifreeAlgebras k).Obj) {Y Z : (semifreeAlgebras k).Obj}
    (f : Y.1 ⟶ Z.1) :
    postHom B (homOfMap f) = SSet.uliftFunctor.{u + 1, u}.map (mapsPostcomp B.1 f) := by
  ext d y
  exact ULift.ext _ _ ((mapsUnderFormsEquiv B.1 Z.1 d).injective
    ((equiv_postHom B f d y).trans (mapsUnderFormsEquiv_postcomp f d y.down).symm))

/-- Lifting preserves pullback squares. -/
theorem isPullback_uliftFunctor_map {P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z}
    {f' : Y ⟶ Z} (h : IsPullback a b f f') :
    IsPullback (SSet.uliftFunctor.{u + 1, u}.map a) (SSet.uliftFunctor.{u + 1, u}.map b)
      (SSet.uliftFunctor.{u + 1, u}.map f) (SSet.uliftFunctor.{u + 1, u}.map f') := by
  have : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{u + 1, u} :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u + 1, u}))
  exact h.map _

/-- Pullback squares of mapping spaces lift. -/
theorem isPullback_preHom {A B C P : (semifreeAlgebras k).Obj} {f : A.1 ⟶ B.1} {f' : A.1 ⟶ C.1}
    {i : B.1 ⟶ P.1} {j : C.1 ⟶ P.1} {Z : (semifreeAlgebras k).Obj}
    (h : IsPullback (mapsPrecomp Z.1 i) (mapsPrecomp Z.1 j) (mapsPrecomp Z.1 f)
      (mapsPrecomp Z.1 f')) :
    IsPullback (preHom (homOfMap i) Z) (preHom (homOfMap j) Z) (preHom (homOfMap f) Z)
      (preHom (homOfMap f') Z) := by
  simp only [preHom_homOfMap]
  exact isPullback_uliftFunctor_map h

variable [Algebra ℚ k]

/-- Restriction along cells is a Kan fibration. -/
theorem fibration_preHom {A : (semifreeAlgebras k).Obj} (P : CellExtension A.1)
    (Z : (semifreeAlgebras k).Obj) :
    Fibration (preHom (homOfMap (X := A) (Y := semifreeTotal P) P.incl) Z) := by
  rw [preHom_homOfMap]
  have : Fibration (mapsPrecomp Z.1 P.incl) :=
    P.fibration_mapsPrecomp_incl (eq_zero_of_isSemifree_of_neg A.2) Z.1
  exact SSet.Ulift.fibration_map _

/-- The disc, as a semifree algebra. -/
abbrev discObj (A : (semifreeAlgebras k).Obj) (g : zeroCycles A.1) : (semifreeAlgebras k).Obj :=
  ⟨disc g, isSemifree_disc A.2 g⟩

/-- The Koszul algebra of one cycle, as a semifree algebra. -/
abbrev koszulCellObj (A : (semifreeAlgebras k).Obj) (g : zeroCycles A.1) :
    (semifreeAlgebras k).Obj :=
  semifreeTotal (B := A) (oneCell g.2.1 g.2.2)

/-- Composition with the collapse is a weak equivalence. -/
theorem isWeakEquivalence_postHom_collapse (B A : (semifreeAlgebras k).Obj)
    (g : zeroCycles A.1) :
    HigherCat.IsWeakEquivalence
      (postHom B (homOfMap (X := discObj A g) (Y := A) (collapse g))) := by
  rw [postHom_homOfMap]
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
        (HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_)))
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_mapsPostcomp (collapse g) (surjective_collapse g)
    (collapse_exists_primitive g) B.2 n

/-- The map to the compatible pairs is a Kan fibration. -/
theorem fibration_homCorner {R : (semifreeAlgebras k).Obj} (E : CellExtension R.1)
    {S T : (semifreeAlgebras k).Obj} (f : S.1 ⟶ T.1) {h : zeroCycles S.1}
    {s : T.1.obj.carrier →ₗ[k] S.1.obj.carrier} {D : S.1.obj.carrier →ₗ[k] S.1.obj.carrier}
    (H : IsSplitQuotient f h s D) :
    Fibration (homCorner (homOfMap (X := R) (Y := semifreeTotal E) E.incl) (homOfMap f)) := by
  have : Fibration (mapsCorner E f) :=
    fibration_mapsCorner E f (eq_zero_of_isSemifree_of_neg R.2) H
  have : Fibration (SSet.uliftFunctor.{u + 1, u}.map (mapsCorner E f)) :=
    SSet.Ulift.fibration_map _
  have sq := isPullback_uliftFunctor_map
    (IsPullback.of_hasPullback (mapsPostcomp R.1 f) (mapsPrecomp T.1 E.incl))
  rw [← postHom_homOfMap R f, ← preHom_homOfMap (X := R) (Y := semifreeTotal E) E.incl T] at sq
  have e : homCorner (homOfMap (X := R) (Y := semifreeTotal E) E.incl) (homOfMap f) =
      SSet.uliftFunctor.{u + 1, u}.map (mapsCorner E f) ≫ sq.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (((preHom_homOfMap (X := R) (Y := semifreeTotal E)
        E.incl S).trans ?_).trans (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg (_ ≫ ·) sq.isoPullback_hom_fst.symm)
      exact (congrArg SSet.uliftFunctor.{u + 1, u}.map
        (pullback.lift_fst (f := mapsPostcomp R.1 f) (g := mapsPrecomp T.1 E.incl)
          (mapsPrecomp S.1 E.incl) (mapsPostcomp E.total f) _).symm).trans (Functor.map_comp _ _ _)
    · refine (pullback.lift_snd _ _ _).trans (((postHom_homOfMap (semifreeTotal E) f).trans
        ?_).trans (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg (_ ≫ ·) sq.isoPullback_hom_snd.symm)
      exact (congrArg SSet.uliftFunctor.{u + 1, u}.map
        (pullback.lift_snd (f := mapsPostcomp R.1 f) (g := mapsPrecomp T.1 E.incl)
          (mapsPrecomp S.1 E.incl) (mapsPostcomp E.total f) _).symm).trans (Functor.map_comp _ _ _)
  rw [e]
  exact (fibration_iff _).2 ((MorphismProperty.cancel_right_of_respectsIso J.rlp
    (SSet.uliftFunctor.{u + 1, u}.map (mapsCorner E f)) sq.isoPullback.hom).2
      ((fibration_iff _).1 this))

end LanglandsSpectral.Dilatation
