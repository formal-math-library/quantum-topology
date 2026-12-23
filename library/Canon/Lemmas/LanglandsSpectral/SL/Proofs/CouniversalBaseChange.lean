import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal
import Canon.Lemmas.LanglandsSpectral.SL.CouniversalArrows
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine

/-!
# Base change of couniversal arrows along strict squares

Let `ev : Y ⟶ W` have perfect fibres over affines and `s : W₀ ⟶ W` be a left fibration on points,
with strict base change `res : Y₀ ⟶ W₀`.  An arrow `ev^* g ⟶ y` through which all arrows out of
values of `ev^*` factor uniquely restricts to one with the same property for `res^*`: pushforward
commutes with pullback along `s`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_op_of_isPullback`: base change on homotopy categories.
* `LanglandsSpectral.bijective_couniversal_of_isPullback`: the same for edges.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {Y W W₀ Y₀ : Prestack k} (ev : Y ⟶ W)
  (hev : ∀ (A : Prestack k) (a : A ⟶ W),
    (∃ y : (dgPoints A : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
      InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct a ev) : SSet.{u + 1}) ∧
        ∀ x : (QCoh (fibreProduct a ev) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
          InfinityCat.IsDualisable (qcohProj (fibreProduct a ev)) x)
  (s : W₀ ⟶ W) (hs : SSet.leftFibrations s.hom.left) (res : Y₀ ⟶ W₀) (t : Y₀ ⟶ Y)
  (h : IsPullback res.hom.left t.hom.left s.hom.left ev.hom.left) (w : res ≫ s = t ≫ ev)

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- The comparison with the path replacement commutes with the strict square. -/
theorem lift_toPathReplacement :
    fibreProduct.lift res t w ≫ fibreProduct.toPathReplacement s ev =
      t ≫ pathReplacement.incl ev := by
  rw [show pathReplacement.incl ev = fibreProduct.lift ev (𝟙 Y)
    ((Category.comp_id ev).trans (Category.id_comp ev).symm) from rfl]
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst_assoc,
      Category.assoc, fibreProduct.lift_fst, w]
  · rw [Category.assoc, fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd,
      Category.assoc, fibreProduct.lift_snd, Category.comp_id]
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibreProduct.toPathReplacement_path s ev)).trans ?_)
    refine (fibreProduct.lift_path res t w).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (fibreProduct.lift_path ev (𝟙 Y) _))).symm
    rw [w, Category.comp_id]
    exact Category.assoc _ _ _

section Exchange

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- Couniversal arrows for a left adjoint across a square whose exchange map is invertible. -/
private theorem isUniversalArrowTo_op_of_isStronglyFinal {C D C' D' : SSet.QCat.{u}} {p : C ⟶ D}
    {G : D ⟶ C} {f : C' ⟶ D'} {G' : D' ⟶ C'} (adj : InfinityCat.Adjunction p G)
    (adj' : InfinityCat.Adjunction f G') {s : C ⟶ C'} {a : D ⟶ D'}
    (hQ : p.hom ≫ a.hom = s.hom ≫ f.hom)
    (hfin : ∀ x, IsStronglyFinal ((overObjects.mapSquare s.hom a.hom hQ rfl).app _
      (adj.counitObject x))) {P A S F}
    (hP : P = HoCat.functor p) (hA : A = HoCat.functor a) (hS : S = HoCat.functor s)
    (hF : F = HoCat.functor f) (e : P ⋙ A = S ⋙ F) {M y} (η : P.obj M ⟶ y)
    (hη : P.op.IsUniversalArrowTo (N := op M) η.op) :
    F.op.IsUniversalArrowTo (N := op (S.obj M))
      (eqToHom (Functor.congr_obj e M).symm ≫ A.map η).op := by
  subst hP hA hS hF
  let adjH := adj.homotopyCategoryAdjunction
  let adjH' := adj'.homotopyCategoryAdjunction
  refine isUniversalArrowTo_op_of_square adjH e ?_ hη
  obtain ⟨x, rfl⟩ : ∃ x : D.obj _⦋0⦌, HomotopyCategory.mk x = y := HomotopyCategory.mk_surjective y
  refine (isUniversalArrowTo_op_iff adjH' _).2 ?_
  have hx : a.hom.app (op ⦋0⦌) (p.hom.app _ (G.hom.app _ x)) =
      f.hom.app _ (s.hom.app _ (G.hom.app _ x)) := by
    rw [← NatTrans.comp_app_apply, hQ, NatTrans.comp_app_apply]
  let ε : Edge (f.hom.app _ (s.hom.app _ (G.hom.app _ x))) (a.hom.app _ x) :=
    ((adj.counitArrow x).map a.hom).ofEq hx rfl
  have h := hfin x
  rw [InfinityCat.Adjunction.counitObject_eq_pointOfEdge, ← SSet.yonedaEquiv_comp,
    overObjects.pointOfEdge_mapSquare (adj.counitArrow x) ε rfl] at h
  refine Eq.mp (congrArg (fun m => IsIso (adjH'.homEquiv _ _ m)) ?_)
    ((adj'.isStronglyFinal_pointOfEdge_iff ε).1 h)
  exact (eqToHom_comp_homMk ((adj.counitArrow x).map a.hom) hx _).symm

/-- Bijectivity for classes of edges from a square that keeps couniversal arrows. -/
private theorem bijective_map_comp_homMk {C D C' D' : SSet.QCat.{u}} {v : C ⟶ D} {s : C ⟶ C'}
    {r : C' ⟶ D'} {t : D ⟶ D'} {V S R T} (hV : V = HoCat.functor v) (hS : S = HoCat.functor s)
    (hR : R = HoCat.functor r) (hT : T = HoCat.functor t) (e : V ⋙ T = S ⋙ R)
    (he : v.hom ≫ t.hom = s.hom ≫ r.hom)
    (H : ∀ {M y} (θ : V.obj M ⟶ y), V.op.IsUniversalArrowTo (N := op M) θ.op →
      R.op.IsUniversalArrowTo (N := op (S.obj M))
        (eqToHom (Functor.congr_obj e M).symm ≫ T.map θ).op)
    {g : C.obj _⦋0⦌} {y : D.obj _⦋0⦌} (θ : Edge (v.hom.app _ g) y)
    (hθ : ∀ Z : ((SSet.truncation 2).obj C.obj).HomotopyCategory,
      Function.Bijective fun φ : Z ⟶ HomotopyCategory.mk g =>
        (HoCat.functor v).map φ ≫ HomotopyCategory.homMk θ.toTruncated)
    (m : Edge (r.hom.app _ (s.hom.app _ g)) (t.hom.app _ y)) (hm : m.edge = t.hom.app _ θ.edge)
    (Z : ((SSet.truncation 2).obj C'.obj).HomotopyCategory) :
    Function.Bijective fun φ : Z ⟶ HomotopyCategory.mk (s.hom.app _ g) =>
      (HoCat.functor r).map φ ≫ HomotopyCategory.homMk m.toTruncated := by
  subst hV hS hR hT
  have hw : t.hom.app (op ⦋0⦌) (v.hom.app _ g) = r.hom.app _ (s.hom.app _ g) := by
    rw [← NatTrans.comp_app_apply, he, NatTrans.comp_app_apply]
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => congrArg (_ ≫ ·) ?_))
    ((isUniversalArrowTo_op_iff_bijective _).1
      (H _ ((isUniversalArrowTo_op_iff_bijective _).2 hθ)) Z)
  refine (eqToHom_comp_homMk (θ.map t.hom) hw _).trans ?_
  exact congrArg (fun f : Edge _ _ => HomotopyCategory.homMk f.toTruncated) (Edge.ext hm.symm)

end Exchange

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- Pullback on homotopy categories is induced by pullback. -/
private theorem sheafPullback_eq_functor [Algebra ℚ k] {X Z : Prestack k} (f : X ⟶ Z)
    (hX : Quasicategory (QCoh X : SSet.{u + 1})) (hZ : Quasicategory (QCoh Z : SSet.{u + 1})) :
    sheafPullback f = HoCat.functor (C := ⟨_, hZ⟩) (D := ⟨_, hX⟩)
      (ObjectProperty.homMk (underlyingPullback f)) := rfl

include hev in
/-- Base change along the path replacement carries couniversal arrows to couniversal ones. -/
theorem isUniversalArrowTo_op_toPathReplacement {M : qcohHo.obj (op W)}
    {y : qcohHo.obj (op (pathReplacement ev))}
    (η : (sheafPullback (pathReplacement.proj ev)).obj M ⟶ y)
    (hη : (sheafPullback (pathReplacement.proj ev)).op.IsUniversalArrowTo (N := op M) η.op)
    (e : sheafPullback (pathReplacement.proj ev) ⋙
        sheafPullback (fibreProduct.toPathReplacement s ev) =
      sheafPullback s ⋙ sheafPullback (fibreProduct.fst s ev)) :
    (sheafPullback (fibreProduct.fst s ev)).op.IsUniversalArrowTo
      (N := op ((sheafPullback s).obj M))
      (eqToHom (Functor.congr_obj e M).symm ≫
        (sheafPullback (fibreProduct.toPathReplacement s ev)).map η).op := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  obtain ⟨G, adjP, -⟩ := exists_cocontinuous_pushforward_proj_of_perfect_fibres hq ev hev
  have hW := (underlyingQCat (qcohMonoidal hq W)).property
  have hP := (underlyingQCat (qcohMonoidal hq (pathReplacement ev))).property
  have hF := (underlyingQCat (qcohMonoidal hq (fibreProduct s ev))).property
  have hW₀ := (underlyingQCat (qcohMonoidal hq W₀)).property
  obtain ⟨G', ⟨adj'⟩⟩ := exists_adjunction_fst ev s hq.1 hq₁ (isEquivalence_toAnimated k)
    (fun Z g₀ z _ => hasPointwisePushforward_fst_slice hq ev hev Z g₀ z) hF hW₀
  let adj : InfinityCat.Adjunction (C := ⟨_, hW⟩) (D := ⟨_, hP⟩)
      (ObjectProperty.homMk (underlyingPullback (pathReplacement.proj ev))) G := adjP
  have hQ : underlyingPullback (pathReplacement.proj ev) ≫
      underlyingPullback (fibreProduct.toPathReplacement s ev) =
        underlyingPullback s ≫ underlyingPullback (fibreProduct.fst s ev) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp,
      fibreProduct.toPathReplacement_proj]
  exact isUniversalArrowTo_op_of_isStronglyFinal adj adj'
    (s := ObjectProperty.homMk (underlyingPullback s))
    (a := ObjectProperty.homMk (underlyingPullback (fibreProduct.toPathReplacement s ev))) hQ
    (isStronglyFinal_mapSquare_toPathReplacement ev s hq.1 hq₁
      (hasPointwisePushforward_proj_of_perfect_fibres hq ev hev) adj hQ)
    (sheafPullback_eq_functor _ hP hW) (sheafPullback_eq_functor _ hF hP)
    (sheafPullback_eq_functor _ hW₀ hW) (sheafPullback_eq_functor _ hF hW₀) e η hη

include hev hs h w in
/-- **Base change of couniversal arrows**, on homotopy categories. -/
theorem isUniversalArrowTo_op_of_isPullback {g : qcohHo.obj (op W)} {y : qcohHo.obj (op Y)}
    (θ : (sheafPullback ev).obj g ⟶ y)
    (hθ : (sheafPullback ev).op.IsUniversalArrowTo (N := op g) θ.op)
    (e : sheafPullback ev ⋙ sheafPullback t = sheafPullback s ⋙ sheafPullback res) :
    (sheafPullback res).op.IsUniversalArrowTo (N := op ((sheafPullback s).obj g))
      (eqToHom (Functor.congr_obj e g).symm ≫ (sheafPullback t).map θ).op := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  let P := sheafPullback (pathReplacement.proj ev)
  let A := sheafPullback (fibreProduct.toPathReplacement s ev)
  have eA : P ⋙ A = sheafPullback s ⋙ sheafPullback (fibreProduct.fst s ev) :=
    sheafPullback_square (fibreProduct.toPathReplacement_proj s ev)
  -- along the equivalences to the map itself and to its strict base change
  let ι := fibreProduct.lift res t w
  have := (isPointwiseEquivalence_lift_left hs h w).isEquivalence_qcohHo_map
  have := isEquivalence_qcohHo_map_incl ev
  have eI : P ⋙ sheafPullback (pathReplacement.incl ev) = sheafPullback ev :=
    (sheafPullback_comp _ _).symm.trans (congrArg _ (pathReplacement.incl_proj ev))
  have hcomp := lift_toPathReplacement ev s res t w
  have eK : sheafPullback (fibreProduct.fst s ev) ⋙ sheafPullback ι = sheafPullback res :=
    (sheafPullback_comp _ _).symm.trans (congrArg _ (fibreProduct.lift_fst res t w))
  have eV : A ⋙ sheafPullback ι = sheafPullback (pathReplacement.incl ev) ⋙ sheafPullback t :=
    sheafPullback_square hcomp
  exact isUniversalArrowTo_op_of_equivalences eI eK eA eV e
    (fun _ η hη => isUniversalArrowTo_op_toPathReplacement ev hev s η hη eA) θ hθ

include hev hs h w in
/-- **Base change of couniversal edges.** -/
theorem bijective_couniversal_of_isPullback {g : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (θ : Edge ((underlyingPullback ev).app _ g) y)
    (hθ : ∀ Z : qcohHo.obj (op W), Function.Bijective fun φ : Z ⟶ HomotopyCategory.mk g =>
      (sheafPullback ev).map φ ≫ HomotopyCategory.homMk θ.toTruncated)
    (m : Edge ((underlyingPullback res).app _ ((underlyingPullback s).app _ g))
      ((underlyingPullback t).app _ y))
    (hm : m.edge = (underlyingPullback t).app _ θ.edge) :
    ∀ Z : qcohHo.obj (op W₀), Function.Bijective
      fun φ : Z ⟶ HomotopyCategory.mk ((underlyingPullback s).app _ g) =>
        (sheafPullback res).map φ ≫ HomotopyCategory.homMk m.toTruncated := by
  have : InnerFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have he : underlyingPullback ev ≫ underlyingPullback t =
      underlyingPullback s ≫ underlyingPullback res := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  have e := sheafPullback_square w.symm
  have hW := quasicategory_qcoh W
  have hY := quasicategory_qcoh Y
  have hW₀ := quasicategory_qcoh W₀
  have hY₀ := quasicategory_qcoh Y₀
  exact bijective_map_comp_homMk (C := ⟨_, hW⟩) (D := ⟨_, hY⟩) (C' := ⟨_, hW₀⟩) (D' := ⟨_, hY₀⟩)
    (v := ObjectProperty.homMk (underlyingPullback ev))
    (s := ObjectProperty.homMk (underlyingPullback s))
    (r := ObjectProperty.homMk (underlyingPullback res))
    (t := ObjectProperty.homMk (underlyingPullback t))
    (sheafPullback_eq_functor _ hY hW) (sheafPullback_eq_functor _ hW₀ hW)
    (sheafPullback_eq_functor _ hY₀ hW₀) (sheafPullback_eq_functor _ hY₀ hY)
    e he (fun θ hθ => isUniversalArrowTo_op_of_isPullback ev hev s hs res t h w θ hθ e) θ hθ m hm

end LanglandsSpectral

end
