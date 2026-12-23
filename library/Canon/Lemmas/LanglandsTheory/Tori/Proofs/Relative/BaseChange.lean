import Canon.Lemmas.CategoryTheory.UniversalArrowExchange
import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.AdjointableOfRightAdjoint
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.LanglandsTheory.Tori.Relative.Correspondence

/-!
# Base change of universal and couniversal arrows along strict squares

Let pushforward along `f : X ⟶ Y` be pointwise and let `g : Y' ⟶ Y` be a left fibration, with
strict base change `a : X' ⟶ X`, `f' : X' ⟶ Y'`.  Arrows out of values of pullback along `f`
through which all such factor uniquely go to such arrows for `f'`, and arrows universal to
pullback along `g` go to arrows universal to pullback along `a`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `LanglandsTheory.bijective_push_of_couniversal`: couniversal arrows along `f`.
* `LanglandsTheory.isUniversalArrowTo_push_of_pointwise`: universal arrows along `g`.
* `LanglandsTheory.isIso_homEquiv_push`: arrows with invertible transpose along `f`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma
open DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {X Y X' Y' : Prestack k} {f : X ⟶ Y} (hP : HasPointwisePushforward f)
  {g : Y' ⟶ Y} (hg : SSet.leftFibrations (dgPointsMap g)) {a : X' ⟶ X} {f' : X' ⟶ Y'}
  (hsq : CategoryTheory.IsPullback (dgPointsMap a) (dgPointsMap f') (dgPointsMap f) (dgPointsMap g))

include hP hg hsq in
/-- Every sheaf on `X` has a couniversal arrow that stays one along the square. -/
theorem exists_couniversal_pushed (w : a ≫ f = f' ≫ g) (W : qcohHo.obj (op X)) :
    ∃ (M : qcohHo.obj (op Y)) (ε : (sheafPullback f).obj M ⟶ W),
      (∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback f).map φ ≫ ε) ∧
      ∀ N, Function.Bijective fun φ : N ⟶ (sheafPullback g).obj M =>
        (sheafPullback f').map φ ≫
          eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square w).symm M) ≫
            (sheafPullback a).map ε := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints Y'
  have := (isStableCategory_qcoh X).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  have := (isStableCategory_qcoh X').quasicategory
  have := (isStableCategory_qcoh Y').quasicategory
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_extensions hM f rfl hq hP
    (isStableCategory_qcoh _).quasicategory (isStableCategory_qcoh _).quasicategory
  have hQ : underlyingPullback f ≫ underlyingPullback a =
      underlyingPullback g ≫ underlyingPullback f' := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  obtain ⟨d₀, rfl⟩ := HomotopyCategory.mk_surjective W
  let d : (QCoh X : SSet.{u + 1}) _⦋0⦌ := d₀
  have hd := adj.isStronglyFinal_counitObject d
  replace hd := (congrArg IsStronglyFinal
    (Adjunction.counitObject_eq_pointOfEdge adj d)).mp hd
  refine ⟨HomotopyCategory.mk (G.hom.app _ d),
    HomotopyCategory.homMk (adj.counitArrow d).toTruncated, fun N₀ => ?_, fun M₀ => ?_⟩
  · obtain ⟨x₀, rfl⟩ := HomotopyCategory.mk_surjective N₀
    exact overObjects.bijective_map_comp_of_isStronglyFinal
      (F := underlyingPullback f) hd (x₀ : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
  · obtain ⟨x₀, rfl⟩ := HomotopyCategory.mk_surjective M₀
    let x : (QCoh Y' : SSet.{u + 1}) _⦋0⦌ := x₀
    let v : (QCoh Y : SSet.{u + 1}) _⦋0⦌ := G.hom.app _ d
    let ε₀ : SSet.Edge ((underlyingPullback f).app _ v) d := adj.counitArrow d
    have hv : (underlyingPullback a).app _ ((underlyingPullback f).app _ v) =
        (underlyingPullback f').app _ ((underlyingPullback g).app _ v) :=
      app_app_eq_of_square hQ v
    let ε₁ := SSet.Edge.map ε₀ (underlyingPullback a)
    let ε' := ε₁.ofEq hv rfl
    have h := isStronglyFinal_mapSquare_counitObject hM f rfl hq hP adj hg hsq hQ d
    rw [Adjunction.counitObject_eq_pointOfEdge, ← SSet.yonedaEquiv_comp,
      overObjects.pointOfEdge_mapSquare (adj.counitArrow d) ε' rfl] at h
    refine (congrArg Function.Bijective (funext fun g => congrArg (_ ≫ ·) ?_)).mp
      (overObjects.bijective_map_comp_of_isStronglyFinal h x)
    exact (eqToHom_comp_homMk ε₁ hv _).symm

include hP hg hsq in
/-- **Couniversal arrows along `f` go to couniversal arrows along `f'`.** -/
theorem bijective_push_of_couniversal (w : a ≫ f = f' ≫ g) {M : qcohHo.obj (op Y)}
    {W : qcohHo.obj (op X)} (θ : (sheafPullback f).obj M ⟶ W)
    (hθ : ∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback f).map φ ≫ θ)
    (N : qcohHo.obj (op Y')) :
    Function.Bijective fun φ : N ⟶ (sheafPullback g).obj M =>
      (sheafPullback f').map φ ≫
        eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square w).symm M) ≫
          (sheafPullback a).map θ := by
  obtain ⟨M', ε, hε, hεp⟩ := exists_couniversal_pushed hP hg hsq w W
  obtain ⟨i, hi : (sheafPullback f).map i ≫ ε = θ⟩ := (hε M).2 θ
  obtain ⟨j, hj : (sheafPullback f).map j ≫ θ = ε⟩ := (hθ M').2 ε
  have : IsIso i := ⟨j, (hθ M).1 (by simp [hj, hi]), (hε M').1 (by simp [hi, hj])⟩
  have hn := CategoryTheory.Functor.congr_hom (sheafPullback_square w) i
  dsimp at hn
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((hεp N).comp ((asIso ((sheafPullback g).map i)).homToEquiv (Z := N)).bijective)
  simp only [Function.comp_apply, Iso.homToEquiv_apply, asIso_hom, Functor.map_comp,
    Category.assoc]
  rw [← hi, Functor.map_comp, hn]
  simp

include hP hg hsq in
/-- **Universal arrows along `g` go to universal arrows along `a`.** -/
theorem isUniversalArrowTo_push_of_pointwise (w : a ≫ f = f' ≫ g) {M : qcohHo.obj (op Y')}
    {N : qcohHo.obj (op Y)} {η : M ⟶ (sheafPullback g).obj N}
    (hη : (sheafPullback g).IsUniversalArrowTo η) :
    (sheafPullback a).IsUniversalArrowTo ((sheafPullback f').map η ≫
      eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square w).symm N)) :=
  Functor.IsUniversalArrowTo.map_of_final (u := sheafPullback f) (v := sheafPullback f')
    (sheafPullback_square w).symm hη fun W => exists_couniversal_pushed hP hg hsq w W

include hP hg hsq in
/-- **Arrows whose transpose along `f` is invertible go to such arrows along `f'`.** -/
theorem isIso_homEquiv_push (w : a ≫ f = f' ≫ g) {R : qcohHo.obj (op X) ⥤ qcohHo.obj (op Y)}
    (adj : sheafPullback f ⊣ R) {R' : qcohHo.obj (op X') ⥤ qcohHo.obj (op Y')}
    (adj' : sheafPullback f' ⊣ R') {M : qcohHo.obj (op Y)} {W : qcohHo.obj (op X)}
    {W' : qcohHo.obj (op X')} (θ : (sheafPullback f).obj M ⟶ W)
    (hθ : IsIso (adj.homEquiv _ _ θ)) (i : (sheafPullback a).obj W ⟶ W') [IsIso i] :
    IsIso (adj'.homEquiv _ _
      ((eqToIso (sheafPullback_square w)).inv.app M ≫ (sheafPullback a).map θ ≫ i)) :=
  isIso_homEquiv_of_bijective_push adj' (sheafPullback_square w) θ
    (bijective_push_of_couniversal hP hg hsq w θ ((isIso_homEquiv_iff_bijective adj θ).1 hθ)) i

end LanglandsTheory
