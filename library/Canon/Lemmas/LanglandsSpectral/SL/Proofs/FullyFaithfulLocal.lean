import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointwiseCriterion
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.LanglandsSpectral.SL.StronglyInitialLocal

/-!
# Full faithfulness of pullback of sheaves is local on the target

Let `p : X ⟶ Y` be a map of prestacks over a field of characteristic zero.  If pullback of sheaves
from the path replacement of every affine point of `Y` to the fibre product is fully faithful, so
is pullback along `p`: the identity of a pulled back sheaf is then universal at all points.

## Main results

* `LanglandsSpectral.exists_point_pathReplacement`: points as strongly initial ones.
* `LanglandsSpectral.full_and_faithful_sheafPullback_of_forall_spec`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Every dg point is the image of a strongly initial one of the path replacement of an affine
point. -/
theorem exists_point_pathReplacement (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Y : Prestack k} (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ Y)
      (y : (dgPoints (pathReplacement t) : SSet.{u + 1}) _⦋0⦌),
      InfinityCat.IsStronglyInitial y ∧ (dgPointsMap (pathReplacement.proj t)).app _ y = w := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨⟨x, R⟩, hw⟩ := w
  let A := (toAnimated k).app _ R
  obtain ⟨f, hf, hfx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Spec A).proj (InfinityCat.HomInitial.isStronglyInitial_identity A) x
    (hw.trans (Spec.proj_identityPoint A).symm)
  let t : Spec A ⟶ Y := ObjectProperty.homMk (Over.homMk f hf)
  let y₀ : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(Spec.identityPoint A, R), Spec.proj_identityPoint A⟩
  refine ⟨A, t, (dgPointsMap (pathReplacement.incl t)).app _ y₀, ?_, ?_⟩
  · refine isStronglyInitial_dgPoint_of_point hT _ ?_
    refine (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
      (φ := Hom.points (fibreProduct.snd (𝟙 Y) t))
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id t.hom Y.property) _).1 ?_
    exact (congrArg (fun m : Spec A ⟶ Spec A => InfinityCat.IsStronglyInitial
      ((Hom.points m).app (op ⦋0⦌) (Spec.identityPoint A))) (pathReplacement.incl_snd t)).mpr
        (InfinityCat.HomInitial.isStronglyInitial_identity A)
  · rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, pathReplacement.incl_proj]
    exact Subtype.ext (Prod.ext hfx rfl)

variable {X Y : Prestack k}

/-- The identity of a pulled back object is universal for a fully faithful functor. -/
theorem isUniversalArrowTo_eqToHom {C D : Type*} [Category C] [Category D] (G : D ⥤ C) [G.Full]
    [G.Faithful] {M : C} {N : D} (h : M = G.obj N) : G.IsUniversalArrowTo (eqToHom h) := by
  subst h
  intro W
  simpa only [eqToHom_refl, Category.id_comp] using
    (Functor.FullyFaithful.ofFullyFaithful G).map_bijective N W

/-- A functor with universal identities at all its values is fully faithful. -/
theorem full_and_faithful_of_isUniversalArrowTo_id {C D : Type*} [Category C] [Category D]
    (G : D ⥤ C) (h : ∀ N, G.IsUniversalArrowTo (𝟙 (G.obj N))) : G.Full ∧ G.Faithful := by
  refine ⟨⟨fun {N W} φ => ?_⟩, ⟨fun {N W} φ ψ e => (h N W).1 ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := (h N W).2 φ
    exact ⟨ψ, (Category.id_comp _).symm.trans hψ⟩
  · exact congrArg (𝟙 _ ≫ ·) e

/-- The identity of a pulled back sheaf is kept universal by a square whose second side has fully
faithful pullback. -/
theorem isKeptUniversal_id {X' Y' : Prestack k} {v : X' ⟶ X} {p : X ⟶ Y} {τ : X' ⟶ Y'}
    {w : Y' ⟶ Y} (h : v ≫ p = τ ≫ w) [(sheafPullback τ).Full] [(sheafPullback τ).Faithful]
    (N : qcohHo.obj (op Y)) : IsKeptUniversal h (𝟙 ((sheafPullback p).obj N)) := by
  unfold IsKeptUniversal
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact isUniversalArrowTo_eqToHom (sheafPullback τ) _

/-- **Pullback of sheaves is fully faithful as soon as it is over every affine point of the
target.** -/
theorem full_and_faithful_sheafPullback_of_forall_spec (p : X ⟶ Y)
    (h : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ Y),
      (sheafPullback (fibreProduct.toPathReplacement p t)).Full ∧
        (sheafPullback (fibreProduct.toPathReplacement p t)).Faithful) :
    (sheafPullback p).Full ∧ (sheafPullback p).Faithful := by
  have hT := isEquivalence_toAnimated (k := k)
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have := (leftFibrations_dgPointsAlgebra Y).innerFibration
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra Y)
  refine full_and_faithful_of_isUniversalArrowTo_id _ fun N => ?_
  obtain ⟨d, rfl⟩ : ∃ d : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj d : qcohHo.obj (op Y)) = N := ⟨_, rfl⟩
  let c : (QCoh X : SSet.{u + 1}) _⦋0⦌ := (underlyingPullback p).app _ d
  let e : Edge c ((underlyingPullback p).app _ d) := Edge.id c
  suffices hv : IsStronglyInitial (underObjects.ofEdge (G := underlyingPullback p) e) by
    have hu := isUniversalArrowTo_homMk_of_isStronglyInitial p e hv
    refine (congrArg (fun η => (sheafPullback p).IsUniversalArrowTo η) ?_).mp hu
    exact HomotopyCategory.homMk_id _
  let h₀ := dgPointsMap p
  have hsq : IsPullback (pullback.fst _ _) (pointModulesProj Y) (moduleFamilyProj k) _ :=
    IsPullback.of_hasPullback _ _
  have hga : h₀ ▷ InfinityCat.NFin.{u + 1} ≫ dgPoints.algebra Y ▷ _ =
      dgPoints.algebra X ▷ _ := by
    rw [← comp_whiskerRight, dgPointsMap_algebra]
  obtain ⟨F, hF, hFe, hc⟩ := sectionUnder.exists_section hsq hq hga c
  refine isStronglyInitial_of_forall_pulled hq hsq hga hF hFe
    (fun χ => family_underlyingPullback p χ) hc _ fun w => ?_
  obtain ⟨A, t, y, hy, rfl⟩ := exists_point_pathReplacement hT w
  obtain ⟨_, _⟩ := h A t
  let m : (dgPoints (pathReplacement t) : SSet.{u + 1}) ⟶ dgPoints Y :=
    dgPointsMap (pathReplacement.proj t)
  let τ := fibreProduct.toPathReplacement p t
  let μ : fibreProduct p t ⟶ X := fibreProduct.fst p t
  let ι : (dgPoints (fibreProduct p t) : SSet.{u + 1}) ⟶ Limits.pullback h₀ m :=
    pullback.lift (dgPointsMap μ) (dgPointsMap τ) (isPullback_dgPoints_toPathReplacement p t).w.symm
  have : IsIso ι := by
    have := isIso_pullbackLift_of_isPullback (ι := 𝟙 _) (Category.id_comp h₀)
      (isPullback_dgPoints_toPathReplacement p t)
    simpa only [Category.comp_id] using this
  have hι : ι ≫ pullback.snd h₀ m = dgPointsMap τ := pullback.lift_snd _ _ _
  have hι' : ι ≫ pullback.fst h₀ m = dgPointsMap μ := pullback.lift_fst _ _ _
  obtain ⟨G', hG'⟩ := fibreSections.exists_restrict (q := moduleFamilyProj k)
    (t := InfinityCat.NFin.pt.{u + 1} 1)
    (g := dgPoints.algebra (pathReplacement t) ▷ InfinityCat.NFin.{u + 1})
    (g' := pullback.snd h₀ m ▷ _ ≫ _) (a := pullback.snd h₀ m) rfl
  refine ⟨_, m, y, _, _, G',
    leftFibrations_dgPointsMap _ (pathReplacement.leftFibrations_points t), rfl, hy,
    by rw [← comp_whiskerRight, dgPointsMap_algebra], rfl, fun T φ => hG' φ,
    fun c' hc' v' hb hh => ?_⟩
  have hsq' : μ ≫ p = τ ≫ pathReplacement.proj t :=
    (fibreProduct.toPathReplacement_proj p t).symm
  have he := underlyingPullback_app_of_eq hsq' d
  let η := (e.map (underlyingPullback μ)).ofEq rfl he
  have hk : IsKeptUniversal hsq' (M := (SSet.hoObj c : qcohHo.obj (op X))) (N := SSet.hoObj d)
      (HomotopyCategory.homMk e.toTruncated) :=
    (congrArg (fun η => IsKeptUniversal hsq' η) (HomotopyCategory.homMk_id _)).mpr
      (isKeptUniversal_id hsq' (SSet.hoObj d))
  have hη := isUniversalArrowTo_homMk_map hsq' e hk he
  refine isStronglyInitial_of_isUniversalArrowTo hι rfl hG' (c₀ := (underlyingPullback μ).app _ c)
    (fun T => ?_) η hη ?_ ?_
  · refine (congrArg fibreSections.family (SSet.const_comp _ _).symm).trans
      ((family_underlyingPullback μ _).trans ?_)
    rw [hc', ← comp_whiskerRight_assoc, hι']
    rfl
  · refine SSet.yonedaEquiv.symm.injective (fibreSections.hom_ext ?_)
    refine (congrArg fibreSections.family (SSet.yonedaEquiv_symm_comp v' _).symm).trans
      (hb.trans ?_)
    refine Eq.trans ?_ (congrArg fibreSections.family (SSet.yonedaEquiv_symm_comp d _))
    refine Eq.trans ?_ (family_underlyingPullback _ _).symm
    exact congrArg (fun x => m ▷ Δ[0] ≫ fibreSections.family x)
      ((SSet.yonedaEquiv_symm_comp _ _).trans
        (congrArg SSet.yonedaEquiv.symm (underObjects.base_ofEdge e)))
  · have hedge : ∀ {C D : SSet.{u + 1}} {x₀ x₁ : C _⦋0⦌} (ε : Edge x₀ x₁) (G : C ⟶ D)
        {y₀ y₁ : D _⦋0⦌} (h₀ : G.app _ x₀ = y₀) (h₁ : G.app _ x₁ = y₁),
        SSet.yonedaEquiv.symm ((ε.map G).ofEq h₀ h₁).edge = SSet.yonedaEquiv.symm ε.edge ≫ G :=
      fun ε G _ _ _ _ => (SSet.yonedaEquiv_symm_comp ε.edge G).symm
    rw [hedge e (underlyingPullback μ) rfl he]
    refine (family_underlyingPullback μ _).trans ?_
    refine Eq.trans ?_ (congrArg (ι ▷ _ ≫ ·) (fibreSections.family_comp _ _).symm)
    have hfam : fibreSections.family (underObjects.homotopy (G := underlyingPullback p) (c := c)
        (SSet.yonedaEquiv.symm (underObjects.ofEdge e))) =
        (dgPoints X : SSet.{u + 1}) ◁ snd Δ[0] Δ[1] ≫
          fibreSections.family (SSet.yonedaEquiv.symm e.edge) :=
      (congrArg fibreSections.family ((congrArg underObjects.homotopy
        (SSet.yonedaEquiv_symm_zero _)).trans
          (underObjects.homotopy_const_ofEdge e Δ[0]))).trans (fibreSections.family_comp _ _)
    refine Eq.trans ?_ (congrArg (fun x => ι ▷ _ ≫ (Limits.pullback h₀ m ◁
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫ x)
        (hh.trans (congrArg (pullback.fst h₀ m ▷ _ ≫ ·) hfam))).symm
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, hι',
      ← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd, MonoidalCategory.whiskerLeft_id]
    exact congrArg (dgPointsMap μ ▷ _ ≫ ·) (Category.id_comp _).symm

end LanglandsSpectral

end
