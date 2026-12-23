import Canon.Lemmas.FurtherNotions.EllipticCurve.Group

/-!
# The group law of an elliptic curve over any ring

Every elliptic curve in Weierstrass form is a base change of the universal one, whose ring is
reduced and noetherian.  So it is a group scheme.

## Main results

* `FurtherNotions.WeierstrassScheme.exists_grpObj`: an elliptic curve is a group scheme with unit the
  zero section.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R]

/-- Every elliptic curve is the base change of one over a reduced noetherian ring. -/
theorem exists_baseChange_eq (W : Projective R) [W.IsElliptic] :
    ∃ (U : Type u) (_ : CommRing U) (_ : IsNoetherianRing U) (_ : _root_.IsReduced U)
      (_ : Algebra U R) (W₀ : Projective U) (_ : W₀.IsElliptic), W₀⁄R = W := by
  let P : Type u := MvPolynomial (Fin 5) (ULift.{u} ℤ)
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsDomain (ULift.{u} ℤ) := ULift.ringEquiv.isDomain
  let V : WeierstrassCurve P := ⟨.X 0, .X 1, .X 2, .X 3, .X 4⟩
  let g : P →+* R := MvPolynomial.eval₂Hom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
    ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  have hg : V.map g = W := by
    ext <;> exact MvPolynomial.eval₂_X _ _ _
  have hΔ : IsUnit (g V.Δ) := by
    rw [← WeierstrassCurve.map_Δ, hg]
    exact W.isUnit_Δ
  let U := Localization.Away V.Δ
  let := (IsLocalization.Away.lift V.Δ hΔ : U →+* R).toAlgebra
  refine ⟨U, inferInstance, IsLocalization.isNoetherianRing (.powers V.Δ) U inferInstance,
    inferInstance, this, V.map (algebraMap P U), ⟨?_⟩, ?_⟩
  · rw [WeierstrassCurve.map_Δ]
    exact IsLocalization.Away.algebraMap_isUnit _
  · refine (WeierstrassCurve.map_map _ _ _).trans ?_
    rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift_comp, hg]

theorem zeroSection_baseChangeMap (W : Projective R) (A : Type u) [CommRing A] [Algebra R A] :
    (zeroSection (W⁄A)).left ≫ baseChangeMap W A =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ (zeroSection W).left := by
  have h := (hasCoord_zeroSection W).map (Algebra.ofId R A)
  rw [WeierstrassCurve.Projective.comp_fin3, map_zero, map_one] at h
  exact (hasCoord_zeroSection (W⁄A)).baseChange.unique h

/-- An elliptic curve in Weierstrass form is a group scheme with unit the zero section. -/
theorem exists_grpObj (W : Projective R) [W.IsElliptic] :
    ∃ g : GrpObj (curve W), g.one = zeroSection W := by
  obtain ⟨U, _, _, _, _, W₀, _, rfl⟩ := exists_baseChange_eq W
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap U R)))
  let := grpObj W₀
  let e : F.obj (curve W₀) ≅ curve (W₀⁄R) :=
    Over.isoMk ((IsPullback.of_hasPullback _ _).isoIsPullback _ _ (isPullback_baseChangeMap W₀ R))
      (IsPullback.isoIsPullback_hom_snd ..)
  have he : e.hom.left ≫ baseChangeMap W₀ R = pullback.fst _ _ :=
    IsPullback.isoIsPullback_hom_fst ..
  let : GrpObj (F.obj (curve W₀)) := F.grpObjObj
  refine ⟨GrpObj.ofIso e, ?_⟩
  ext1
  refine (isPullback_baseChangeMap W₀ R).hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
  rw [zeroSection_baseChangeMap]
  change (((Functor.LaxMonoidal.ε F).left ≫ (F.map (zeroSection W₀)).left) ≫ e.hom.left) ≫ _ = _
  rw [Category.assoc, he, Over.ε_pullback_left, Category.assoc, IsIso.inv_comp_eq]
  exact (pullback.lift_fst _ _ _).trans ((congrArg (· ≫ (zeroSection W₀).left)
    ((Category.comp_id _).symm.trans pullback.condition)).trans (Category.assoc _ _ _))

end FurtherNotions.WeierstrassScheme
