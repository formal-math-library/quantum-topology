/-
The figure-eight knot is invertible, on the boundary torus of its exterior.
-/
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.OrientedSurgery

/-!
# The inversions of the figure-eight knot

The half-turns `(x, y, z) ↦ (x, -y, -z)` and `(x, y, z) ↦ (-x, y, -z)` of space carry the
figure-eight curve to itself, the parameter `t` going to `-t` and to `π - t`.  By the uniqueness of
oriented tubes with one framing some homeomorphisms of the 3-sphere then map every such tube of the
knot to itself by `(t, w) ↦ (c - t, conj w)` with `c = 0` and with `c = π`.  So the exterior of the
knot has self-homeomorphisms which invert both coordinates of its boundary torus, after a half
shift along the longitude if wanted.

## Main results

* `Knot.exists_homeomorph_figureEight_tube_rev`
-/

open scoped Manifold ContDiff RealInnerProductSpace Real
open Metric Module

noncomputable section

namespace Knot

/-- The change of sign of two coordinates of `ℝ⁴` is a linear isometry of positive determinant. -/
theorem exists_isometry_halfTurn (i j : Fin 4) :
    ∃ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ v k, A v k = (if k = j then -1 else 1) * ((if k = i then -1 else 1) * v k)) ∧
      0 < LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  let r : Fin 4 → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := fun i =>
    (Submodule.span ℝ {(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.reflection
  have hr : ∀ i v k, r i v k = (if k = i then -1 else 1) * v k := fun i v k => by
    rw [show r i v = _ from Submodule.reflection_orthogonal_apply _ v,
      Submodule.reflection_singleton_apply]
    by_cases h : k = i <;> simp [h, PiLp.inner_apply]; ring
  refine ⟨(r i).trans (r j), fun v k => ?_, ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, hr, hr]
  · have key : ∀ i, LinearMap.det ((r i).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 := fun i => by
      have hne : (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
      have h1 := (Submodule.span ℝ
        {(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.det_reflection
      rwa [Submodule.orthogonal_orthogonal, finrank_span_singleton hne, pow_one] at h1
    rw [LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.coe_trans, LinearMap.det_comp, key,
      key]
    norm_num

/-- The two half-turns act on the figure-eight curve by `t ↦ -t` and `t ↦ π - t`. -/
theorem exists_isometry_figureEightCurve {c : ℝ} (hc : c = 0 ∨ c = π) :
    ∃ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ t, A (stereoInv (figureEightCurve (c - t)) : EuclideanSpace ℝ (Fin 4)) =
        stereoInv (figureEightCurve t)) ∧
      0 < LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  rcases hc with rfl | rfl
  · obtain ⟨A, hA, hdet⟩ := exists_isometry_halfTurn 1 2
    refine ⟨A, fun t => ?_, hdet⟩
    have h : figureEightCurve (0 - t) =
        !₂[figureEightCurve t 0, -figureEightCurve t 1, -figureEightCurve t 2] := by
      ext k
      fin_cases k <;> simp [figureEightCurve]
    ext k
    rw [hA, stereoInv_apply, stereoInv_apply, h]
    fin_cases k <;> simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neg_div]
  · obtain ⟨A, hA, hdet⟩ := exists_isometry_halfTurn 0 2
    refine ⟨A, fun t => ?_, hdet⟩
    have h : figureEightCurve (π - t) =
        !₂[-figureEightCurve t 0, figureEightCurve t 1, -figureEightCurve t 2] := by
      have h2 : Real.cos (2 * (π - t)) = Real.cos (2 * t) := by
        rw [mul_sub, Real.cos_two_pi_sub]
      have h3 : Real.cos (3 * (π - t)) = -Real.cos (3 * t) := by
        rw [show 3 * (π - t) = π - 3 * t + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi_sub]
      have h3' : Real.sin (3 * (π - t)) = Real.sin (3 * t) := by
        rw [show 3 * (π - t) = π - 3 * t + 2 * π by ring, Real.sin_add_two_pi, Real.sin_pi_sub]
      have h4 : Real.sin (4 * (π - t)) = -Real.sin (4 * t) := by
        rw [show 4 * (π - t) = -(4 * t) + 2 * π + 2 * π by ring, Real.sin_add_two_pi,
          Real.sin_add_two_pi, Real.sin_neg]
      ext k
      fin_cases k <;> simp [figureEightCurve, h2, h3, h3', h4]
    ext k
    rw [hA, stereoInv_apply, stereoInv_apply, h]
    fin_cases k <;> simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neg_div]

/-- **The figure-eight knot is invertible.**  For every orientation preserving tube of
the figure-eight knot and `c = 0` or `c = π` some homeomorphism of the 3-sphere carries the point
`(t, w)` of the solid torus to the point `(c - t, conj w)`. -/
theorem exists_homeomorph_figureEight_tube_rev (T : Tube figureEight.toSphere)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {c : ℝ}
    (hc : c = 0 ∨ c = π) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → g (T 0 (t, w)) = T 0 (c - t, (starRingEnd ℂ) w) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨A, hA, hdet⟩ := exists_isometry_figureEightCurve hc
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨Manifold.sphereEquiv A, (Manifold.contMDiff_sphereEquiv (n := 3) A).of_le le_top,
      (Manifold.contMDiff_sphereEquiv (n := 3) A.symm).of_le le_top⟩
  have hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ :=
    (Manifold.preserves_sphereEquiv_iff 3 A).2 hdet
  let Q : ℝ × ℂ → ℝ × ℂ := fun p => Tube.halfTurn p + (c, 0)
  have hQ : ∀ p : ℝ × ℂ, Q p = (c - p.1, (starRingEnd ℂ) p.2) := fun p =>
    Prod.ext (show -p.1 + c = c - p.1 by ring) (add_zero _)
  have hQd : ∀ p, HasFDerivAt Q (Tube.halfTurn : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) p := fun p =>
    Tube.halfTurn.hasFDerivAt.add_const _
  have hQs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ Q := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Tube.halfTurn.contDiff.add contDiff_const).contMDiff
  have hQm : ∀ p, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Q p) := fun p => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv, (hQd p).fderiv]
    exact Tube.halfTurn.injective
  have hper : ∀ i t w, T i (c - (t + 2 * π), w) = T i (c - t, w) := fun i t w => by
    rw [← T.periodic i (c - (t + 2 * π)) w]
    congr 2
    ring
  let K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    figureEight.toSphere.reverse.reparam (fun _ t => t + -c)
      (fun _ => contDiff_id.add contDiff_const)
      (fun _ t => by simp)
      (fun _ t => by ring)
  have hK' : ∀ i t, K' i t = figureEight.toSphere i (c - t) := fun i t => by
    show figureEight.toSphere i (-(t + -c)) = _
    rw [neg_add, neg_neg, neg_add_eq_sub]
  let S : Tube K' :=
    { toFun := fun i p => T i (Q p)
      contMDiff' := fun i => (T.contMDiff i).comp hQs
      periodic' := fun i t w => by simp only [hQ, hper]
      mfderiv_injective' := fun i p => by
        show Function.Injective (mfderiv _ _ (T i ∘ Q) p)
        rw [mfderiv_comp p (((T.contMDiff i) _).mdifferentiableAt (by simp))
          ((hQs p).mdifferentiableAt (by simp))]
        exact (T.mfderiv_injective i _).comp (hQm p)
      injective' := fun i j s t w w' h => by
        simp only [hQ] at h
        obtain ⟨hij, hw, k, hk⟩ := T.injective h
        exact ⟨hij, (starRingEnd ℂ).injective hw, -k, by push_cast; linarith⟩
      core' := fun i t => by simp only [hQ, map_zero, T.core, hK'] }
  have hS : S.PreservesOrientation (Manifold.sphereOrientation 3) := fun i x => by
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel
          𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) Q x := by
      refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
      rw [(hQd x).fderiv, show (Tube.halfTurn : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) =
        Manifold3.angleChange (-1) 0 0 (-1) from ContinuousLinearMap.ext fun p =>
          (Manifold3.angleChange_neg_one_neg_one p).symm]
      show 0 < LinearMap.det (Manifold3.angleChange (-1) 0 0 (-1) : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
      rw [Manifold3.det_angleChange]
      norm_num
    exact Manifold.Orientation.PreservesAt.comp (f := Q) (g := T i) (hT i (Q x)) h1
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) (hQd x).differentiableAt.mdifferentiableAt
  have hK : ∀ i t, figureEight.toSphere i t = (K'.mapDiffeo Φ) i t := fun i t => by
    rw [Link.mapDiffeo_apply, hK']
    exact Subtype.ext (hA t).symm
  let B : Tube figureEight.toSphere := (S.mapDiffeo Φ).copy _ hK
  have hB : B.PreservesOrientation (Manifold.sphereOrientation 3) := fun i x =>
    (hS.mapDiffeo hΦ) i x
  have hlink : (S.corePair 0).sphereLinkingNumber 0 1 =
      (T.corePair 0).sphereLinkingNumber 0 1 := by
    have h1 : (T.corePair 0).reverse.IsotopicB (S.corePair 0) :=
      Link.isotopic_shift (fun _ => -c) fun j t => by
        fin_cases j <;>
          simp [Tube.corePair, S, hQ, Link.reverse, Link.reorient, Link.flip, add_comm,
            sub_eq_neg_add]
    rw [← h1.sphereLinkingNumber_eq 0 1, Link.sphereLinkingNumber_reverse]
  obtain ⟨Ξ, -, hΞ⟩ := T.exists_diffeomorph_of_sphereLinkingNumber_eq B hT hB fun i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [← hlink, ← (S.corePair 0).sphereLinkingNumber_mapDiffeo Φ hΦ]
    rfl
  refine ⟨Ξ.toHomeomorph.trans Φ.symm.toHomeomorph, fun t w hw =>
    (congrArg Φ.symm (hΞ 0 t w hw)).trans ((Φ.symm_apply_apply _).trans ?_)⟩
  exact congrArg (T 0) (hQ (t, w))

end Knot
