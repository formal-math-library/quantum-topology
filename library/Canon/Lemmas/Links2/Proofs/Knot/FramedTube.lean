import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.SatelliteFramedTube

/-!
# Tubes along the field of a framed link

A framed link of `ℝ³` has a thin tubular neighbourhood whose discs have the vector of the field as
first direction.  Seen in the 3-sphere it preserves orientation, and the framing of a component is
its framing number.

## Main result

* `Published2.Links.FramedTube.exists_tube_along`
-/

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Real Knot

namespace Published2.Links.FramedTube

variable {n : ℕ}

/-- The cross product of a nonzero vector with a vector that is no multiple of it is nonzero. -/
theorem inner_cross_self_pos {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hy : ∀ c : ℝ, y ≠ c • x) : 0 < ⟪cross x y, cross x y⟫_ℝ := by
  have h1 : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.2 hx
  have h2 : 0 < ⟪y - (⟪x, y⟫_ℝ / ⟪x, x⟫_ℝ) • x, y - (⟪x, y⟫_ℝ / ⟪x, x⟫_ℝ) • x⟫_ℝ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hy _))
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm x y] at h2
  rw [inner_cross_cross]
  have h3 := mul_pos h1 h2
  field_simp at h3
  nlinarith

/-- A linear map of `ℝ × ℂ` to space is invertible when it takes the three basis vectors to a
vector `x`, a vector `y` that is no multiple of `x`, and their cross product. -/
private theorem exists_equiv_of_cross {A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hy : ∀ c : ℝ, y ≠ c • x)
    (hA : ∀ (a : ℝ) (w : ℂ), A (a, w) = a • x + w.re • y + w.im • cross x y) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = A := by
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    rw [← Prod.mk.eta (p := p), hA] at hp
    have him : p.2.im = 0 := by
      have h := congrArg (fun z => ⟪cross x y, z⟫_ℝ) hp
      simp only [inner_add_right, inner_smul_right, inner_cross_left, inner_cross_right,
        inner_zero_right, mul_zero, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_right (inner_cross_self_pos hx hy).ne'
    rw [him, zero_smul, add_zero] at hp
    have hre : p.2.re = 0 := by
      by_contra h
      refine hy (-(p.2.re⁻¹ * p.1)) ?_
      rw [neg_smul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ h]
      exact eq_neg_of_add_eq_zero_right hp
    rw [hre, zero_smul, add_zero] at hp
    exact Prod.ext ((smul_eq_zero.1 hp).resolve_right hx) (Complex.ext hre him)
  refine ⟨(LinearMap.linearEquivOfInjective (A : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
    ?_).toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩
  simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- **Tubes along a field.**  A framed link of `ℝ³` has tubes of every small radius whose discs have
the vector `v` of the field as first direction and the cross product of the velocity with `v` as
second one.  Seen in the 3-sphere they preserve orientation, and the framing of a component is its
framing number. -/
theorem exists_tube_along (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℝ) (T : Tube K.toLink), 0 < R ∧ R ≤ δ ∧
      (∀ i t w, T i (t, w) = K.toLink i t +
        (OpenPartialHomeomorph.univBall (0 : ℂ) R w).re • K.framing i t +
        (OpenPartialHomeomorph.univBall (0 : ℂ) R w).im •
          cross (deriv (K.toLink i) t) (K.framing i t)) ∧
      T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, T.toSphere.HasFraming i (K.toPeriodOneFramed.framingNumber i) := by
  obtain ⟨ε₀, hε₀, hlk⟩ := K.exists_forall_linkingIntegral_pushoff_eq_framingNumber
  have hγ : ∀ i, ContDiff ℝ ∞ (K.toLink i) := K.toLink.contDiff
  have hd : ∀ i, ContDiff ℝ ∞ (deriv (K.toLink i)) := fun i => (contDiff_infty_iff_deriv.1 (hγ i)).2
  have hu := K.contDiff_framing
  let v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
    cross (deriv (K.toLink i) t) (K.framing i t)
  have hv : ∀ i, ContDiff ℝ ∞ (v i) := fun i => contDiff_cross (hd i) (hu i)
  let Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    K.toLink i p.1 + p.2.re • K.framing i p.1 + p.2.im • v i p.1
  have hΦ : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i => (((hγ i).comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul ((hu i).comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul ((hv i).comp contDiff_fst))
  have hper : ∀ i t z, Φ i (t + 2 * π, z) = Φ i (t, z) := fun i t z => by
    show K.toLink i (t + 2 * π) + z.re • K.framing i (t + 2 * π) +
      z.im • cross (deriv (K.toLink i) (t + 2 * π)) (K.framing i (t + 2 * π)) = _
    rw [K.toLink.periodic i t, K.periodic_framing i t, Diagram.periodic_deriv_link K.toLink i t]
  have hcore : ∀ i t, Φ i (t, 0) = K.toLink i t := fun i t => by simp [Φ]
  have hD : ∀ i (t a : ℝ) (w : ℂ), fderiv ℝ (Φ i) (t, 0) (a, w) =
      a • deriv (K.toLink i) t + w.re • K.framing i t + w.im • v i t := by
    intro i t a w
    have hf : HasFDerivAt (Prod.fst : ℝ × ℂ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) :=
      hasFDerivAt_fst
    have h1 := ((hγ i).differentiable (by simp) t).hasDerivAt.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf
    have h2 := (Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
      (((hu i).differentiable (by simp) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf)
    have h3 := (Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
      (((hv i).differentiable (by simp) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf)
    rw [show fderiv ℝ (Φ i) (t, 0) = _ from ((h1.add h2).add h3).fderiv]
    simp
  obtain ⟨R, hR, hRδ, T, hT⟩ := Tube.exists_eq_comp_univBall K.toLink Φ hΦ hper hcore
    (fun i t => exists_equiv_of_cross (K.toLink.deriv_ne_zero i t) (K.not_tangent i t) (hD i t))
    (lt_min hδ hε₀)
  have ho : T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => by
    refine (T.componentTube i).preservesOrientation_toSphere_iff.2 ?_ 0
    have hin : HasFDerivAt (fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((R • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (0, 0) :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_univBall_zero hR).comp (0, 0) hasFDerivAt_snd)
    have hout : HasFDerivAt (Φ i) (fderiv ℝ (Φ i) (0, 0))
        ((0 : ℝ), OpenPartialHomeomorph.univBall (0 : ℂ) R (0 : ℂ)) := by
      rw [OpenPartialHomeomorph.univBall_apply_zero]
      exact (((hΦ i).differentiable (by simp)) _).hasFDerivAt
    have hT' : (T.componentTube i) 0 =
        fun q : ℝ × ℂ => Φ i (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2) := funext (hT i)
    have hTd : ∀ (a : ℝ) (w : ℂ), fderiv ℝ ((T.componentTube i) 0) (0, 0) (a, w) =
        a • deriv (K.toLink i) 0 + (R * w.re) • K.framing i 0 + (R * w.im) • v i 0 := fun a w => by
      have h := (HasFDerivAt.comp (g := Φ i)
        (f := fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2)) (0, 0)
        hout hin).fderiv
      rw [hT', show fderiv ℝ (fun q : ℝ × ℂ => Φ i (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R
        q.2)) (0, 0) = _ from h]
      simp [hD, mul_smul]
    rw [hTd, hTd, hTd]
    have h := mul_pos (mul_pos hR hR)
      (inner_cross_self_pos (K.toLink.deriv_ne_zero i 0) (K.not_tangent i 0))
    rw [inner_eq_three] at h
    simp only [v, cross, GaussLinking.det3, coords3_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
    linarith
  refine ⟨R, T, hR, hRδ.trans (min_le_left _ _), fun i t w => hT i (t, w), ho, fun i => ?_⟩
  refine (T.toSphere.abelianization_eq_meridian_zpow_iff_of_frameDet_pos i
    ((Tube.preservesOrientation_sphere_iff T.toSphere).1 ho i (0, 0)) (T.toSphere.parallelLoop i)
    (T.toSphere.meridianLoop i) (fun _ => rfl) (fun _ => rfl) _).2 ?_
  have hr : OpenPartialHomeomorph.univBall (0 : ℂ) R 1 = ((R * (√2)⁻¹ : ℝ) : ℂ) := by
    rw [Kirby.univBall_zero_apply hR]
    norm_num
  have e0 : T.corePair i 0 = K.toFun i := funext fun t => Tube.corePair_zero T i t
  have e1 : T.corePair i 1 = K.pushoff i (R * (√2)⁻¹) := funext fun t => by
    rw [Tube.corePair_one]
    show T i (t, 1) = _
    rw [hT]
    simp only [Φ, hr, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rfl
  rw [show T.toSphere.corePair i = (T.corePair i).toSphere from Link.ext fun j t => rfl,
    Link.sphereLinkingNumber_toSphere, Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
    e0, e1, (hlk _ (by positivity) (((mul_le_iff_le_one_right hR).2 (inv_le_one_of_one_le₀
      (one_le_sqrt.2 (by norm_num)))).trans (hRδ.trans (min_le_right _ _))) i).1,
    mul_div_cancel_left₀ _ (by positivity : (4 * π : ℝ) ≠ 0), round_intCast]

end Published2.Links.FramedTube
