/-
A chart of four-space at a point of the cone over a knot, adapted to a tube of the knot.
-/
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationModel
import Canon.Lemmas.GordonLitherland.Branched.LinkingCochain
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Knot.PositiveTube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Bordism.Lagrangian

/-!
# The cup product at a point of the cone over a knot

A tube `τ` of a knot of positive frame gives the point `ρ σ(τ(t, w))` of `ℝ⁴` the complex number
`ρ e^{it}`, which extends to a continuous function `F` of `ℝ⁴`.  The coordinates `w` and `(ρ, t)`
form a positive chart at `p₀ = r σ(τ(0, 0))`.  Hence, for the linking cochain `e` and the pull-back
`v` along `F` of the winding cochain around `r`, the product `δe ∪ δv` is `1` on a chain which
represents the orientation at `p₀`.

## Main results

* `Knot.GordonLitherland.exists_coneAngleMap`: the function `F`.
* `Knot.GordonLitherland.linearCombination_cup_coneAngleMap_eq_one`: the value of the product.
-/

open CategoryTheory Simplicial Opposite SingularSimplex AlgebraicTopology Set Module Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Knot.GordonLitherland

variable {K : Link (𝓡 3) E3 1}

/-- A tube gives its points, on the cone from `0`, the radius times the unit complex number of
the circle coordinate; this function extends to `ℝ⁴`. -/
theorem exists_coneAngleMap (T : Tube K) :
    ∃ F : C(EuclideanSpace ℝ (Fin 4), ℂ), ∀ ρ t : ℝ, ∀ w : ℂ, 0 ≤ ρ → ‖w‖ ≤ 1 →
      F (ρ • (stereoInv (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4))) =
        ρ * Complex.exp (t * Complex.I) := by
  have he : Topology.IsClosedEmbedding fun x : Metric.closedBall (0 : ℂ) 1 × Circle =>
      (stereoInv (T.solidTorusMap 0 x) : EuclideanSpace ℝ (Fin 4)) :=
    ((continuous_subtype_val.comp continuous_stereoInv).comp
      (T.continuous_solidTorusMap 0)).isClosedEmbedding
      (Subtype.val_injective.comp (stereoInv_injective.comp (T.injective_solidTorusMap 0)))
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension he
    (⟨fun x => (x.2 : ℂ), by fun_prop⟩ : C(Metric.closedBall (0 : ℂ) 1 × Circle, ℂ))
  have hd : ∀ y, (max 1 ‖G y‖) ≠ 0 := fun y => (lt_max_of_lt_left one_pos).ne'
  let G₁ : EuclideanSpace ℝ (Fin 4) → ℂ := fun y => (max 1 ‖G y‖)⁻¹ • G y
  have hG₁ : Continuous G₁ :=
    ((continuous_const.max G.continuous.norm).inv₀ hd).smul G.continuous
  have hb : ∀ y, ‖G₁ y‖ ≤ 1 := fun y => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one),
      inv_mul_le_one₀ (lt_max_of_lt_left one_pos)]
    exact le_max_right _ _
  refine ⟨⟨fun y => ‖y‖ • G₁ (‖y‖⁻¹ • y), ?_⟩, fun ρ t w hρ hw => ?_⟩
  · refine continuous_iff_continuousAt.2 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp only [ContinuousAt, norm_zero, zero_smul]
      refine squeeze_zero_norm (a := fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖) (fun y => ?_)
        (by simpa using (continuous_norm (E := EuclideanSpace ℝ (Fin 4))).tendsto 0)
      rw [norm_smul, norm_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
    · exact continuous_norm.continuousAt.smul (hG₁.continuousAt.comp
        ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hy)).smul continuousAt_id))
  · have hn : ‖ρ • (stereoInv (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4))‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρ, norm_eq_of_mem_sphere, mul_one]
    change ‖_‖ • G₁ _ = _
    rw [hn]
    rcases hρ.eq_or_lt with rfl | hρ'
    · simp
    have h := DFunLike.congr_fun hG ((⟨w, mem_closedBall_zero_iff.2 hw⟩, Circle.exp t) :
      Metric.closedBall (0 : ℂ) 1 × Circle)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, T.solidTorusMap_exp,
      Circle.coe_exp] at h
    rw [inv_smul_smul₀ hρ'.ne']
    simp only [G₁, h, Complex.norm_exp_ofReal_mul_I, max_self, inv_one,
      Complex.real_smul, Complex.ofReal_one, one_mul]

/-- The clamp of a real number to the unit interval. -/
def unitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The clamp is continuous. -/
theorem continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The clamp takes values in the unit interval. -/
theorem unitClamp_mem (x : ℝ) : unitClamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- An inner value of the clamp is taken only at itself. -/
theorem unitClamp_eq_iff {x a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : unitClamp x = a ↔ x = a := by
  constructor
  · intro h
    unfold unitClamp at h
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left ((min_le_right 1 x).trans hx)] at h
      exact absurd h ha.1.ne
    · rcases le_total x 1 with hx' | hx'
      · rwa [min_eq_right hx', max_eq_right hx] at h
      · rw [min_eq_left hx', max_eq_right zero_le_one] at h
        exact absurd h.symm ha.2.ne
  · rintro rfl
    rw [unitClamp, min_eq_right ha.2.le, max_eq_right ha.1.le]

/-- The second coordinates of the chart: the number `ρ e^{it}` with `ρ = r (3/5 + x)` and
`t = r (y - 1/5)` at the point `x + iy`, clamped to the unit square. -/
def angleChart (r : ℝ) : C(ℂ, ℂ) where
  toFun v := (r * (3 / 5 + unitClamp v.re) : ℝ) *
    Complex.exp ((r * (unitClamp v.im - 1 / 5) : ℝ) * Complex.I)
  continuous_toFun := by
    have := continuous_unitClamp
    fun_prop

/-- Only the middle of the square goes to `r`. -/
theorem angleChart_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {v : ℂ} (h : angleChart r v = r) :
    v = ⟨2 / 5, 1 / 5⟩ := by
  obtain ⟨hx0, hx1⟩ := unitClamp_mem v.re
  obtain ⟨hy0, hy1⟩ := unitClamp_mem v.im
  change ((r * (3 / 5 + unitClamp v.re) : ℝ) : ℂ) *
    Complex.exp ((r * (unitClamp v.im - 1 / 5) : ℝ) * Complex.I) = r at h
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hr.le] at hn
  have hx : unitClamp v.re = 2 / 5 := by nlinarith
  have him := congrArg Complex.im h
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, mul_eq_zero,
    or_iff_right (by positivity),
    Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_gt_three])
      (by nlinarith [Real.pi_gt_three]), mul_eq_zero, or_iff_right hr.ne', sub_eq_zero] at him
  exact Complex.ext ((unitClamp_eq_iff (by norm_num)).1 hx)
    ((unitClamp_eq_iff (by norm_num)).1 him)

/-- The winding cochain around `r`, read in the second coordinates of the chart, takes the value
`1` on the triangle `0, 1, 1 + i`. -/
theorem coboundary_angleChart_triangle {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsVanishingOn (singularCoboundary ℤ ℂ ℤ 1
        (singularCochainMap ℤ ℤ 1 (angleChart r) (argCochain r))) {⟨2 / 5, 1 / 5⟩}ᶜ ∧
      singularCoboundary ℤ ℂ ℤ 1 (singularCochainMap ℤ ℤ 1 (angleChart r) (argCochain r))
        (SingularSimplex.tri (ContinuousMap.id ℂ) 0 1 (1 + Complex.I)) = 1 := by
  have hψ : IsVanishingOn (singularCoboundary ℤ ℂ ℤ 1
      (singularCochainMap ℤ ℤ 1 (angleChart r) (argCochain r))) {⟨2 / 5, 1 / 5⟩}ᶜ := by
    rw [← singularCochainMap_singularCoboundary]
    exact ((isVanishingOn_coboundary_argCochain (r : ℂ)).singularCochainMap ℤ (angleChart r)).mono
      fun v hv h => hv (angleChart_eq hr hr1 h)
  refine ⟨hψ, coboundary_triangle_eq_of_circle (by norm_num) (by norm_num) (by norm_num) hψ
    (δ := 1 / 10) (by norm_num) ?_⟩
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  set c₂ : ℂ := ⟨2 / 5, 1 / 5⟩ with hc₂
  have hδ : (0 : ℝ) < r * (1 / 10) := by positivity
  let θ : unitInterval → ℝ := fun t => 2 * Real.pi * t
  -- the value of the chart on the small circle
  have hE : ∀ t, angleChart r (circlePath c₂ (1 / 10) t) =
      (r * (1 + Real.cos (θ t) / 10) : ℝ) *
        Complex.exp ((r * (Real.sin (θ t) / 10) : ℝ) * Complex.I) := fun t => by
    have hre : (circlePath c₂ (1 / 10) t).re = 2 / 5 + Real.cos (θ t) / 10 := by
      rw [circlePath_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      simp only [hc₂, θ]
      ring
    have him : (circlePath c₂ (1 / 10) t).im = 1 / 5 + Real.sin (θ t) / 10 := by
      rw [circlePath_apply, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      simp only [hc₂, θ]
      ring
    change ((r * (3 / 5 + unitClamp (circlePath c₂ (1 / 10) t).re) : ℝ) : ℂ) *
      Complex.exp ((r * (unitClamp (circlePath c₂ (1 / 10) t).im - 1 / 5) : ℝ) * Complex.I) = _
    have := Real.neg_one_le_cos (θ t)
    have := Real.cos_le_one (θ t)
    have := Real.neg_one_le_sin (θ t)
    have := Real.sin_le_one (θ t)
    rw [(unitClamp_eq_iff ⟨by linarith, by linarith⟩).2 hre,
      (unitClamp_eq_iff ⟨by linarith, by linarith⟩).2 him,
      show 3 / 5 + (2 / 5 + Real.cos (θ t) / 10) = 1 + Real.cos (θ t) / 10 by ring,
      add_sub_cancel_left]
  let γ₁ : Path ((r : ℂ) + (r * (1 / 10) : ℝ)) ((r : ℂ) + (r * (1 / 10) : ℝ)) :=
    { toFun := fun t => (r : ℂ) + (r * (1 / 10) : ℝ) *
        Complex.exp ((θ t : ℝ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp [θ]
      target' := by simp [θ, Complex.exp_two_pi_mul_I] }
  let H : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun q => (1 - (q.1 : ℝ)) • angleChart r (circlePath c₂ (1 / 10) q.2) + (q.1 : ℝ) • γ₁ q.2,
      by fun_prop⟩
  rw [apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn
    (isVanishingOn_coboundary_argCochain (r : ℂ)) H (fun q h => ?_)
    (fun s => by simp [H, γ₁.source, γ₁.target, (circlePath c₂ (1 / 10)).source,
      (circlePath c₂ (1 / 10)).target]) _ γ₁ (fun s => by simp [H]) (fun s => by simp [H])]
  · exact argCochain_ofPath_circle (r : ℂ) hδ γ₁ fun _ => rfl
  · change (1 - (q.1 : ℝ)) • angleChart r (circlePath c₂ (1 / 10) q.2) +
      (q.1 : ℝ) • γ₁ q.2 = r at h
    rw [hE] at h
    change (1 - (q.1 : ℝ)) • (_ : ℂ) +
      (q.1 : ℝ) • ((r : ℂ) + (r * (1 / 10) : ℝ) * Complex.exp ((θ q.2 : ℝ) * Complex.I)) = r at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, zero_add] at hre him
    set a := Real.cos (θ q.2)
    set b := Real.sin (θ q.2)
    have ha := Real.neg_one_le_cos (θ q.2)
    have hb1 := Real.sin_le_one (θ q.2)
    have hb0 := Real.neg_one_le_sin (θ q.2)
    have hρ : 0 < r * (1 + a / 10) := mul_pos hr (by linarith)
    have hs0 := q.1.2.1
    have hs1 := q.1.2.2
    have hsum := Real.cos_sq_add_sin_sq (θ q.2)
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have h1 : Real.sin (r * (b / 10)) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith [Real.pi_gt_three])
      have h2 := mul_neg_of_pos_of_neg hρ h1
      have h3 := mul_neg_of_pos_of_neg hδ hb
      rcases hs0.eq_or_lt with h4 | h4
      · rw [← h4] at him
        linarith
      · linarith [mul_neg_of_pos_of_neg h4 h3,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs1) h2.le]
    · have ha2 : a ^ 2 = 1 := by
        change a ^ 2 + b ^ 2 = 1 at hsum
        rw [hb] at hsum
        linarith
      rw [hb, zero_div, mul_zero, Real.cos_zero, mul_one] at hre
      nlinarith
    · have h1 : 0 < Real.sin (r * (b / 10)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_gt_three])
      have h2 := mul_pos hρ h1
      have h3 := mul_pos hδ hb
      rcases hs0.eq_or_lt with h4 | h4
      · rw [← h4] at him
        linarith
      · linarith [mul_pos h4 h3, mul_nonneg (sub_nonneg.2 hs1) h2.le]

/-- The point `ρ σ(τ(t, w))` for `ρ = r (3/5 + q₂)`, `t = r (q₃ - 1/5)` and
`w = r (q₀ - 4/5) + r (q₁ - 3/5) i`. -/
def coneChart (T : Tube K) (r : ℝ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (r * (3 / 5 + q 2)) • (stereoInv (T 0 (r * (q 3 - 1 / 5),
    ((r * (q 0 - 4 / 5) : ℝ) : ℂ) + (r * (q 1 - 3 / 5) : ℝ) * Complex.I)) :
      EuclideanSpace ℝ (Fin 4))

/-- **The chart is positive.**  At the barycentre its derivative has positive determinant. -/
theorem exists_hasFDerivAt_coneChart (T : Tube K) (hT : 0 < T.coreFrameDet 0) {r : ℝ}
    (hr : 0 < r) :
    ∃ L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      0 < LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) ∧
      HasFDerivAt (coneChart T r) (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] _)
        (Manifold.FlatTorus.cubeCentre 4) := by
  set p : E3 := T 0 (0, 0)
  set Dσ := fderiv ℝ (fun y : E3 => (stereoInv y : EuclideanSpace ℝ (Fin 4))) p with hDσ
  set DT := fderiv ℝ (T 0) ((0 : ℝ), (0 : ℂ)) with hDT
  set σp : EuclideanSpace ℝ (Fin 4) := (stereoInv p : EuclideanSpace ℝ (Fin 4))
  set c := Manifold.FlatTorus.cubeCentre 4
  let pr := fun i : Fin 4 => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℂ :=
    r • (pr 3).prod (Complex.ofRealCLM.comp (pr 0) + (pr 1).smulRight Complex.I)
  let L₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    r • (Dσ.comp (DT.comp B)) + (r • pr 2).smulRight σp
  have hcc : c 0 = 4 / 5 ∧ c 1 = 3 / 5 ∧ c 2 = 2 / 5 ∧ c 3 = 1 / 5 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [Manifold.FlatTorus.cubeCentre_apply]
        norm_num
  have hchart : coneChart T r = fun q => (r + (r • pr 2) (q - c)) •
      (stereoInv (T 0 (B (q - c))) : EuclideanSpace ℝ (Fin 4)) := funext fun q => by
    simp only [coneChart, B, pr, smul_eq_mul, smul_apply,
      ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, PiLp.proj_apply, PiLp.sub_apply, hcc.1, hcc.2.1, hcc.2.2.1,
      hcc.2.2.2, Prod.smul_mk, Complex.real_smul]
    congr 1
    · ring
    · congr 3
      push_cast
      ring_nf
  have hL₀ : HasFDerivAt (coneChart T r) L₀ c := by
    have hid : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) => q - c)
        (ContinuousLinearMap.id ℝ _) c := (hasFDerivAt_id c).sub_const c
    have hT' : HasFDerivAt (T 0) DT ((0 : ℝ), (0 : ℂ)) :=
      ((T.contDiff_apply 0).differentiable (by simp) _).hasFDerivAt
    have hσ' : HasFDerivAt (fun y : E3 => (stereoInv y : EuclideanSpace ℝ (Fin 4))) Dσ p :=
      (contDiff_coe_stereoInv.differentiable (by simp) _).hasFDerivAt
    have h1 : HasFDerivAt (fun q => B (q - c)) B c :=
      (B.hasFDerivAt.comp c hid).congr_fderiv (ContinuousLinearMap.comp_id B)
    have h2 : HasFDerivAt (fun q => r + (r • pr 2) (q - c)) (r • pr 2) c := by
      simpa using ((r • pr 2).hasFDerivAt.comp c hid).const_add r
    have h3 : HasFDerivAt (fun q => T 0 (B (q - c))) (DT.comp B) c := by
      refine HasFDerivAt.comp c ?_ h1
      rwa [sub_self, map_zero]
    have h4 : HasFDerivAt (fun q => (stereoInv (T 0 (B (q - c))) : EuclideanSpace ℝ (Fin 4)))
        (Dσ.comp (DT.comp B)) c := by
      refine HasFDerivAt.comp (g := fun y : E3 => (stereoInv y : EuclideanSpace ℝ (Fin 4))) c ?_ h3
      rwa [sub_self, map_zero]
    rw [hchart]
    have h5 := h2.smul h4
    simp only [sub_self, map_zero, add_zero] at h5
    exact h5
  set e₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis with he₄
  have hdet : 0 < LinearMap.det (L₀ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) := by
    obtain ⟨J, hJ, hframe⟩ := det_stereoInv_frame p
    have hco : ∀ j : Fin 4, L₀ (e₄ j) =
        ![(r ^ 2) • Dσ (DT (0, 1)), (r ^ 2) • Dσ (DT (0, Complex.I)), r • σp,
          (r ^ 2) • Dσ (DT (1, 0))] j := fun j => by
      have hb : ∀ (a : ℝ) (w : ℂ), Dσ (DT (r • (a, w))) = r • Dσ (DT (a, w)) := fun a w => by
        rw [map_smul, map_smul]
      fin_cases j <;>
        simp [L₀, B, pr, e₄, pow_two, smul_smul, Prod.mk_zero_zero]
    have hrows : (LinearMap.det (L₀ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _)) =
        (Matrix.of fun i => (L₀ (e₄ i)).ofLp).det := by
      rw [← mul_one (LinearMap.det _), ← e₄.det_self, ← Basis.det_comp, Basis.det_apply,
        ← Matrix.det_transpose]
      congr 1
    have hD := hframe (DT (1, 0)) (DT (0, 1)) (DT (0, Complex.I))
    rw [← hDσ] at hD
    have h3 : (Matrix.of ![(DT (1, 0)).ofLp, (DT (0, 1)).ofLp, (DT (0, Complex.I)).ofLp]).det =
        T.coreFrameDet 0 := by
      rw [Matrix.det_fin_three, Tube.coreFrameDet, ← hDT]
      simp [GaussLinking.det3, coords3]
      ring
    rw [h3] at hD
    have hfin : (Matrix.of fun i => (L₀ (e₄ i)).ofLp).det =
        r ^ 7 * (J * T.coreFrameDet 0) := by
      rw [← hD]
      simp only [hco]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [hrows, hfin]
    positivity
  refine ⟨(LinearMap.equivOfDetNeZero _ hdet.ne').toContinuousLinearEquiv, hdet, ?_⟩
  exact hL₀

/-- The chart, read at the nearest point of the unit cube. -/
def cubeChart (T : Tube K) (r : ℝ) :
    C(EuclideanSpace ℝ (Fin 4), EuclideanSpace ℝ (Fin 4)) where
  toFun q := coneChart T r (WithLp.toLp 2 fun i => unitClamp (q i))
  continuous_toFun := by
    have hs : Continuous fun y : E3 => (stereoInv y : EuclideanSpace ℝ (Fin 4)) :=
      continuous_subtype_val.comp continuous_stereoInv
    have hC : Continuous fun q : EuclideanSpace ℝ (Fin 4) =>
        WithLp.toLp 2 fun i => unitClamp (q i) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        continuous_unitClamp.comp (PiLp.continuous_apply 2 _ i))
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 4) => r * (3 / 5 + q 2) := by fun_prop
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 4) => (r * (q 3 - 1 / 5),
        ((r * (q 0 - 4 / 5) : ℝ) : ℂ) + (r * (q 1 - 3 / 5) : ℝ) * Complex.I) := by fun_prop
    exact (h1.smul (hs.comp ((T.continuous 0).comp h2))).comp hC

/-- The radius of the chart is positive and the disc coordinate lies in the unit disc. -/
theorem cubeChart_bounds {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (q : EuclideanSpace ℝ (Fin 4)) :
    0 < r * (3 / 5 + unitClamp (q 2)) ∧
      ‖((r * (unitClamp (q 0) - 4 / 5) : ℝ) : ℂ) +
        (r * (unitClamp (q 1) - 3 / 5) : ℝ) * Complex.I‖ ≤ 1 := by
  refine ⟨mul_pos hr (by linarith [(unitClamp_mem (q 2)).1]), ?_⟩
  obtain ⟨a0, a1⟩ := unitClamp_mem (q 0)
  obtain ⟨b0, b1⟩ := unitClamp_mem (q 1)
  rw [Complex.norm_add_mul_I, Real.sqrt_le_one]
  have h1 : (unitClamp (q 0) - 4 / 5) ^ 2 + (unitClamp (q 1) - 3 / 5) ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_one₀ hr1 hr.le hr1]

/-- The chart turns `F` into the second coordinates. -/
theorem comp_cubeChart (T : Tube K) {F : C(EuclideanSpace ℝ (Fin 4), ℂ)}
    (hF : ∀ ρ t : ℝ, ∀ w : ℂ, 0 ≤ ρ → ‖w‖ ≤ 1 →
      F (ρ • (stereoInv (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4))) =
        ρ * Complex.exp (t * Complex.I)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    F.comp (cubeChart T r) = (angleChart r).comp secondPair := ContinuousMap.ext fun q => by
  obtain ⟨hρ, hw⟩ := cubeChart_bounds hr hr1 q
  change F ((r * (3 / 5 + unitClamp (q 2))) • _) = _
  rw [hF _ _ _ hρ.le hw]
  simp [angleChart, secondPair]

/-- The chart meets the cone only over the middle of the first square. -/
theorem firstPair_eq_of_cubeChart_mem (T : Tube K) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {q : EuclideanSpace ℝ (Fin 4)} (h : cubeChart T r q ∈ loopCone (K 0)) :
    firstPair q = (⟨4 / 5, 3 / 5⟩ : ℂ) := by
  obtain ⟨hρ, -⟩ := cubeChart_bounds hr hr1 q
  change (r * (3 / 5 + unitClamp (q 2))) • (_ : EuclideanSpace ℝ (Fin 4)) ∈ loopCone (K 0) at h
  rw [smul_stereoInv_mem_loopCone_iff hρ] at h
  obtain ⟨s, hs⟩ := h
  rw [← T.core 0 s] at hs
  have h0 := (T.disc_eq_of_apply_eq hs).symm
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp [hr.ne', sub_eq_zero] at hre him
  apply Complex.ext
  · simpa [firstPair] using (unitClamp_eq_iff (by norm_num)).1 hre
  · simpa [firstPair] using (unitClamp_eq_iff (by norm_num)).1 him

/-- Inside the cube the clamp does nothing. -/
theorem cubeChart_eq_coneChart (T : Tube K) (r : ℝ) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) : cubeChart T r q = coneChart T r q := by
  change coneChart T r (WithLp.toLp 2 fun i => unitClamp (q i)) = coneChart T r q
  congr 1
  ext i
  exact (unitClamp_eq_iff (hq i)).2 rfl

/-- The barycentre goes to `r σ(K 0)`. -/
theorem cubeChart_cubeCentre (T : Tube K) (r : ℝ) :
    cubeChart T r (Manifold.FlatTorus.cubeCentre 4) =
      r • (stereoInv (K 0 0) : EuclideanSpace ℝ (Fin 4)) := by
  rw [cubeChart_eq_coneChart T r fun i => ⟨Manifold.FlatTorus.cubeCentre_pos i,
    Manifold.FlatTorus.cubeCentre_lt_one i⟩, coneChart]
  norm_num [Manifold.FlatTorus.cubeCentre_apply, T.core]

/-- Only the barycentre goes to `r σ(K 0)`. -/
theorem eq_cubeCentre_of_cubeChart_eq (T : Tube K) {F : C(EuclideanSpace ℝ (Fin 4), ℂ)}
    (hF : ∀ ρ t : ℝ, ∀ w : ℂ, 0 ≤ ρ → ‖w‖ ≤ 1 →
      F (ρ • (stereoInv (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4))) =
        ρ * Complex.exp (t * Complex.I)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (q : EuclideanSpace ℝ (Fin 4))
    (h : cubeChart T r q = r • (stereoInv (K 0 0) : EuclideanSpace ℝ (Fin 4))) :
    q = Manifold.FlatTorus.cubeCentre 4 := by
  have h1 := firstPair_eq_of_cubeChart_mem T hr hr1
    (q := q) (by rw [h]; exact ⟨r, 0, hr.le, rfl⟩)
  have hp : F (cubeChart T r q) = r := by
    rw [h, ← T.core 0 0, hF r 0 0 hr.le (by simp)]
    simp
  have h2 : secondPair q = (⟨2 / 5, 1 / 5⟩ : ℂ) :=
    angleChart_eq hr hr1 ((DFunLike.congr_fun (comp_cubeChart T hF hr hr1) q).symm.trans hp)
  have a := congrArg Complex.re h1
  have b := congrArg Complex.im h1
  have a' := congrArg Complex.re h2
  have b' := congrArg Complex.im h2
  simp [firstPair, secondPair] at a b a' b'
  ext i
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  all_goals norm_num [Manifold.FlatTorus.cubeCentre_apply, a, b, a', b']

/-- **The first simplex of the cube, read through the chart, represents the orientation** at
`r σ(K 0)`. -/
theorem isLocalCycleAt_affineChain_cubeChart (T : Tube K) (hT : 0 < T.coreFrameDet 0)
    {F : C(EuclideanSpace ℝ (Fin 4), ℂ)}
    (hF : ∀ ρ t : ℝ, ∀ w : ℂ, 0 ≤ ρ → ‖w‖ ≤ 1 →
      F (ρ • (stereoInv (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4))) =
        ρ * Complex.exp (t * Complex.I)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Manifold.IsLocalCycleAt (Manifold.Orientation.euclidean 4)
      (affineChain (cubeChart T r) (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))))
      (r • (stereoInv (K 0 0) : EuclideanSpace ℝ (Fin 4))) := by
  set p₀ : EuclideanSpace ℝ (Fin 4) := r • (stereoInv (K 0 0) : EuclideanSpace ℝ (Fin 4))
  obtain ⟨L, hLdet, hL⟩ := exists_hasFDerivAt_coneChart T hT hr
  have hL' : HasFDerivAt (fun q => extChartAt (𝓡 4) p₀ (cubeChart T r q))
      (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (Manifold.FlatTorus.cubeCentre 4) := by
    simp only [extChartAt_self_apply]
    refine hL.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q in 𝓝 (Manifold.FlatTorus.cubeCentre 4), ∀ i : Fin 4, q i ∈ Ioo (0 : ℝ) 1 :=
      eventually_all.2 fun i => (PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨Manifold.FlatTorus.cubeCentre_pos i,
          Manifold.FlatTorus.cubeCentre_lt_one i⟩)
    exact hev.mono fun q hq => cubeChart_eq_coneChart T r hq
  obtain ⟨B, hB, hBo⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := 4) one_pos
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡 4) p₀) :=
    B.map L.toLinearEquiv
  have hor : b.orientation = (Manifold.Orientation.euclidean 4).toFun p₀ := by
    refine (Basis.orientation_map B L.toLinearEquiv).trans ?_
    rw [hBo]
    have : FiniteDimensional ℝ (TangentSpace (𝓡 4) (0 : EuclideanSpace ℝ (Fin 4))) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
    exact (_root_.Orientation.map_eq_iff_det_pos
      ((Manifold.Orientation.euclidean 4).toFun 0) L.toLinearEquiv (Fintype.card_fin _)).2 hLdet
  have h := Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq
    (o := Manifold.Orientation.euclidean 4) finrank_euclideanSpace_fin
    (cubeChart T r).continuous.continuousOn (D := univ) univ_mem (cubeChart_cubeCentre T r)
    BoundarylessManifold.isInteriorPoint
    (fun q _ => eq_cubeCentre_of_cubeChart_eq T hF hr hr1 q) L hL'
    (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) (fun _ => mem_univ _)
    stdSimplex.barycenter (fun k => by
      change (0 : ℝ) < stdSimplex.barycenter.1 k
      simp [stdSimplex.barycenter])
    Manifold.FlatTorus.affine_cubeVertex_one_barycenter b
    (fun i k hk => by
      have h' := hB i k hk
      rw [one_smul] at h'
      exact (Basis.map_apply B L.toLinearEquiv i).trans (congrArg L h')) 1
    (Or.inl ⟨hor, rfl⟩)
  have heq : affineSimplexOn (cubeChart T r).continuous.continuousOn
      (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) (fun _ => mem_univ _) =
      SingularSimplex.affineSimplex (cubeChart T r) (Manifold.FlatTorus.cubeVertex 1) :=
    ext_toMap fun s => by
      rw [affineSimplexOn, SingularSimplex.affineSimplex, toMap_ofMap, toMap_ofMap]
      rfl
  rw [affineChain, ← heq]
  exact h

/-- The small circle of the slice goes to a loop homotopic to a meridian off the cone. -/
theorem apply_slice_circle_eq_one (T : Tube K) (hT : 0 < T.coreFrameDet 0)
    {e : singularCochain (EuclideanSpace ℝ (Fin 4)) ℤ 1}
    (he : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 e)
      (loopCone (K 0))ᶜ)
    (he1 : ∀ x : C(ℝ, E3), ContDiff ℝ 1 x → Function.Periodic x (2 * Real.pi) →
      (∀ u t, K 0 u ≠ x t) → ∀ ρ : ℝ, 0 < ρ →
        Finsupp.linearCombination ℤ e (loopChain ρ x) = curveLinkingNumber (K 0) x)
    {r : ℝ} (hr : 0 < r) :
    singularCochainMap ℤ ℤ 1 (cubeChart T r) e
      (ofPath ((circlePath ⟨4 / 5, 3 / 5⟩ (1 / 10)).map sliceMap.continuous)) = 1 := by
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  let x : C(ℝ, E3) := ⟨fun θ => T 0 (0, Complex.exp (θ * Complex.I)),
    (T.continuous 0).comp (by fun_prop)⟩
  have hx : ContDiff ℝ 1 x :=
    ((T.contDiff_apply 0).comp (contDiff_const.prodMk (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)))).of_le ENat.LEInfty.out
  have hxp : Function.Periodic x (2 * Real.pi) := fun θ => by
    change T 0 (0, _) = T 0 (0, _)
    rw [show Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]]
  have hxz : ∀ u t, K 0 u ≠ x t := fun u t h => by
    rw [← T.core 0 u] at h
    exact Complex.exp_ne_zero _ (T.disc_eq_of_apply_eq h).symm
  have hlk : curveLinkingNumber (K 0) x = 1 := by
    refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq ?_
    have h : linkingIntegral (K 0) x = 4 * Real.pi * Real.sign (T.coreFrameDet 0) :=
      T.linkingIntegral_meridian 0
    rw [Real.sign_of_pos hT] at h
    simpa using h
  have hval := he1 x hx hxp hxz r hr
  rw [hlk, loopChain_eq_single_ofPath r hxp, Finsupp.linearCombination_single, one_smul] at hval
  rw [← hval]
  let H : C(unitInterval × unitInterval, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun q => r • (stereoInv (T 0 (0, ((1 - (q.1 : ℝ)) * (r / 10) + q.1 : ℝ) *
        Complex.exp ((2 * Real.pi * q.2 : ℝ) * Complex.I))) : EuclideanSpace ℝ (Fin 4)),
      ((continuous_subtype_val.comp continuous_stereoInv).comp
        ((T.continuous 0).comp (by fun_prop))).const_smul r⟩
  refine apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn he H (fun q h => ?_) (fun s => ?_) _ _
    (fun s => ?_) fun s => ?_
  · change r • (stereoInv _ : EuclideanSpace ℝ (Fin 4)) ∈ loopCone (K 0) at h
    rw [smul_stereoInv_mem_loopCone_iff hr] at h
    obtain ⟨u, hu⟩ := h
    rw [← T.core 0 u] at hu
    have h0 := (T.disc_eq_of_apply_eq hu).symm
    rw [mul_eq_zero, Complex.ofReal_eq_zero] at h0
    refine h0.elim (fun h' => ?_) (Complex.exp_ne_zero _)
    rcases q.1.2.1.eq_or_lt with h4 | h4
    · rw [← h4] at h'
      linarith
    · linarith [mul_nonneg (sub_nonneg.2 q.1.2.2) (show 0 ≤ r / 10 by positivity)]
  · simp [H, Complex.exp_two_pi_mul_I]
  · change coneChart T r (WithLp.toLp 2 fun i =>
      unitClamp (sliceMap (circlePath ⟨4 / 5, 3 / 5⟩ (1 / 10) s) i)) = _
    rw [circlePath_apply, coneChart]
    set θ : ℝ := 2 * Real.pi * s
    have := Real.neg_one_le_cos θ
    have := Real.cos_le_one θ
    have := Real.neg_one_le_sin θ
    have := Real.sin_le_one θ
    simp only [sliceMap, ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [(unitClamp_eq_iff (a := 4 / 5 + 1 / 10 * Real.cos θ)
        ⟨by linarith, by linarith⟩).2 rfl,
      (unitClamp_eq_iff (a := 3 / 5 + 1 / 10 * Real.sin θ) ⟨by linarith, by linarith⟩).2 rfl,
      (unitClamp_eq_iff (a := 2 / 5) (by norm_num)).2 rfl,
      (unitClamp_eq_iff (a := 1 / 5) (by norm_num)).2 rfl]
    change _ = r • (stereoInv (T 0 (0, ((1 - ((0 : unitInterval) : ℝ)) * (r / 10) +
      ((0 : unitInterval) : ℝ) : ℝ) * Complex.exp ((θ : ℝ) * Complex.I))) :
        EuclideanSpace ℝ (Fin 4))
    rw [show (3 / 5 + 2 / 5 : ℝ) = 1 by norm_num, mul_one, sub_self, mul_zero,
      add_sub_cancel_left, add_sub_cancel_left, Icc.coe_zero, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    congr 4
    push_cast
    ring_nf
  · rw [loopPath_apply]
    simp [H, x]

/-- **The product at a point of the cone.**  Let `τ` be a tube of positive frame of a knot, `F`
as above, `e` a linking cochain of the knot, and `0 < r ≤ 1`.  On a chain whose boundary lies in
`C(ℝ⁴ ∖ cone) + C(F ≠ r)` and which represents the orientation at `r σ(K 0)`, the value of
`δe ∪ δ(F^* arg_r)` is `1`. -/
theorem linearCombination_cup_coneAngleMap_eq_one (T : Tube K) (hT : 0 < T.coreFrameDet 0)
    {F : C(EuclideanSpace ℝ (Fin 4), ℂ)}
    (hF : ∀ ρ t : ℝ, ∀ w : ℂ, 0 ≤ ρ → ‖w‖ ≤ 1 →
      F (ρ • (stereoInv (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4))) =
        ρ * Complex.exp (t * Complex.I))
    {e : singularCochain (EuclideanSpace ℝ (Fin 4)) ℤ 1}
    (he : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 e)
      (loopCone (K 0))ᶜ)
    (he1 : ∀ x : C(ℝ, E3), ContDiff ℝ 1 x → Function.Periodic x (2 * Real.pi) →
      (∀ u t, K 0 u ≠ x t) → ∀ ρ : ℝ, 0 < ρ →
        Finsupp.linearCombination ℤ e (loopChain ρ x) = curveLinkingNumber (K 0) x)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {c : singularChain (EuclideanSpace ℝ (Fin 4)) 4}
    (hdc : singularChainBoundary (EuclideanSpace ℝ (Fin 4)) 4 c ∈
      singularChainsIn (EuclideanSpace ℝ (Fin 4)) (loopCone (K 0))ᶜ 3 ⊔
        singularChainsIn (EuclideanSpace ℝ (Fin 4)) (F ⁻¹' {(r : ℂ)})ᶜ 3)
    (hloc : Manifold.IsLocalCycleAt (Manifold.Orientation.euclidean 4) c
      (r • (stereoInv (K 0 0) : EuclideanSpace ℝ (Fin 4)))) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2
      (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 e)
      (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1
        (singularCochainMap ℤ ℤ 1 F (argCochain r)))) c = 1 := by
  set g := cubeChart T r with hg
  have hFg : F.comp g = (angleChart r).comp secondPair := comp_cubeChart T hF hr hr1
  have hfirst : ∀ q, g q ∈ loopCone (K 0) → firstPair q = (⟨4 / 5, 3 / 5⟩ : ℂ) := fun q h =>
    firstPair_eq_of_cubeChart_mem T hr hr1 h
  have hsecond : ∀ q, F (g q) = r → secondPair q = (⟨2 / 5, 1 / 5⟩ : ℂ) := fun q h =>
    angleChart_eq hr hr1 ((DFunLike.congr_fun hFg q).symm.trans h)
  set p₀ : EuclideanSpace ℝ (Fin 4) := r • (stereoInv (K 0 0) : EuclideanSpace ℝ (Fin 4))
    with hp₀
  have huniq : ∀ q, g q = p₀ → q = Manifold.FlatTorus.cubeCentre 4 := fun q h =>
    eq_cubeCentre_of_cubeChart_eq T hF hr hr1 q h
  have hsimp := isLocalCycleAt_affineChain_cubeChart T hT hF hr hr1
  -- move to the cube
  have hA : IsOpen (loopCone (K 0))ᶜ :=
    (isClosed_loopCone (K.contDiff 0).continuous (K.periodic 0)).isOpen_compl
  have hB' : IsOpen (F ⁻¹' {(r : ℂ)})ᶜ := (isClosed_singleton.preimage F.continuous).isOpen_compl
  set a := singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 e with ha
  set v := singularCochainMap ℤ ℤ 1 F (argCochain r) with hv
  have hb : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 v)
      (F ⁻¹' {(r : ℂ)})ᶜ := by
    rw [hv, ← singularCochainMap_singularCoboundary]
    exact (isVanishingOn_coboundary_argCochain (r : ℂ)).singularCochainMap ℤ F
  have hcoc : singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 4
      (cochainCup (LinearMap.mul ℤ ℤ) 2 2 a
        (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 v)) = 0 :=
    LinearMap.mem_ker.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
      (LinearMap.mem_ker.2 (singularCoboundary_singularCoboundary 1 e))
      (LinearMap.mem_ker.2 (singularCoboundary_singularCoboundary 1 v)))
  have hbox := singularChainBoundary_boxChain_mem g (A := (loopCone (K 0))ᶜ)
    (B := (F ⁻¹' {(r : ℂ)})ᶜ)
    (fun q hq h => by
      have h1 := hfirst q h
      have a := congrArg Complex.re h1
      have b := congrArg Complex.im h1
      simp [firstPair] at a b
      rcases hq with e | e | e | e <;> linarith)
    (fun q hq h => by
      have h2 := hsecond q h
      have a := congrArg Complex.re h2
      have b := congrArg Complex.im h2
      simp [secondPair] at a b
      rcases hq with e | e | e | e <;> linarith)
  have hrel : HomologousRel ((loopCone (K 0))ᶜ ∪ (F ⁻¹' {(r : ℂ)})ᶜ) c (boxChain g) := by
    refine HomologousRel.mono ?_
      ((hloc.homologousRel finrank_euclideanSpace_fin BoundarylessManifold.isInteriorPoint
        hsimp).trans (homologousRel_boxChain g huniq).symm)
    intro y hy
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage, mem_singleton_iff] at h
    obtain ⟨⟨ρ, s, hρ0, rfl⟩, hFy⟩ := h
    rw [← T.core 0 s, hF ρ s 0 hρ0 (by simp)] at hFy
    have hn := congrArg norm hFy
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ0, Real.norm_of_nonneg hr.le] at hn
    subst hn
    rw [mul_right_eq_self₀, or_iff_left (Complex.ofReal_ne_zero.2 hr.ne'),
      Complex.exp_eq_one_iff] at hFy
    obtain ⟨k, hk⟩ := hFy
    have hs : s = k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa using this
    refine hy ?_
    rw [mem_singleton_iff, hp₀, hs]
    congr 2
    rw [← T.core 0 0, ← T.core 0 (k * (2 * Real.pi))]
    refine congrArg stereoInv ?_
    simpa using T.apply_add_int_mul 0 0 k 0
  rw [linearCombination_eq_of_homologousRel_union ℤ hA hB' hcoc
    (by rw [cochainCup_eq_cochainCupAux]; exact he.cochainCupAux_left _ _ _ _)
    (by rw [cochainCup_eq_cochainCupAux]; exact hb.cochainCupAux_right _ _ _ _) hdc hbox hrel]
  -- the cube
  have hpush : boxChain g = singularChainPush 4 g
      (boxChain (ContinuousMap.id (EuclideanSpace ℝ (Fin 4)))) := by
    rw [boxChain, boxChain, map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_zsmul, affineChain, affineChain, singularChainPush_single]
    congr 2
  rw [hpush, ← linearCombination_singularCochainMap_eq (R := ℤ), singularCochainMap_cochainCup,
    singularCochainMap_singularCoboundary, singularCochainMap_singularCoboundary, hv,
    ← LinearMap.comp_apply (singularCochainMap ℤ ℤ 1 g) (singularCochainMap ℤ ℤ 1 F),
    ← singularCochainMap_comp, hFg, singularCochainMap_comp, LinearMap.comp_apply]
  obtain ⟨hψ, hψ1⟩ := coboundary_angleChart_triangle hr hr1
  refine linearCombination_cup_boxChain_eq_one ?_ (δ := 1 / 10) (by norm_num)
    (apply_slice_circle_eq_one T hT he he1 hr) hψ hψ1
  rw [← singularCochainMap_singularCoboundary]
  exact (he.singularCochainMap ℤ g).mono fun q hq h => hq (hfirst q h)

end Knot.GordonLitherland
