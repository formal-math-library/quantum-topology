/-
Horospherical coordinates of hyperbolic 3-space: isometries are smooth and preserve the metric
tensor.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Riemannian.Warped

/-!
# Horospherical coordinates

In the coordinates `(r, x, y) = (-log t, re z, im z)` of the upper half-space the hyperbolic metric
`(dx² + dy² + dt²) / t²` is the warped metric `dr² + e^{2r} (dx² + dy²)`; the surfaces `r = const`
are the horospheres centred at `∞`.  This file defines these coordinates and shows that every
isometry of hyperbolic 3-space, read in them, is a smooth map of `ℝ³` that preserves this metric
tensor.

The isometries are the Möbius transformations and their composites with the reflection
`(z, t) ↦ (conj z, t)`, and the Poincaré extension of a Möbius transformation is a rational
function of the coordinates: this gives the smoothness.  The metric tensor is recovered from the
distance: along a curve `c` through `y` with velocity `v` the quantity `2 (cosh d(y, c s) - 1) / s²`
tends to the value of the tensor on `(v, v)`; a differentiable map that preserves the distance
therefore preserves the tensor.

* `Hyperbolic.UpperHalfSpace.horo`: the coordinates, a homeomorphism onto `ℝ³`.
* `Hyperbolic.contDiff_horo_isometry`: isometries are smooth in these coordinates.
* `Hyperbolic.Horospherical.tendsto_cosh_dist_horo_symm`: the metric tensor as the second order
  part of the distance.
* `Hyperbolic.warpedMetric_horo_isometry`: isometries preserve `dr² + e^{2r} (dx² + dy²)`.
-/

open scoped ContDiff Topology

noncomputable section

namespace Hyperbolic

open Riemannian

/-- Horospherical coordinates `(z, t) ↦ (-log t, re z, im z)` of hyperbolic 3-space. -/
def UpperHalfSpace.horo : UpperHalfSpace ≃ₜ E3 where
  toFun p := !₂[-Real.log p.t, p.z.re, p.z.im]
  invFun y := UpperHalfSpace.mk ⟨y 1, y 2⟩ (Real.exp (-(y 0))) (Real.exp_pos _)
  left_inv p := by
    refine UpperHalfSpace.ext ?_ ?_
    · simp
    · simp [Real.exp_log p.t_pos]
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    have hc := UpperHalfSpace.continuous_coords
    have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp hc
    have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp hc
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (ht.log fun p => p.t_pos.ne').neg
    · exact Complex.continuous_re.comp hz
    · exact Complex.continuous_im.comp hz
  continuous_invFun := by
    have h : Continuous fun y : E3 =>
        (⟨((⟨y 1, y 2⟩ : ℂ), Real.exp (-(y 0))), Real.exp_pos _⟩ : {q : ℂ × ℝ // 0 < q.2}) := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · have e : (fun y : E3 => (⟨y 1, y 2⟩ : ℂ)) =
            fun y : E3 => Complex.equivRealProdCLM.symm (y 1, y 2) := by
          funext y
          rfl
        rw [e]
        exact Complex.equivRealProdCLM.symm.continuous.comp
          ((coord 1).continuous.prodMk (coord 2).continuous)
      · exact Real.continuous_exp.comp (coord 0).continuous.neg
    exact UpperHalfSpace.homeomorphSubtype.symm.continuous.comp h

/-- The horospherical coordinates of a point `(z, t)` are `(-log t, re z, im z)`. -/
theorem UpperHalfSpace.horo_apply (p : UpperHalfSpace) :
    UpperHalfSpace.horo p = !₂[-Real.log p.t, p.z.re, p.z.im] :=
  rfl

/-- The point with horospherical coordinates `(r, x, y)` is `(x + i y, e^{-r})`. -/
theorem UpperHalfSpace.horo_symm_apply (y : E3) :
    UpperHalfSpace.horo.symm y =
      UpperHalfSpace.mk ⟨y 1, y 2⟩ (Real.exp (-(y 0))) (Real.exp_pos _) :=
  rfl

namespace Horospherical

open UpperHalfSpace

/-- The complex coordinate of the point with horospherical coordinates `y`. -/
theorem horo_symm_z (y : E3) : (horo.symm y).z = ⟨y 1, y 2⟩ :=
  rfl

/-- The height of the point with horospherical coordinates `y`. -/
theorem horo_symm_t (y : E3) : (horo.symm y).t = Real.exp (-(y 0)) :=
  rfl

/-- The complex coordinate is a smooth function of the horospherical coordinates. -/
theorem contDiff_horo_symm_z : ContDiff ℝ ∞ fun y : E3 => (horo.symm y).z := by
  have e : (fun y : E3 => (horo.symm y).z) =
      fun y : E3 => Complex.equivRealProdCLM.symm (y 1, y 2) := by
    funext y
    rfl
  rw [e]
  exact Complex.equivRealProdCLM.symm.contDiff.comp ((coord 1).contDiff.prodMk (coord 2).contDiff)

/-- The height is a smooth function of the horospherical coordinates. -/
theorem contDiff_horo_symm_t : ContDiff ℝ ∞ fun y : E3 => (horo.symm y).t :=
  Real.contDiff_exp.comp (coord 0).contDiff.neg

/-- The square of the absolute value of a smooth complex function is smooth. -/
theorem contDiff_normSq {f : E3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun y => Complex.normSq (f y) := by
  have e : (fun y => Complex.normSq (f y)) =
      fun y => Complex.reCLM (f y) * Complex.reCLM (f y) +
        Complex.imCLM (f y) * Complex.imCLM (f y) := by
    funext y
    rw [Complex.normSq_apply]
    rfl
  rw [e]
  exact ((Complex.reCLM.contDiff.comp hf).mul (Complex.reCLM.contDiff.comp hf)).add
    ((Complex.imCLM.contDiff.comp hf).mul (Complex.imCLM.contDiff.comp hf))

/-- A map into `ℝ³` is smooth when its three coordinates are. -/
theorem contDiff_mk {f₀ f₁ f₂ : E3 → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) : ContDiff ℝ ∞ fun y : E3 => (!₂[f₀ y, f₁ y, f₂ y] : E3) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The Möbius transformation of a matrix of `SL(2, ℂ)` is smooth in horospherical
coordinates. -/
theorem contDiff_horo_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ContDiff ℝ ∞ fun y : E3 => horo (A • horo.symm y) := by
  have hz := contDiff_horo_symm_z
  have ht := contDiff_horo_symm_t
  have hD : ContDiff ℝ ∞ fun y : E3 => denom A (horo.symm y) :=
    (contDiff_normSq ((contDiff_const.mul hz).add contDiff_const)).add
      (contDiff_const.mul (ht.pow 2))
  have hD0 : ∀ y : E3, denom A (horo.symm y) ≠ 0 := fun y => (denom_pos A _).ne'
  have hN : ContDiff ℝ ∞ fun y : E3 =>
      (A 0 0 * (horo.symm y).z + A 0 1) * (starRingEnd ℂ) (A 1 0 * (horo.symm y).z + A 1 1) +
        A 0 0 * (starRingEnd ℂ) (A 1 0) * (((horo.symm y).t : ℝ) : ℂ) ^ 2 :=
    (((contDiff_const.mul hz).add contDiff_const).mul
      (Complex.conjCLE.contDiff.comp ((contDiff_const.mul hz).add contDiff_const))).add
        (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp ht).pow 2))
  have hT : ContDiff ℝ ∞ fun y : E3 => (A • horo.symm y).t := ht.div hD hD0
  have e : (fun y : E3 => horo (A • horo.symm y)) = fun y : E3 =>
      (!₂[-Real.log (A • horo.symm y).t,
        Complex.reCLM ((A 0 0 * (horo.symm y).z + A 0 1) *
            (starRingEnd ℂ) (A 1 0 * (horo.symm y).z + A 1 1) +
          A 0 0 * (starRingEnd ℂ) (A 1 0) * (((horo.symm y).t : ℝ) : ℂ) ^ 2) /
          denom A (horo.symm y),
        Complex.imCLM ((A 0 0 * (horo.symm y).z + A 0 1) *
            (starRingEnd ℂ) (A 1 0 * (horo.symm y).z + A 1 1) +
          A 0 0 * (starRingEnd ℂ) (A 1 0) * (((horo.symm y).t : ℝ) : ℂ) ^ 2) /
          denom A (horo.symm y)] : E3) := by
    funext y
    rw [horo_apply, smul_z, Complex.div_ofReal_re, Complex.div_ofReal_im]
    rfl
  rw [e]
  exact contDiff_mk ((hT.log fun y => (A • horo.symm y).t_pos.ne').neg)
    ((Complex.reCLM.contDiff.comp hN).div hD hD0) ((Complex.imCLM.contDiff.comp hN).div hD hD0)

/-- The reflection `(z, t) ↦ (conj z, t)` is smooth in horospherical coordinates. -/
theorem contDiff_horo_reflection :
    ContDiff ℝ ∞ fun y : E3 => horo (reflection (horo.symm y)) := by
  have e : (fun y : E3 => horo (reflection (horo.symm y))) =
      fun y : E3 => (!₂[y 0, y 1, -y 2] : E3) := by
    funext y
    rw [horo_apply, reflection_apply_t, reflection_apply_z, horo_symm_t, horo_symm_z]
    simp
  rw [e]
  exact contDiff_mk (coord 0).contDiff (coord 1).contDiff (coord 2).contDiff.neg

/-- **The metric tensor is the second order part of the distance.** For a curve `c` of `ℝ³`
through `y` with velocity `v`, the quantity `2 (cosh d - 1) / s²`, where `d` is the hyperbolic
distance of the points with horospherical coordinates `y` and `c s`, tends to the value on
`(v, v)` of the metric tensor `dr² + e^{2r} (dx² + dy²)` at `y`. -/
theorem tendsto_cosh_dist_horo_symm {y v : E3} {c : ℝ → E3} (hc : HasDerivAt c v 0)
    (hc0 : c 0 = y) :
    Filter.Tendsto
      (fun s : ℝ => 2 * (Real.cosh (dist (horo.symm y) (horo.symm (c s))) - 1) / s ^ 2)
      (𝓝[≠] 0) (𝓝 (warpedMetric Real.exp Real.exp y v v)) := by
  have h0 : HasDerivAt (fun s => c s 0) (v 0) 0 := (coord 0).hasFDerivAt.comp_hasDerivAt 0 hc
  have ha : HasDerivAt (fun s => c s 1) (v 1) 0 := (coord 1).hasFDerivAt.comp_hasDerivAt 0 hc
  have hb : HasDerivAt (fun s => c s 2) (v 2) 0 := (coord 2).hasFDerivAt.comp_hasDerivAt 0 hc
  have he : HasDerivAt (fun s => Real.exp (-(c s 0))) (Real.exp (-(c 0 0)) * -(v 0)) 0 :=
    (Real.hasDerivAt_exp _).comp 0 h0.neg
  have ta := ha.tendsto_slope_zero
  have tb := hb.tendsto_slope_zero
  have te := he.tendsto_slope_zero
  have tc : Filter.Tendsto (fun s => Real.exp (-(c s 0))) (𝓝[≠] 0) (𝓝 (Real.exp (-(c 0 0)))) :=
    he.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : Real.exp (-(c 0 0)) * Real.exp (-(c 0 0)) ≠ 0 := (mul_pos (Real.exp_pos _)
    (Real.exp_pos _)).ne'
  have key := (((ta.pow 2).add (tb.pow 2)).add (te.pow 2)).div (tendsto_const_nhds.mul tc) hpos
  have hval : ((v 1) ^ 2 + (v 2) ^ 2 + (Real.exp (-(c 0 0)) * -(v 0)) ^ 2) /
      (Real.exp (-(c 0 0)) * Real.exp (-(c 0 0))) = warpedMetric Real.exp Real.exp y v v := by
    rw [warpedMetric_apply, hc0]
    have h1 : Real.exp (-(y 0)) * Real.exp (y 0) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-(y 0)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    linear_combination (-(v 1 ^ 2 + v 2 ^ 2) * (Real.exp (-(y 0)) * Real.exp (y 0) + 1)) * h1
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  have hes : Real.exp (-(c s 0)) ≠ 0 := (Real.exp_pos _).ne'
  have he0 : Real.exp (-(c 0 0)) ≠ 0 := (Real.exp_pos _).ne'
  rw [cosh_dist, horo_symm_t, horo_symm_t, horo_symm_z, horo_symm_z, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, ← hc0]
  simp only [Pi.div_apply, zero_add, smul_eq_mul]
  field_simp
  ring

end Horospherical

open Horospherical in
/-- Every isometry of `H³` is smooth in horospherical coordinates. -/
theorem contDiff_horo_isometry (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ContDiff ℝ ∞ fun y : E3 => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm y)) := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection γ
  · exact contDiff_horo_smul A
  · have e : (fun y : E3 => UpperHalfSpace.horo
        ((moebius A * reflection) (UpperHalfSpace.horo.symm y))) =
        (fun y : E3 => UpperHalfSpace.horo (A • UpperHalfSpace.horo.symm y)) ∘
          fun y : E3 => UpperHalfSpace.horo (reflection (UpperHalfSpace.horo.symm y)) := by
      funext y
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rfl
    rw [e]
    exact (contDiff_horo_smul A).comp contDiff_horo_reflection

open Horospherical UpperHalfSpace in
/-- Every isometry of `H³` preserves the metric tensor `dr² + e^{2r} (dx² + dy²)`. -/
theorem warpedMetric_horo_isometry (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (y u v : E3) :
    warpedMetric Real.exp Real.exp (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm y)))
        (fderiv ℝ (fun z : E3 => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z))) y u)
        (fderiv ℝ (fun z : E3 => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z))) y v) =
      warpedMetric Real.exp Real.exp y u v := by
  obtain ⟨T, hT⟩ : ∃ T : E3 → E3, T = fun z : E3 => horo (γ (horo.symm z)) := ⟨_, rfl⟩
  rw [← hT]
  have hTy : ∀ z : E3, horo (γ (horo.symm z)) = T z := fun z => by rw [hT]
  rw [hTy]
  have hdiff : ∀ z, HasFDerivAt T (fderiv ℝ T z) z := fun z => by
    have h := contDiff_horo_isometry γ
    rw [← hT] at h
    exact (h.differentiable (by simp) z).hasFDerivAt
  -- the quadratic form of the metric tensor is preserved
  have hQ : ∀ z w : E3, warpedMetric Real.exp Real.exp (T z) (fderiv ℝ T z w) (fderiv ℝ T z w) =
      warpedMetric Real.exp Real.exp z w w := by
    intro z w
    have hline : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have hc2 : HasDerivAt (fun s : ℝ => T (z + s • w)) (fderiv ℝ T z w) 0 := by
      have h2 : HasFDerivAt T (fderiv ℝ T z) (z + (0 : ℝ) • w) := by
        simpa using hdiff z
      exact h2.comp_hasDerivAt 0 hline
    have t1 := tendsto_cosh_dist_horo_symm (y := z) hline (by simp)
    have t2 := tendsto_cosh_dist_horo_symm (y := T z) hc2 (by simp)
    have e : (fun s : ℝ =>
        2 * (Real.cosh (dist (horo.symm (T z)) (horo.symm (T (z + s • w)))) - 1) / s ^ 2) =
        fun s : ℝ => 2 * (Real.cosh (dist (horo.symm z) (horo.symm (z + s • w))) - 1) / s ^ 2 := by
      funext s
      rw [hT]
      simp only [Homeomorph.symm_apply_apply, IsometryEquiv.dist_eq]
    rw [e] at t2
    exact tendsto_nhds_unique t2 t1
  -- polarisation
  have hpol : ∀ z a b : E3, warpedMetric Real.exp Real.exp z a b =
      (warpedMetric Real.exp Real.exp z (a + b) (a + b) - warpedMetric Real.exp Real.exp z a a -
        warpedMetric Real.exp Real.exp z b b) / 2 := by
    intro z a b
    simp only [warpedMetric_apply, PiLp.add_apply]
    ring
  rw [hpol (T y), hpol y u v, ← map_add, hQ, hQ, hQ]

end Hyperbolic
