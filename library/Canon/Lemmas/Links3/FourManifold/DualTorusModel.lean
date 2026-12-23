/-
Discs in the real plane of `ℂ²` and tori that meet them once.
-/
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published3.FourManifold.GeometricDual
import Canon.TopologicalFour.Immersion.ClosedDisc

/-!
# Discs in the real plane and tori that meet them once

The torus `ψ(S¹) × S¹` of `ℂ²`, for a closed curve `ψ`, meets the disc of radius `1/2` about the
point `(c, 1)` in the real plane `ℝ²` in one point, transversally, when the curve crosses the real
axis once near `c`.  Its two standard circles can be contracted off the real plane.  Off an axis of
`ℂ²` the circle that links this axis cannot be contracted, and the other one can.

## Main results

* `Published3.DualTorusModel.isSmoothEmbedding_torus`
* `Published3.DualTorusModel.surjective_sumDeriv_torus`
* `Published3.DualTorusModel.isGeometricDual_torus`, with the tori over round circles and over a
  limaçon as examples
* `Published3.DualTorusModel.nullhomotopic_of_real`
* `Published3.DualTorusModel.not_nullhomotopic_of_map`
-/

open scoped Manifold ContDiff
open TopologicalFour Set

noncomputable section

namespace Published3.DualTorusModel

/-- The disc of radius `1/2` about `(c, 1)` in the real plane `ℝ²` of `ℂ²`. -/
def realDisc (c : ℝ) (s : ClosedDisc) : ℂ × ℂ :=
  (((c + s.val.re / 2 : ℝ) : ℂ), ((1 + s.val.im / 2 : ℝ) : ℂ))

/-- The torus `ψ(S¹) × S¹` of `ℂ²`. -/
def torus (ψ : Circle → ℂ) (p : Circle × Circle) : ℂ × ℂ := (ψ p.1, p.2)

/-- A point of the unit circle that is a positive real number is `1`. -/
theorem eq_one_of_im_eq_zero {b : Circle} (h : (b : ℂ).im = 0) (hpos : 0 < (b : ℂ).re) : b = 1 := by
  have h1 : (b : ℂ).re ^ 2 = 1 := by
    have h2 := Circle.normSq_coe b
    rw [Complex.normSq_apply, h] at h2
    nlinarith
  have h2 : (b : ℂ).re = 1 := by nlinarith
  exact Subtype.ext (Complex.ext (by simpa using h2) (by simpa using h))

/-- The differential of the disc is onto the real plane. -/
theorem exists_mfderiv_realDisc (c : ℝ) (s : ClosedDisc) (x y : ℝ) :
    ∃ u, mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (realDisc c) s u = ((x : ℂ), (y : ℂ)) := by
  have hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val s :=
    ClosedDisc.contMDiff_val.mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (fun z : ℂ => ((c + z.re / 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • Complex.reCLM)) s.val := by
    have h := (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • Complex.reCLM)).hasFDerivAt
      (x := s.val) |>.const_add (c : ℂ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [div_eq_inv_mul]
  have h2 : HasFDerivAt (fun z : ℂ => ((1 + z.im / 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • Complex.imCLM)) s.val := by
    have h := (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • Complex.imCLM)).hasFDerivAt
      (x := s.val) |>.const_add (1 : ℂ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [div_eq_inv_mul]
  obtain ⟨u, hu⟩ := (ClosedDisc.bijective_mfderiv_val s).2 (⟨2 * x, 2 * y⟩ : ℂ)
  refine ⟨u, ?_⟩
  have e1 := h1.hasMFDerivAt.comp s hv.hasMFDerivAt
  have e2 := h2.hasMFDerivAt.comp s hv.hasMFDerivAt
  have e : mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (realDisc c) s = _ := (e1.prodMk e2).mfderiv
  rw [e]
  change ((((1 / 2 : ℝ) * (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val s u : ℂ).re : ℝ) : ℂ),
    (((1 / 2 : ℝ) * (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val s u : ℂ).im : ℝ) : ℂ)) = _
  rw [hu]
  simp

/-- The imaginary part of the differential of a closed curve that crosses the real axis is onto. -/
theorem exists_mfderiv_curve {ψ : Circle → ℂ} (hψ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ψ 1) {d : ℂ}
    (hd : HasDerivAt (fun t : ℝ => ψ (Circle.exp t)) d 0) (hd0 : d.im ≠ 0) (x : ℝ) :
    ∃ v, ∃ p : ℂ, mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ψ 1 v = p ∧ p.im = x := by
  have h0 : Circle.exp 0 = 1 := Circle.exp_zero
  obtain ⟨A, B, hA, -, hAB⟩ := Manifold.mfderiv_comp_circleExp (e := ψ) (t := 0) (by rwa [h0])
  have h1 : A (B 1) = d := by
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (ψ ∘ Circle.exp) 0 = _ :=
      mfderiv_eq_fderiv.trans hd.hasFDerivAt.fderiv
    rw [hAB] at h2
    simpa using congrArg (fun C : ℝ →L[ℝ] ℂ => C 1) h2
  rw [h0] at hA
  refine ⟨(x / d.im) • B 1, A ((x / d.im) • B 1), by rw [hA]; rfl, ?_⟩
  rw [map_smul, h1, Complex.smul_im, smul_eq_mul, div_mul_cancel₀ x hd0]

/-- The derivative of the unit circle at `1`. -/
theorem hasDerivAt_circle : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I
  simpa [Circle.coe_exp] using h1.cexp

/-- The unit circle is smoothly embedded in the plane. -/
theorem isSmoothEmbedding_circle :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
  have := finrank_real_complex_fact'
  Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) Manifold.contMDiff_circle_coe
    Subtype.val_injective fun v => by convert! injective_mvfderiv_subtypeVal_sphere (E := ℂ) v

/-- The torus over a smoothly embedded closed curve is smoothly embedded. -/
theorem isSmoothEmbedding_torus {ψ : Circle → ℂ}
    (hψ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ ψ) :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (torus ψ) :=
  hψ.prodMap isSmoothEmbedding_circle

/-- A map whose differential is onto the real plane is transverse to the torus over a closed curve
that crosses the real axis. -/
theorem surjective_sumDeriv_torus {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*}
    [TopologicalSpace A] [ChartedSpace HA A] {g : A → ℂ × ℂ} {s : A}
    (hg : ∀ x y : ℝ, ∃ u, mfderiv IA (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g s u = ((x : ℂ), (y : ℂ)))
    {ψ : Circle → ℂ} (hψ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ψ 1) {d : ℂ}
    (hd : HasDerivAt (fun t : ℝ => ψ (Circle.exp t)) d 0) (hd0 : d.im ≠ 0) :
    Function.Surjective (Manifold.sumDeriv IA ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g
      (torus ψ) s (1, 1)) := by
  rintro ⟨z, w⟩
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) 1 :=
    (Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero
  obtain ⟨v, x, hv, hx⟩ := exists_mfderiv_curve hψ hd hd0 z.im
  obtain ⟨v', y, hv', hy⟩ := exists_mfderiv_curve hcoe hasDerivAt_circle (by simp) w.im
  obtain ⟨u, hu⟩ := hg (z.re - x.re) (w.re - y.re)
  refine ⟨(u, (v, v')), ?_⟩
  have hT : mfderiv ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torus ψ) (1, 1) = _ :=
    mfderiv_prodMap (p := ((1 : Circle), (1 : Circle))) hψ hcoe
  have hTv : mfderiv ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torus ψ) (1, 1) (v, v') =
      (x, y) := by
    rw [hT]
    exact Prod.ext hv hv'
  have hsum : Manifold.sumDeriv IA ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g
      (torus ψ) s (1, 1) (u, (v, v')) =
      (show ℂ × ℂ from mfderiv IA (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g s u) +
        (show ℂ × ℂ from mfderiv ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torus ψ) (1, 1)
          (v, v')) := rfl
  rw [hsum, hu, hTv]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · simp
  · simpa using hx
  · simp
  · simpa using hy

/-- Take discs in the real plane about the points `(c j, 1)`.  A torus over a closed curve that
crosses the real axis at one point near `c i`, and nowhere near the other `c j`, meets the disc `i`
in one point, transversally, and misses the others. -/
theorem isGeometricDual_torus {ι : Type*} {c : ι → ℝ} {i : ι} {ψ : Circle → ℂ}
    (hψ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ψ 1) {x : ℝ} (h1 : ψ 1 = x) (hx : |x - c i| ≤ 1 / 2)
    {d : ℂ} (hd : HasDerivAt (fun t : ℝ => ψ (Circle.exp t)) d 0) (hd0 : d.im ≠ 0)
    (honce : ∀ a, (ψ a).im = 0 → |(ψ a).re - c i| ≤ 1 / 2 → a = 1)
    (hne : ∀ j, j ≠ i → ∀ a, (ψ a).im = 0 → 1 / 2 < |(ψ a).re - c j|) :
    IsGeometricDual (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun j => realDisc (c j)) i (torus ψ) := by
  have near : ∀ j s p, realDisc (c j) s = torus ψ p →
      (ψ p.1).im = 0 ∧ |(ψ p.1).re - c j| ≤ 1 / 2 ∧ p.2 = 1 ∧ s.val.im = 0 ∧
        (ψ p.1).re = c j + s.val.re / 2 := by
    rintro j s ⟨a, b⟩ h
    have e1 : ((c j + s.val.re / 2 : ℝ) : ℂ) = ψ a := congrArg Prod.fst h
    have e2 : ((1 + s.val.im / 2 : ℝ) : ℂ) = b := congrArg Prod.snd h
    have hre : |s.val.re| ≤ 1 := (Complex.abs_re_le_norm _).trans s.norm_val_le
    have him : |s.val.im| ≤ 1 := (Complex.abs_im_le_norm _).trans s.norm_val_le
    have hb : b = 1 := by
      refine eq_one_of_im_eq_zero (by rw [← e2]; exact Complex.ofReal_im _) ?_
      rw [← e2, Complex.ofReal_re]
      linarith [neg_le_of_abs_le him]
    refine ⟨by rw [← e1]; exact Complex.ofReal_im _, ?_, hb, ?_, ?_⟩
    · rw [← e1, Complex.ofReal_re, add_sub_cancel_left, abs_div, abs_two]
      linarith
    · have e3 : ((1 + s.val.im / 2 : ℝ) : ℂ) = (1 : ℝ) := by rw [e2, hb]; simp
      linarith [Complex.ofReal_injective e3]
    · rw [← e1, Complex.ofReal_re]
  have hx' : ‖((2 * (x - c i) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    linarith
  refine ⟨fun s p h => ?_, ⟨(ClosedDisc.mk _ hx', 1, 1), ?_, fun q hq => ?_⟩, fun j hj s p h => ?_⟩
  · obtain ⟨a, b⟩ := p
    obtain ⟨h2, h3, rfl, -⟩ := near i s _ h
    obtain rfl := honce a h2 h3
    exact surjective_sumDeriv_torus (exists_mfderiv_realDisc (c i) s) hψ hd hd0
  · refine Prod.ext ?_ ?_
    · simp only [realDisc, torus, h1, ClosedDisc.val_mk, Complex.ofReal_re]
      congr 1
      ring
    · simp [realDisc, torus]
  · obtain ⟨s, a, b⟩ := q
    obtain ⟨h2, h3, rfl, h4, h5⟩ := near i s _ hq
    obtain rfl := honce a h2 h3
    refine Prod.ext (ClosedDisc.ext (Complex.ext ?_ ?_)) rfl
    · rw [h1, Complex.ofReal_re] at h5
      rw [ClosedDisc.val_mk, Complex.ofReal_re]
      linarith
    · rw [ClosedDisc.val_mk, Complex.ofReal_im]
      exact h4
  · obtain ⟨h2, h3, -⟩ := near j s p h
    exact (hne j hj p.1 h2).not_ge h3

/-- The circle of radius `r` about the point `b` of the real axis. -/
def circleAbout (b r : ℝ) (z : Circle) : ℂ := b + r * z

/-- A circle about a point of the real axis is smoothly embedded. -/
theorem isSmoothEmbedding_circleAbout (b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circleAbout b r) := by
  have := finrank_real_complex_fact'
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp
      Manifold.contMDiff_circle_coe)
    (fun z w h => Subtype.ext (mul_left_cancel₀ hr' (add_left_cancel h))) fun z => ?_
  have h1 : HasFDerivAt (fun w : ℂ => b + r * w) (r • ContinuousLinearMap.id ℝ ℂ) (z : ℂ) := by
    refine ((r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.const_add (b : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    simp
  have h2 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z _ :=
    ((Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have e : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (circleAbout b r) z = _ := (h1.hasMFDerivAt.comp z h2).mfderiv
  have h3 : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) := by
    convert! injective_mvfderiv_subtypeVal_sphere (E := ℂ) z
  rw [e]
  exact (smul_right_injective ℂ hr).comp h3

/-- The torus over the circle of radius `r` about `b` meets the disc `i` in one point,
transversally, when `b + r` is near `c i` and neither `b - r` nor the other discs are. -/
theorem isGeometricDual_circleAbout {ι : Type*} {c : ι → ℝ} {i : ι} {b r : ℝ} (hr : r ≠ 0)
    (h1 : |b + r - c i| ≤ 1 / 2) (h2 : 1 / 2 < |b - r - c i|)
    (hne : ∀ j, j ≠ i → 1 / 2 < |b + r - c j| ∧ 1 / 2 < |b - r - c j|) :
    IsGeometricDual (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun j => realDisc (c j)) i (torus (circleAbout b r)) := by
  have hd : HasDerivAt (fun t : ℝ => circleAbout b r (Circle.exp t)) (r * Complex.I) 0 :=
    (hasDerivAt_circle.const_mul (r : ℂ)).const_add (b : ℂ)
  have hcases (a : Circle) (ha : (circleAbout b r a).im = 0) :
      a = 1 ∧ (circleAbout b r a).re = b + r ∨ (circleAbout b r a).re = b - r := by
    have h3 : (a : ℂ).im = 0 := by simpa [circleAbout, hr] using ha
    have h5 := Circle.normSq_coe a
    rw [Complex.normSq_apply, h3] at h5
    have h4 : (circleAbout b r a).re = b + r * (a : ℂ).re := by simp [circleAbout]
    rcases mul_self_eq_one_iff.1 (show (a : ℂ).re * (a : ℂ).re = 1 by linarith) with h | h
    · exact .inl ⟨eq_one_of_im_eq_zero h3 (by rw [h]; exact one_pos), by rw [h4, h, mul_one]⟩
    · exact .inr (by rw [h4, h]; ring)
  refine isGeometricDual_torus ((isSmoothEmbedding_circleAbout b hr).contMDiff.mdifferentiableAt
    (by simp)) (x := b + r) (by simp [circleAbout]) h1 hd (by simpa using hr)
    (fun a ha h => ?_) fun j hj a ha => ?_
  · rcases hcases a ha with h3 | h3
    · exact h3.1
    · rw [h3] at h
      exact absurd h h2.not_ge
  · rcases hcases a ha with h3 | h3
    · rw [h3.2]
      exact (hne j hj).1
    · rw [h3]
      exact (hne j hj).2

/-- The closed curve `a ↦ a² + a`, a limaçon, which crosses itself at `-1`. -/
def limacon (a : Circle) : ℂ := a * a + a

/-- The limaçon stays near the origin. -/
theorem norm_limacon_le (a : Circle) : ‖limacon a‖ ≤ 3 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, a.norm_coe]
  norm_num

/-- The torus over the limaçon meets the disc about `(2, 1)` in one point, transversally. -/
theorem isGeometricDual_limacon :
    IsGeometricDual (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun _ : Unit => realDisc 2) () (torus limacon) := by
  have hψ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 limacon :=
    ((contDiff_id.mul contDiff_id).add contDiff_id).contMDiff.comp
      (Manifold.contMDiff_circle_coe (n := 1))
  refine isGeometricDual_torus (hψ.mdifferentiableAt one_ne_zero) (x := 2) ?_ (by simp)
    ((hasDerivAt_circle.mul hasDerivAt_circle).add hasDerivAt_circle) ?_ (fun a him hre => ?_)
    fun j hj => absurd (Subsingleton.elim j ()) hj
  · simp [limacon]
    norm_num
  · simp
    norm_num
  · have hn : (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    have h1 : (a : ℂ).im * (2 * (a : ℂ).re + 1) = 0 := by
      rw [← him]; simp [limacon]; ring
    have h2 : (limacon a).re = (a : ℂ).re * (a : ℂ).re - (a : ℂ).im * (a : ℂ).im + (a : ℂ).re := by
      simp [limacon]
    have h3 := neg_le_of_abs_le hre
    rw [h2] at h3
    rcases mul_eq_zero.1 h1 with h4 | h4
    · refine eq_one_of_im_eq_zero h4 ?_
      rw [h4] at h3 hn
      nlinarith
    · exfalso
      nlinarith

/-- The limaçon takes one value twice. -/
theorem not_injective_limacon : ¬ Function.Injective limacon := by
  intro h
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hn : ∀ r : ℝ, r * r = 3 → ‖(⟨-1 / 2, r / 2⟩ : ℂ)‖ = 1 := fun r hr => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    nlinarith
  have h1 := h (a₁ := ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, mem_sphere_zero_iff_norm.2 (hn _ h3)⟩)
    (a₂ := ⟨⟨-1 / 2, -Real.sqrt 3 / 2⟩, mem_sphere_zero_iff_norm.2 (hn _ (by linarith))⟩) (by
      refine Complex.ext ?_ ?_ <;> simp [limacon] <;> ring)
  have h2 := congrArg (fun z : Circle => (z : ℂ).im) h1
  have h4 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  simp only at h2
  linarith

/-- Off a subset of the real plane the standard circles of the torus are null-homotopic. -/
theorem nullhomotopic_of_real {X : Set (ℂ × ℂ)} (hX : ∀ p ∈ X, p.1.im = 0 ∧ p.2.im = 0)
    {ψ : Circle → ℂ} (h1 : (ψ 1).im = 0) (c : C(Circle, (Xᶜ : Set (ℂ × ℂ))))
    (hc : (∀ z, (c z : ℂ × ℂ) = torus ψ (z, 1)) ∨ ∀ z, (c z : ℂ × ℂ) = torus ψ (1, z)) :
    c.Nullhomotopic := by
  have hcont : Continuous fun z => (c z : ℂ × ℂ) := continuous_subtype_val.comp c.continuous
  rcases hc with hc | hc
  · have hm : ∀ q : unitInterval × Circle,
        ((1 - (q.1 : ℝ) : ℂ) * (c q.2 : ℂ × ℂ).1, 1 + (q.1 : ℝ) * Complex.I) ∈ Xᶜ := by
      rintro ⟨t, z⟩ h
      have h2 : (t : ℝ) = 0 := by simpa using (hX _ h).2
      have h3 : ((1 - (t : ℝ) : ℂ) * (c z : ℂ × ℂ).1, 1 + (t : ℝ) * Complex.I) = c z :=
        Prod.ext (by simp [h2]) (by simp [h2, hc, torus])
      exact (c z).2 (h3 ▸ h)
    refine ⟨⟨(0, 1 + Complex.I), by simpa using hm (1, 1)⟩, ⟨?_⟩⟩
    exact
      { toFun := fun q => ⟨_, hm q⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · exact (continuous_const.sub (Complex.continuous_ofReal.comp
              (continuous_subtype_val.comp continuous_fst))).mul
              (hcont.fst.comp continuous_snd)
          · fun_prop
        map_zero_left := fun z => Subtype.ext (by simp [hc, torus])
        map_one_left := fun z => Subtype.ext (by simp) }
  · have hm : ∀ q : unitInterval × Circle,
        (ψ 1 + (q.1 : ℝ) * Complex.I, (1 - (q.1 : ℝ) : ℂ) * (c q.2 : ℂ × ℂ).2) ∈ Xᶜ := by
      rintro ⟨t, z⟩ h
      have h2 : (t : ℝ) = 0 := by simpa [h1] using (hX _ h).1
      have h3 : (ψ 1 + (t : ℝ) * Complex.I, (1 - (t : ℝ) : ℂ) * (c z : ℂ × ℂ).2) = c z :=
        Prod.ext (by simp [h2, hc, torus]) (by simp [h2])
      exact (c z).2 (h3 ▸ h)
    refine ⟨⟨(ψ 1 + Complex.I, 0), by simpa using hm (1, 1)⟩, ⟨?_⟩⟩
    exact
      { toFun := fun q => ⟨_, hm q⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · fun_prop
          · exact (continuous_const.sub (Complex.continuous_ofReal.comp
              (continuous_subtype_val.comp continuous_fst))).mul
              (hcont.snd.comp continuous_snd)
        map_zero_left := fun z => Subtype.ext (by simp [hc, torus])
        map_one_left := fun z => Subtype.ext (by simp) }

/-- A torus over a closed curve near the origin misses the disc about `(9, 1)`. -/
theorem torus_notMem_far {ψ : Circle → ℂ} (hψ : ∀ a, ‖ψ a‖ ≤ 3) (p : Circle × Circle) :
    torus ψ p ∉ ⋃ _ : Unit, range (realDisc 9) := by
  rintro ⟨_, ⟨-, rfl⟩, s, hs⟩
  have h1 : ((9 + s.val.re / 2 : ℝ) : ℂ) = ψ p.1 := congrArg Prod.fst hs
  have h2 := neg_le_of_abs_le ((Complex.abs_re_le_norm s.val).trans s.norm_val_le)
  have h3 := (Complex.re_le_norm (ψ p.1)).trans (hψ p.1)
  rw [← h1, Complex.ofReal_re] at h3
  linarith

/-- Off the disc about `(9, 1)` the standard circles of such a torus are null-homotopic. -/
theorem nullhomotopic_of_far {ψ : Circle → ℂ} (h1 : (ψ 1).im = 0)
    (c : C(Circle, ((⋃ _ : Unit, range (realDisc 9))ᶜ : Set (ℂ × ℂ))))
    (hc : (∀ z, (c z : ℂ × ℂ) = torus ψ (z, 1)) ∨ ∀ z, (c z : ℂ × ℂ) = torus ψ (1, z)) :
    c.Nullhomotopic := by
  refine nullhomotopic_of_real ?_ h1 c hc
  rintro - ⟨_, ⟨-, rfl⟩, s, rfl⟩
  exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

/-- A small circle about a point near the origin stays near the origin. -/
theorem norm_circleAbout_le {b r : ℝ} (h : |b| + |r| ≤ 3) (a : Circle) :
    ‖circleAbout b r a‖ ≤ 3 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, a.norm_coe, mul_one, Complex.norm_real, Complex.norm_real]
  exact h

/-- The two axes of `ℂ²`. -/
def axis : Fin 2 → ℂ → ℂ × ℂ := ![fun x => (x, 0), fun y => (0, y)]

/-- The Clifford torus misses the axes. -/
theorem torus_notMem_axis (j : Fin 2) (p : Circle × Circle) :
    torus (fun z => z) p ∉ ⋃ _ : Unit, range (axis j) := by
  rintro ⟨_, ⟨-, rfl⟩, x, hx⟩
  fin_cases j
  · exact Circle.coe_ne_zero p.2 (congrArg Prod.snd hx).symm
  · exact Circle.coe_ne_zero p.1 (congrArg Prod.fst hx).symm

/-- The first standard circle of the Clifford torus can be contracted off the first axis. -/
theorem nullhomotopic_of_axis_zero (c : C(Circle, ((⋃ _ : Unit, range (axis 0))ᶜ : Set (ℂ × ℂ))))
    (hc : ∀ z, (c z : ℂ × ℂ) = torus (fun z => z) (z, 1)) : c.Nullhomotopic := by
  have hm : ∀ x : ℂ, (x, 1) ∈ ((⋃ _ : Unit, range (axis 0))ᶜ : Set (ℂ × ℂ)) := by
    rintro x ⟨_, ⟨-, rfl⟩, y, hy⟩
    exact zero_ne_one (congrArg Prod.snd hy)
  exact ⟨⟨(0, 1), hm 0⟩, ⟨
    { toFun := fun q => ⟨((1 - (q.1 : ℝ) : ℂ) * (q.2 : ℂ), 1), hm _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (by simp [hc, torus])
      map_one_left := fun z => Subtype.ext (by simp) }⟩⟩

/-- The second standard circle of the Clifford torus can be contracted off the second axis. -/
theorem nullhomotopic_of_axis_one (c : C(Circle, ((⋃ _ : Unit, range (axis 1))ᶜ : Set (ℂ × ℂ))))
    (hc : ∀ z, (c z : ℂ × ℂ) = torus (fun z => z) (1, z)) : c.Nullhomotopic := by
  have hm : ∀ x : ℂ, (1, x) ∈ ((⋃ _ : Unit, range (axis 1))ᶜ : Set (ℂ × ℂ)) := by
    rintro x ⟨_, ⟨-, rfl⟩, y, hy⟩
    exact zero_ne_one (congrArg Prod.fst hy)
  exact ⟨⟨(1, 0), hm 0⟩, ⟨
    { toFun := fun q => ⟨(1, (1 - (q.1 : ℝ) : ℂ) * (q.2 : ℂ)), hm _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (by simp [hc, torus])
      map_one_left := fun z => Subtype.ext (by simp) }⟩⟩

/-- A closed curve in a space `Y` is not null-homotopic if a map from `Y` to the punctured plane
takes it to the unit circle. -/
theorem not_nullhomotopic_of_map {Y : Type*} [TopologicalSpace Y] (c : C(Circle, Y)) (g : Y → ℂ)
    (hg : Continuous g) (h0 : ∀ y, g y ≠ 0) (hc : ∀ z, g (c z) = z) : ¬ c.Nullhomotopic := by
  intro h
  let e : C(Metric.sphere (0 : ℂ) 1, Circle) := ⟨fun s => ⟨s.1, s.2⟩, by fun_prop⟩
  refine Brouwer.not_nullhomotopic_sphereToComplZero (E := ℂ) ?_
  have h1 := (h.comp_left e).comp_right (⟨fun y => ⟨g y, h0 y⟩, by fun_prop⟩ : C(Y, ({0}ᶜ : Set ℂ)))
  convert h1 using 1
  exact ContinuousMap.ext fun s => Subtype.ext (hc (e s)).symm

end Published3.DualTorusModel
