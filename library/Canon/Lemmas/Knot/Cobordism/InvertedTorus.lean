/-
A linked torus with its two orientations.
-/
import Canon.Lemmas.Knot.Cobordism.LinkedTorus
import Canon.Lemmas.Knot.CircleWinding
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A torus that cannot be inverted

The cylinders over the two components of a Hopf link get the torus that lies between the two
components at the height `1 / 2`, with one or with the other orientation.  An isotopy relative to
the ends keeps the winding numbers around the two cylinders, so that on the torus it induces a
map of the plane that differs from the identity by a periodic map.  The Jacobian of such a map
has mean value `1` and is not negative everywhere.

## Main results

* `Knot.InvertedTorus.integral_jacobian`: the mean value of the Jacobian.
* `Knot.InvertedTorus.not_isotopicB`: the two cobordisms are not isotopic.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Knot

namespace InvertedTorus

/-- The product of three-space and the line. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3) × ℝ


/-! ### The Jacobian of a periodic perturbation of the identity -/

/-- The integral over a period of the first partial derivative of a periodic function is zero. -/
theorem integral_fderiv_fst {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) {c : ℝ} (y : ℝ)
    (hper : a (c, y) = a (0, y)) : ∫ x in (0 : ℝ)..c, fderiv ℝ a (x, y) (1, 0) = 0 := by
  have hd : ∀ x, HasDerivAt (fun x => a (x, y)) (fderiv ℝ a (x, y) (1, 0)) x := fun x =>
    ((ha.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · rw [hper, sub_self]
  · exact ((ha.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
      |>.intervalIntegrable _ _

/-- The integral over a period square of the first partial derivative of a periodic function. -/
theorem integral_integral_fderiv_fst {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) {c : ℝ}
    (hper : ∀ y, a (c, y) = a (0, y)) :
    ∫ y in (0 : ℝ)..c, ∫ x in (0 : ℝ)..c, fderiv ℝ a (x, y) (1, 0) = 0 := by
  simp [fun y => integral_fderiv_fst ha y (hper y)]

/-- The integral over a period square of the second partial derivative of a periodic function. -/
theorem integral_integral_fderiv_snd {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) {c : ℝ}
    (hper : ∀ x, a (x, c) = a (x, 0)) :
    ∫ y in (0 : ℝ)..c, ∫ x in (0 : ℝ)..c, fderiv ℝ a (x, y) (0, 1) = 0 := by
  have hc : Continuous fun p : ℝ × ℝ => fderiv ℝ a (p.2, p.1) (0, 1) :=
    ((ha.continuous_fderiv (by simp)).comp
      (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
  · have hz : ∀ x : ℝ, ∫ y in (0 : ℝ)..c, fderiv ℝ a (x, y) (0, 1) = 0 := by
      intro x
      have hd : ∀ y, HasDerivAt (fun y => a (x, y)) (fderiv ℝ a (x, y) (0, 1)) y := fun y =>
        ((ha.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)]
      · rw [hper, sub_self]
      · exact ((ha.continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id)).clm_apply continuous_const
          |>.intervalIntegrable _ _
    simp [hz]
  · exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- The Jacobian of the map of the plane `(x, y) ↦ (x + a (x, y), y + b (x, y))` has the integral
`c * c` over a period square, when `a` and `b` have the period `c` in both variables. -/
theorem integral_jacobian {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) {c : ℝ}
    (ha₁ : ∀ y, a (c, y) = a (0, y)) (ha₂ : ∀ x, a (x, c) = a (x, 0))
    (hb₁ : ∀ y, b (c, y) = b (0, y)) (hb₂ : ∀ x, b (x, c) = b (x, 0)) :
    ∫ y in (0 : ℝ)..c, ∫ x in (0 : ℝ)..c,
      ((1 + fderiv ℝ a (x, y) (1, 0)) * (1 + fderiv ℝ b (x, y) (0, 1)) -
        fderiv ℝ a (x, y) (0, 1) * fderiv ℝ b (x, y) (1, 0)) = c * c := by
  set f₁ : ℝ × ℝ → ℝ := fun p => a p * fderiv ℝ b p (0, 1) with hf₁
  set f₂ : ℝ × ℝ → ℝ := fun p => a p * fderiv ℝ b p (1, 0) with hf₂
  have hb' : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (by norm_num)
  have hF₁ : ContDiff ℝ 1 f₁ := (ha.of_le (by norm_num)).mul (hb'.clm_apply contDiff_const)
  have hF₂ : ContDiff ℝ 1 f₂ := (ha.of_le (by norm_num)).mul (hb'.clm_apply contDiff_const)
  have ha' : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hdd : ∀ p v w, fderiv ℝ (fun q => a q * fderiv ℝ b q v) p w =
      a p * fderiv ℝ (fderiv ℝ b) p w v + fderiv ℝ a p w * fderiv ℝ b p v := by
    intro p v w
    have h1 := ((hb'.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt.clm_apply
      (hasFDerivAt_const v p)
    have h2 := ((ha'.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt.mul h1
    rw [show (fun q => a q * fderiv ℝ b q v) = a * fun q => fderiv ℝ b q v from rfl,
      HasFDerivAt.fderiv h2]
    simp
    ring
  have hsym : ∀ p v w, fderiv ℝ (fderiv ℝ b) p v w = fderiv ℝ (fderiv ℝ b) p w v := fun p =>
    (hb.contDiffAt.isSymmSndFDerivAt (by simp)).eq
  have key : ∀ p : ℝ × ℝ,
      (1 + fderiv ℝ a p (1, 0)) * (1 + fderiv ℝ b p (0, 1)) -
        fderiv ℝ a p (0, 1) * fderiv ℝ b p (1, 0) =
      1 + fderiv ℝ a p (1, 0) + fderiv ℝ b p (0, 1) +
        (fderiv ℝ f₁ p (1, 0) - fderiv ℝ f₂ p (0, 1)) := by
    intro p
    rw [hf₁, hf₂, hdd, hdd, hsym p (0, 1) (1, 0)]
    ring
  have hcont : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 1 f → ∀ v : ℝ × ℝ,
      Continuous fun p => fderiv ℝ f p v := fun hf v =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → ∀ y,
      IntervalIntegrable (fun x => g (x, y)) MeasureTheory.volume 0 c := fun hg y =>
    (hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hint' : ∀ {g : ℝ × ℝ → ℝ}, Continuous g →
      IntervalIntegrable (fun y => ∫ x in (0 : ℝ)..c, g (x, y)) MeasureTheory.volume 0 c :=
    fun {g} hg => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => g (x, y)) (hg.comp (continuous_snd.prodMk continuous_fst)) 0
        c).intervalIntegrable _ _
  have c₁ := hcont ha' (1, 0)
  have c₂ := hcont hb1 (0, 1)
  have c₃ := hcont hF₁ (1, 0)
  have c₄ := hcont hF₂ (0, 1)
  simp_rw [key]
  have inner : ∀ y, ∫ x in (0 : ℝ)..c, (1 + fderiv ℝ a (x, y) (1, 0) + fderiv ℝ b (x, y) (0, 1) +
      (fderiv ℝ f₁ (x, y) (1, 0) - fderiv ℝ f₂ (x, y) (0, 1))) =
      c + (∫ x in (0 : ℝ)..c, fderiv ℝ a (x, y) (1, 0)) +
        (∫ x in (0 : ℝ)..c, fderiv ℝ b (x, y) (0, 1)) +
        ((∫ x in (0 : ℝ)..c, fderiv ℝ f₁ (x, y) (1, 0)) -
          ∫ x in (0 : ℝ)..c, fderiv ℝ f₂ (x, y) (0, 1)) := by
    intro y
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_const.add (hint c₁ y)).add (hint c₂ y)) ((hint c₃ y).sub (hint c₄ y)),
      intervalIntegral.integral_add (intervalIntegrable_const.add (hint c₁ y)) (hint c₂ y),
      intervalIntegral.integral_add intervalIntegrable_const (hint c₁ y),
      intervalIntegral.integral_sub (hint c₃ y) (hint c₄ y), intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]
  have p₁ : ∀ y, f₁ (c, y) = f₁ (0, y) := fun y => by
    have hd : ∀ x, HasDerivAt (fun y => b (x, y)) (fderiv ℝ b (x, y) (0, 1)) y := fun x =>
      ((hb1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    simp only [hf₁]
    rw [ha₁, (hd c).unique ((hd 0).congr_of_eventuallyEq (.of_forall hb₁))]
  have p₂ : ∀ x, f₂ (x, c) = f₂ (x, 0) := fun x => by
    have hd : ∀ y, HasDerivAt (fun x => b (x, y)) (fderiv ℝ b (x, y) (1, 0)) x := fun y =>
      ((hb1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    simp only [hf₂]
    rw [ha₂, (hd c).unique ((hd 0).congr_of_eventuallyEq (.of_forall hb₂))]
  simp_rw [inner]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_const.add (hint' c₁)).add (hint' c₂)) ((hint' c₃).sub (hint' c₄)),
    intervalIntegral.integral_add (intervalIntegrable_const.add (hint' c₁)) (hint' c₂),
    intervalIntegral.integral_add intervalIntegrable_const (hint' c₁),
    intervalIntegral.integral_sub (hint' c₃) (hint' c₄), intervalIntegral.integral_const,
    integral_integral_fderiv_fst ha' ha₁, integral_integral_fderiv_snd hb1 hb₂,
    integral_integral_fderiv_fst hF₁ p₁, integral_integral_fderiv_snd hF₂ p₂]
  simp

/-! ### Angles of functions without zeros -/

/-- The form `v ↦ Im (conj (f p) * df v)`, a positive multiple of the differential of the angle
of `f`. -/
def angleForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℂ) (p : E) :
    E →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (conj (f p))).comp (fderiv ℝ f p))

/-- The value of the angle form. -/
theorem angleForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℂ)
    (p v : E) : angleForm f p v = (conj (f p) * fderiv ℝ f p v).im :=
  rfl

/-- A continuous angle of a smooth function without zeros is smooth, and its derivative is the
angle form divided by the square of the norm. -/
theorem contDiff_angle {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ q, f q ≠ 0)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hfF : ∀ q, f q = ‖f q‖ * Complex.exp (F q * Complex.I)) :
    ContDiff ℝ ∞ F ∧ ∀ q v, angleForm f q v = Complex.normSq (f q) * fderiv ℝ F q v := by
  have hloc : ∀ q₀, F =ᶠ[𝓝 q₀] fun q => F q₀ + (Complex.log (f q / f q₀)).im := by
    intro q₀
    filter_upwards [(hF.tendsto q₀).eventually
      (Metric.ball_mem_nhds (F q₀) Real.pi_pos)] with q hq
    obtain ⟨h1, h2⟩ := abs_lt.1 (Real.dist_eq (F q) (F q₀) ▸ Metric.mem_ball.1 hq)
    have e : f q / f q₀ =
        ((‖f q‖ / ‖f q₀‖ : ℝ) : ℂ) * Complex.exp ((F q - F q₀ : ℝ) * Complex.I) := by
      conv_lhs => rw [hfF q, hfF q₀]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      push_cast
      ring
    rw [e, Complex.log_im, Complex.exp_mul_I,
      Complex.arg_mul_cos_add_sin_mul_I (div_pos (norm_pos_iff.2 (h0 q)) (norm_pos_iff.2 (h0 q₀)))
        ⟨by linarith, by linarith⟩]
    ring
  have hone : ∀ q₀, f q₀ / f q₀ ∈ Complex.slitPlane := fun q₀ => by
    simp [h0 q₀]
  have hder : ∀ q₀, HasFDerivAt (fun q => F q₀ + (Complex.log (f q / f q₀)).im)
      (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (f q₀)⁻¹).comp (fderiv ℝ f q₀))) q₀ := by
    intro q₀
    have h1 : HasFDerivAt (fun q => f q / f q₀)
        ((f q₀)⁻¹ • fderiv ℝ f q₀) q₀ := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hf.differentiable (by simp)).differentiableAt (x := q₀)).hasFDerivAt.const_mul
          (f q₀)⁻¹
    have h2 := (Complex.hasStrictFDerivAt_log_real (hone q₀)).hasFDerivAt.comp q₀ h1
    have h3 := (Complex.imCLM.hasFDerivAt.comp q₀ h2).const_add (F q₀)
    refine h3.congr_fderiv ?_
    ext <;> simp [h0 q₀]
  refine ⟨contDiff_iff_contDiffAt.2 fun q₀ => ?_, fun q v => ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (hloc q₀)
    have h1 : ContDiffAt ℝ ∞ (fun q => f q / f q₀) q₀ := hf.contDiffAt.div_const _
    have h2 : ContDiffAt ℝ ∞ Complex.log (f q₀ / f q₀) :=
      (Complex.contDiffAt_log (hone q₀)).restrict_scalars ℝ
    exact (contDiffAt_const (c := F q₀)).add
      (ContDiffAt.comp (g := fun z => Complex.imCLM z) q₀ Complex.imCLM.contDiff.contDiffAt
        (ContDiffAt.comp (g := Complex.log) q₀ h2 h1))
  · rw [(hloc q).fderiv_eq, (hder q).fderiv, angleForm_apply]
    have : conj (f q) = (Complex.normSq (f q) : ℂ) * (f q)⁻¹ := by
      rw [Complex.normSq_eq_conj_mul_self, mul_assoc, mul_inv_cancel₀ (h0 q), mul_one]
    simp [this, mul_assoc]

/-- The pull-back of an angle form is the angle form of the composite. -/
theorem angleForm_comp {f : Space → ℂ} {P : ℝ × ℝ → Space} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (P q)) (hP : DifferentiableAt ℝ P q) (v : ℝ × ℝ) :
    angleForm f (P q) (fderiv ℝ P q v) = angleForm (f ∘ P) q v := by
  simp [angleForm_apply, fderiv_comp q hf hP]

/-- A continuous family of functions of the plane without zeros whose first member has the angle
`L`, and whose members are periodic, has continuous angles that jump as `L` does. -/
theorem exists_angle (f : ℝ × (ℝ × ℝ) → ℂ) (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ∀ q, f (0, q) = ‖f (0, q)‖ * Complex.exp (L q * Complex.I)) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧
      (∀ q, f (1 / 2, q) = ‖f (1 / 2, q)‖ * Complex.exp (F q * Complex.I)) ∧
      ∀ e, (∀ t q, f (t, q + e) = f (t, q)) → ∀ q, F (q + e) = F q + L e := by
  have hN : ∀ x, (‖f x‖ : ℂ)⁻¹ * f x ∈ Submonoid.unitSphere ℂ := fun x => by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 (h0 x)]
  have hNc : Continuous fun x => (‖f x‖ : ℂ)⁻¹ * f x :=
    ((Complex.continuous_ofReal.comp hf.norm).inv₀ fun x =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))).mul hf
  let N : C(ℝ × (ℝ × ℝ), Circle) := ⟨fun x => ⟨_, hN x⟩, hNc.subtype_mk hN⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective (N (0, 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts N (0, 0) s hs
  have hGf : ∀ x, f x = ‖f x‖ * Complex.exp (G x * Complex.I) := by
    intro x
    have h := congrArg (fun z : Circle => (z : ℂ)) (congrFun hG x)
    simp only [Function.comp_apply, Circle.coe_exp] at h
    rw [h]
    show f x = ‖f x‖ * ((‖f x‖ : ℂ)⁻¹ * f x)
    have hn : (‖f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  refine ⟨fun q => G (1 / 2, q), G.continuous.comp (continuous_const.prodMk continuous_id),
    fun q => hGf _, fun e he q => ?_⟩
  have huniq : ∀ x x' : ℝ × (ℝ × ℝ), f x = f x' → Circle.exp (G x) = Circle.exp (G x') :=
    fun x x' h => by
      rw [show Circle.exp (G x) = N x from congrFun hG x,
        show Circle.exp (G x') = N x' from congrFun hG x']
      apply Subtype.ext
      show (‖f x‖ : ℂ)⁻¹ * f x = (‖f x'‖ : ℂ)⁻¹ * f x'
      rw [h]
  obtain ⟨k, hk⟩ := Circle.exists_int_forall_eq_add
    (f := fun x : ℝ × (ℝ × ℝ) => G (x.1, x.2 + e)) (g := fun x => G x)
    (G.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    G.continuous fun x => huniq _ _ (he x.1 x.2)
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add
    (f := fun q : ℝ × ℝ => G (0, q)) (g := fun q => L q)
    (G.continuous.comp (continuous_const.prodMk continuous_id)) L.continuous fun q => by
      have h := hL q
      rw [hGf (0, q)] at h
      apply Subtype.ext
      simp only [Circle.coe_exp]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm] at h
      exact mul_left_cancel₀ (a := (‖f (0, q)‖ : ℂ))
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 (0, q)))) h
  have hk' : (k : ℝ) * (2 * Real.pi) = L e := by
    have h1 := hk (0, 0)
    simp only [zero_add] at h1
    have h2 := hm e
    have h3 := hm 0
    simp only [map_zero] at h3
    linarith
  have := hk (1 / 2, q)
  simp only at this ⊢
  linarith

/-! ### The link and the torus -/

/-- The circle of radius `5 / 3` of the plane `z = 0` with centre `(-4 / 3, 0, 0)`. -/
def curve₂ (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-4 / 3 + 5 / 3 * Real.cos s, 5 / 3 * Real.sin s, 0]

/-- The second circle is smooth. -/
theorem contDiff_curve₂ : ContDiff ℝ ∞ curve₂ := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [curve₂] <;> fun_prop

/-- The velocity of the second circle does not vanish. -/
theorem deriv_curve₂_ne_zero (s : ℝ) : deriv curve₂ s ≠ 0 := by
  intro h
  have hd : HasDerivAt curve₂ (deriv curve₂ s) s :=
    (contDiff_curve₂.differentiable (by simp)).differentiableAt.hasDerivAt
  have h0 : HasDerivAt (fun t => curve₂ t 0) 0 s := by
    have := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd
    simpa [h, Function.comp_def] using this
  have h1 : HasDerivAt (fun t => curve₂ t 1) 0 s := by
    have := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd
    simpa [h, Function.comp_def] using this
  have h0' : HasDerivAt (fun t => curve₂ t 0) (5 / 3 * -Real.sin s) s := by
    simpa [curve₂] using ((Real.hasDerivAt_cos s).const_mul (5 / 3 : ℝ)).const_add (-4 / 3 : ℝ)
  have h1' : HasDerivAt (fun t => curve₂ t 1) (5 / 3 * Real.cos s) s := by
    simpa [curve₂] using (Real.hasDerivAt_sin s).const_mul (5 / 3 : ℝ)
  have e0 := h0.unique h0'
  have e1 := h1.unique h1'
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- The two circles are disjoint. -/
theorem curve_ne_curve₂ (s t : ℝ) : LinkedTorus.curve s ≠ curve₂ t := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [LinkedTorus.curve, curve₂] at h0 h1 h2
  rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with a | a <;>
    rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with b | b <;> norm_num [a, b] at h0

/-- The Hopf link of the two circles. -/
def hopf : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff ![LinkedTorus.curve, curve₂]
    (Fin.forall_fin_two.2 ⟨LinkedTorus.contDiff_curve, contDiff_curve₂⟩)
    (Fin.forall_fin_two.2 ⟨LinkedTorus.periodic_curve, fun s => by simp [curve₂]⟩)
    (Fin.forall_fin_two.2 ⟨LinkedTorus.deriv_curve_ne_zero, deriv_curve₂_ne_zero⟩)
    (by
      intro i j s t h
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, LinkedTorus.curve_injective h⟩
      · exact absurd h (curve_ne_curve₂ s t)
      · exact absurd h.symm (curve_ne_curve₂ t s)
      · refine ⟨rfl, unknotCurve_injective ?_⟩
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
        simp [curve₂] at h0 h1
        simp [unknotCurve, h0, h1])

/-- The cylinder over the link. -/
abbrev cylinders : Set Space := (LinkCobordism.cylinder hopf).carrier

/-- The square of the norm of the space coordinates. -/
def sqNorm (p : Space) : ℝ := p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2

/-- A function whose zeros are on the cylinder over the first circle. -/
def Z (p : Space) : ℂ :=
  ((-6 * p.1 0 + 4 * (sqNorm p - 1) : ℝ) : ℂ) + ((10 * p.1 1 : ℝ) : ℂ) * Complex.I

/-- A function whose zeros are on the cylinder over the second circle. -/
def W (p : Space) : ℂ :=
  ((8 * p.1 0 + 3 * (sqNorm p - 1) : ℝ) : ℂ) + ((10 * p.1 2 : ℝ) : ℂ) * Complex.I

/-- The function `Z` is smooth. -/
theorem contDiff_Z : ContDiff ℝ ∞ Z := by
  have h₁ : ContDiff ℝ ∞ fun p : Space =>
      -6 * p.1 0 + 4 * (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 - 1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ fun p : Space => 10 * p.1 1 := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)

/-- The function `W` is smooth. -/
theorem contDiff_W : ContDiff ℝ ∞ W := by
  have h₁ : ContDiff ℝ ∞ fun p : Space =>
      8 * p.1 0 + 3 * (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 - 1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ fun p : Space => 10 * p.1 2 := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)

/-- The real and imaginary parts of `Z` and `W`. -/
theorem re_im (p : Space) :
    (Z p).re = -6 * p.1 0 + 4 * (sqNorm p - 1) ∧ (Z p).im = 10 * p.1 1 ∧
      (W p).re = 8 * p.1 0 + 3 * (sqNorm p - 1) ∧ (W p).im = 10 * p.1 2 := by
  simp only [Z, W, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The zeros of `Z` and of `W` are on the cylinder over the link. -/
theorem ne_zero_of_notMem {p : Space} (hp : p ∉ cylinders) : Z p ≠ 0 ∧ W p ≠ 0 := by
  constructor <;> intro h
  · have hr : (Z p).re = 0 := by rw [h]; rfl
    have hi : (Z p).im = 0 := by rw [h]; rfl
    rw [(re_im p).1, sqNorm] at hr
    rw [(re_im p).2.1] at hi
    have hw : LinkedTorus.windingMap p = 0 := by
      apply Complex.ext <;> simp [LinkedTorus.windingMap]
      · nlinarith
      · linarith
    obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 (LinkedTorus.mem_cylinder_of_windingMap_eq_zero hw)
    exact hp (Set.mem_iUnion.2 ⟨0, s, hs⟩)
  · have hr : (W p).re = 0 := by rw [h]; rfl
    have hi : (W p).im = 0 := by rw [h]; rfl
    rw [(re_im p).2.2.1, sqNorm] at hr
    rw [(re_im p).2.2.2] at hi
    have h3 : ((p.1 0 + 4 / 3) * (3 / 5)) ^ 2 + (p.1 1 * (3 / 5)) ^ 2 = 1 := by nlinarith
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective
      ⟨⟨(p.1 0 + 4 / 3) * (3 / 5), p.1 1 * (3 / 5)⟩, by
        simp [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_apply, ← sq, h3]⟩
    have hc : Real.cos θ = (p.1 0 + 4 / 3) * (3 / 5) := by
      simpa [Complex.exp_ofReal_mul_I_re] using congrArg (fun z : Circle => (z : ℂ).re) hθ
    have hs : Real.sin θ = p.1 1 * (3 / 5) := by
      simpa [Complex.exp_ofReal_mul_I_im] using congrArg (fun z : Circle => (z : ℂ).im) hθ
    refine hp (Set.mem_iUnion.2 ⟨1, θ, ?_⟩)
    show curve₂ θ = p.1
    ext i
    fin_cases i
    · simp [curve₂, hc]
      ring
    · simp [curve₂, hs]
      ring
    · simp [curve₂]
      linarith

/-- A point of the cylinder over the link is a zero of `Z` or of `W`. -/
theorem eq_zero_of_mem {p : Space} (hp : p ∈ cylinders) : Z p = 0 ∨ W p = 0 := by
  obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 hp
  fin_cases i
  · refine Or.inl ?_
    have h : LinkedTorus.curve s = p.1 := hs
    apply Complex.ext
    · rw [(re_im p).1, sqNorm, ← h]
      simp [LinkedTorus.curve]
      linear_combination (25 / 4 : ℝ) * Real.cos_sq_add_sin_sq s
    · rw [(re_im p).2.1, ← h]
      simp [LinkedTorus.curve]
  · refine Or.inr ?_
    have h : curve₂ s = p.1 := hs
    apply Complex.ext
    · rw [(re_im p).2.2.1, sqNorm, ← h]
      simp [curve₂]
      linear_combination (25 / 3 : ℝ) * Real.cos_sq_add_sin_sq s
    · rw [(re_im p).2.2.2, ← h]
      simp [curve₂]

/-- The denominator of the parametrization of the torus. -/
def den (q : ℝ × ℝ) : ℝ := 25 - 12 * (Real.cos q.1 + Real.cos q.2)

/-- The denominator is positive. -/
theorem den_pos (q : ℝ × ℝ) : 0 < den q := by
  unfold den
  linarith [Real.cos_le_one q.1, Real.cos_le_one q.2]

/-- The parametrization of the torus at the height `1 / 2`. -/
def param (q : ℝ × ℝ) : Space :=
  (!₂[(-9 * Real.cos q.1 + 16 * Real.cos q.2) / den q, 15 * Real.sin q.1 / den q,
      20 * Real.sin q.2 / den q], 1 / 2)

/-- The parametrization is smooth. -/
theorem contDiff_param : ContDiff ℝ ∞ param := by
  refine ContDiff.prodMk ((contDiff_piLp 2).2 fun i => ?_) contDiff_const
  have hD : ContDiff ℝ ∞ den := by unfold den; fun_prop
  have h := fun q => (den_pos q).ne'
  fin_cases i <;> simp <;> exact ContDiff.div (by fun_prop) hD h

/-- The parametrization has the period `2π` in both variables. -/
theorem param_eq_of_exp_eq {q q' : ℝ × ℝ} (h₁ : Circle.exp q.1 = Circle.exp q'.1)
    (h₂ : Circle.exp q.2 = Circle.exp q'.2) : param q = param q' := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 h₂
  simp [param, den, hk, hl, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The two functions on the torus. -/
theorem Z_W_at (q : ℝ × ℝ) (t : ℝ) :
    Z ((param q).1, t) = ((150 / den q : ℝ) : ℂ) * Complex.exp (q.1 * Complex.I) ∧
    W ((param q).1, t) = ((200 / den q : ℝ) : ℂ) * Complex.exp (q.2 * Complex.I) := by
  have h := (den_pos q).ne'
  have hs : sqNorm ((param q).1, t) = 50 / den q - 1 := by
    simp [sqNorm, param]
    field_simp
    unfold den
    linear_combination (225 : ℝ) * Real.cos_sq_add_sin_sq q.1 +
      (400 : ℝ) * Real.cos_sq_add_sin_sq q.2
  obtain ⟨e1, e2, e3, e4⟩ := re_im ((param q).1, t)
  constructor <;> apply Complex.ext <;>
    simp only [e1, e2, e3, e4, hs, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
    simp [param] <;> field_simp <;> (try unfold den) <;> ring

/-- Above and below the torus there are no points of the cylinder. -/
theorem notMem_cylinders (q : ℝ × ℝ) (t : ℝ) : ((param q).1, t) ∉ cylinders := by
  intro h
  have hp := den_pos q
  obtain ⟨hZ, hW⟩ := Z_W_at q t
  rcases eq_zero_of_mem h with h | h
  · rw [hZ, mul_eq_zero] at h
    rcases h with h | h
    · exact (div_pos (by norm_num) hp).ne' (Complex.ofReal_eq_zero.1 h)
    · exact Complex.exp_ne_zero _ h
  · rw [hW, mul_eq_zero] at h
    rcases h with h | h
    · exact (div_pos (by norm_num) hp).ne' (Complex.ofReal_eq_zero.1 h)
    · exact Complex.exp_ne_zero _ h

/-- A function with a positive multiple of `exp (θ * I)` as value has this value as the norm times
this exponential. -/
theorem eq_norm_mul {z : ℂ} {r θ : ℝ} (hr : 0 ≤ r) (h : z = r * Complex.exp (θ * Complex.I)) :
    z = ‖z‖ * Complex.exp (θ * Complex.I) := by
  conv_lhs => rw [h]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]

/-- The angles of `Z` and `W` on the torus. -/
theorem Z_W_norm (q : ℝ × ℝ) (t : ℝ) :
    Z ((param q).1, t) = ‖Z ((param q).1, t)‖ * Complex.exp (q.1 * Complex.I) ∧
    W ((param q).1, t) = ‖W ((param q).1, t)‖ * Complex.exp (q.2 * Complex.I) :=
  ⟨eq_norm_mul (div_pos (by norm_num) (den_pos q)).le (Z_W_at q t).1,
    eq_norm_mul (div_pos (by norm_num) (den_pos q)).le (Z_W_at q t).2⟩

/-- The pair of angle forms of `Z` and `W`, which orients the torus. -/
def angles (p : Space) : (Space →L[ℝ] ℝ) × (Space →L[ℝ] ℝ) := (angleForm Z p, angleForm W p)

/-- The angle forms on the image of a smooth map that misses the cylinders, in terms of angles of
this map. -/
theorem wedge_angles {P : ℝ × ℝ → Space} (hP : ContDiff ℝ ∞ P) (hC : ∀ q, P q ∉ cylinders)
    {F₁ F₂ : ℝ × ℝ → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (e₁ : ∀ q, Z (P q) = ‖Z (P q)‖ * Complex.exp (F₁ q * Complex.I))
    (e₂ : ∀ q, W (P q) = ‖W (P q)‖ * Complex.exp (F₂ q * Complex.I)) :
    ContDiff ℝ ∞ F₁ ∧ ContDiff ℝ ∞ F₂ ∧ ∀ q,
      wedge (angles (P q)) (fderiv ℝ P q (1, 0)) (fderiv ℝ P q (0, 1)) =
        Complex.normSq (Z (P q)) * Complex.normSq (W (P q)) *
          (fderiv ℝ F₁ q (1, 0) * fderiv ℝ F₂ q (0, 1) -
            fderiv ℝ F₁ q (0, 1) * fderiv ℝ F₂ q (1, 0)) := by
  obtain ⟨hF₁, d₁⟩ := contDiff_angle (contDiff_Z.comp hP)
    (fun q => (ne_zero_of_notMem (hC q)).1) h₁ e₁
  obtain ⟨hF₂, d₂⟩ := contDiff_angle (contDiff_W.comp hP)
    (fun q => (ne_zero_of_notMem (hC q)).2) h₂ e₂
  refine ⟨hF₁, hF₂, fun q => ?_⟩
  have hd := (hP.differentiable (by simp)).differentiableAt (x := q)
  have hdZ := (contDiff_Z.differentiable (by simp)).differentiableAt (x := P q)
  have hdW := (contDiff_W.differentiable (by simp)).differentiableAt (x := P q)
  simp only [wedge, angles, angleForm_comp hdZ hd, angleForm_comp hdW hd, d₁, d₂,
    Function.comp_apply]
  ring

/-- The angle forms are positive on the parametrization of the torus. -/
theorem wedge_param_pos (q : ℝ × ℝ) :
    0 < wedge (angles (param q)) (fderiv ℝ param q (1, 0)) (fderiv ℝ param q (0, 1)) := by
  have hC : ∀ q, param q ∉ cylinders := fun q => notMem_cylinders q (1 / 2)
  rw [(wedge_angles contDiff_param hC continuous_fst continuous_snd
    (fun q => (Z_W_norm q (1 / 2)).1) (fun q => (Z_W_norm q (1 / 2)).2)).2.2 q]
  simp [fderiv_fst, fderiv_snd, Complex.normSq_pos,
    (ne_zero_of_notMem (hC q)).1, (ne_zero_of_notMem (hC q)).2]

/-- A square of parameters of side less than `2π`. -/
def box (q₀ : ℝ × ℝ) : Set (ℝ × ℝ) := Metric.ball q₀ Real.pi

/-- The parametrization is a positive chart of the torus on a small square. -/
theorem isPositiveChart_param (q₀ : ℝ × ℝ) :
    IsPositiveChart (Set.range param) angles (box q₀) param := by
  have hexp : ∀ q, ∀ q' : ℝ × ℝ, param q = param q' →
      Circle.exp q.1 = Circle.exp q'.1 ∧ Circle.exp q.2 = Circle.exp q'.2 := by
    intro q q' h
    have h' : (param q).1 = (param q').1 := congrArg Prod.fst h
    obtain ⟨a, b⟩ := Z_W_norm q (1 / 2)
    obtain ⟨a', b'⟩ := Z_W_norm q' (1 / 2)
    obtain ⟨nz, nw⟩ := ne_zero_of_notMem (notMem_cylinders q (1 / 2))
    rw [← h'] at a' b'
    constructor <;> apply Subtype.ext <;> simp only [Circle.coe_exp]
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 nz)) (a.symm.trans a')
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 nw)) (b.symm.trans b')
  refine ⟨Metric.isOpen_ball, contDiff_param.contDiffOn, fun q hq q' hq' h => ?_,
    fun V' _ hV' => ?_, fun q _ => wedge_param_pos q⟩
  · obtain ⟨h1, h2⟩ := hexp q q' h
    have small : ∀ x y : ℝ, Circle.exp x = Circle.exp y → dist x y < 2 * Real.pi → x = y := by
      intro x y he hd
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
      rw [Real.dist_eq, hk, add_sub_cancel_left, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hd
      have hk0 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk0)
      simp [hk, this]
    have hd : dist q q' < 2 * Real.pi :=
      (dist_triangle_right q q' q₀).trans_lt
        (by linarith [Metric.mem_ball.1 hq, Metric.mem_ball.1 hq'])
    exact Prod.ext (small _ _ h1 ((le_max_left _ _).trans_lt hd))
      (small _ _ h2 ((le_max_right _ _).trans_lt hd))
  · set e : ℝ × ℝ → ℂ × ℂ := fun q =>
      (Complex.exp (q.1 * Complex.I), Complex.exp (q.2 * Complex.I))
    set O : Set (Circle × Circle) := (Prod.map Circle.exp Circle.exp) '' V'
    have hO : IsOpen O :=
      (IsOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap
        isLocalHomeomorph_circleExp.isOpenMap) V' hV'
    obtain ⟨O', hO', hOO'⟩ := (Topology.IsInducing.subtypeVal.prodMap
      Topology.IsInducing.subtypeVal).isOpen_iff.1 hO
    set g : Space → ℂ × ℂ := fun p => ((‖Z p‖ : ℂ)⁻¹ * Z p, (‖W p‖ : ℂ)⁻¹ * W p)
    set A : Set Space := {p | Z p ≠ 0 ∧ W p ≠ 0}
    have hA : IsOpen A :=
      (isOpen_ne_fun contDiff_Z.continuous continuous_const).inter
        (isOpen_ne_fun contDiff_W.continuous continuous_const)
    have hg : ContinuousOn g A :=
      ((((Complex.continuous_ofReal.comp contDiff_Z.continuous.norm).continuousOn).inv₀
        fun p hp => by simp [hp.1]).mul contDiff_Z.continuous.continuousOn).prodMk
      ((((Complex.continuous_ofReal.comp contDiff_W.continuous.norm).continuousOn).inv₀
        fun p hp => by simp [hp.2]).mul contDiff_W.continuous.continuousOn)
    have hgq : ∀ q, param q ∈ A ∧
        g (param q) = Prod.map (↑) (↑) (Circle.exp q.1, Circle.exp q.2) := by
      intro q
      obtain ⟨nz, nw⟩ := ne_zero_of_notMem (notMem_cylinders q (1 / 2))
      obtain ⟨a, b⟩ := Z_W_norm q (1 / 2)
      refine ⟨⟨nz, nw⟩, Prod.ext ?_ ?_⟩ <;> simp only [g]
      · exact (eq_inv_mul_iff_mul_eq₀ (by simpa using nz)).2 a.symm |>.symm
      · exact (eq_inv_mul_iff_mul_eq₀ (by simpa using nw)).2 b.symm |>.symm
    refine ⟨A ∩ g ⁻¹' O', hg.isOpen_inter_preimage hA hO', Set.ext fun p => ⟨?_, ?_⟩⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨q, rfl⟩, (hgq q).1, ?_⟩
      rw [Set.mem_preimage, (hgq q).2]
      have : (Circle.exp q.1, Circle.exp q.2) ∈ O := ⟨q, hq, rfl⟩
      rwa [← hOO'] at this
    · rintro ⟨⟨q, rfl⟩, -, hp⟩
      rw [Set.mem_preimage, (hgq q).2] at hp
      have : (Circle.exp q.1, Circle.exp q.2) ∈ O := by rw [← hOO']; exact hp
      obtain ⟨v, hv, hve⟩ := this
      exact ⟨v, hv, param_eq_of_exp_eq (congrArg Prod.fst hve) (congrArg Prod.snd hve)⟩

/-- The torus has the height `1 / 2`. -/
theorem snd_of_mem {p : Space} (hp : p ∈ Set.range param) : p.2 = 1 / 2 := by
  obtain ⟨q, rfl⟩ := hp
  rfl

/-- The torus is compact. -/
theorem isCompact_range_param : IsCompact (Set.range param) := by
  have : Set.range param = param '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨q, rfl⟩
    obtain ⟨a, ha, ha'⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos q.1
    obtain ⟨b, hb, hb'⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos q.2
    exact ⟨(a, b), ⟨Set.Ico_subset_Icc_self ha, Set.Ico_subset_Icc_self hb⟩,
      param_eq_of_exp_eq ha'.symm hb'.symm⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image contDiff_param.continuous

/-- The torus with a pair of forms for which every point lies in a positive chart. -/
def torus (c : Space → (Space →L[ℝ] ℝ) × (Space →L[ℝ] ℝ))
    (hc : ∀ p ∈ Set.range param, ∃ V φ, IsPositiveChart (Set.range param) c V φ ∧ p ∈ φ '' V) :
    LinkCobordism (unlink 0) (unlink 0) where
  carrier := Set.range param
  coframe := c
  exists_chart' := hc
  isCompact' := isCompact_range_param.inter_right
    ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_const))
  bottom' := ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => ⟨fun hx => by
      have h : t = 1 / 2 := snd_of_mem hx
      linarith, fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩
  top' := ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => ⟨fun hx => by
      have h : t = 1 / 2 := snd_of_mem hx
      linarith, fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩

/-- The torus oriented by the angles `(θ, φ)`. -/
def posTorus : LinkCobordism (unlink 0) (unlink 0) :=
  torus angles fun _ ⟨q, hq⟩ =>
    ⟨_, param, isPositiveChart_param q, q, Metric.mem_ball_self Real.pi_pos, hq⟩

/-- The torus oriented by the angles `(φ, θ)`. -/
def negTorus : LinkCobordism (unlink 0) (unlink 0) :=
  torus (fun p => (angles p).swap) fun _ ⟨q, hq⟩ =>
    ⟨_, _, (isPositiveChart_param q).comp_swap (c' := fun p => (angles p).swap) (fun r _ => by
        have := wedge_param_pos r
        simp only [wedge, Prod.fst_swap, Prod.snd_swap] at this ⊢
        linarith),
      q.swap, by simp [Metric.mem_ball_self Real.pi_pos, box], by simpa using hq⟩

/-- The cylinder over the link is closed. -/
theorem isClosed_cylinders : IsClosed cylinders :=
  hopf.isCompact_carrier.isClosed.preimage continuous_fst

/-- The torus misses the cylinder over the link. -/
theorem disjoint_cylinders : Disjoint cylinders (Set.range param) :=
  Set.disjoint_right.2 fun _ ⟨q, hq⟩ => hq ▸ notMem_cylinders q (1 / 2)

/-- The cylinders with the torus. -/
def pos : LinkCobordism hopf hopf :=
  (LinkCobordism.cylinder hopf).addClosed posTorus isClosed_cylinders disjoint_cylinders

/-- The cylinders with the torus of the other orientation. -/
def neg : LinkCobordism hopf hopf :=
  (LinkCobordism.cylinder hopf).addClosed negTorus isClosed_cylinders disjoint_cylinders

/-- The two cobordisms have the same carrier. -/
theorem carrier_eq : pos.carrier = neg.carrier := rfl

/-- A homeomorphism that maps the cylinders with the torus onto themselves and fixes the bottom
maps the cylinders into themselves. -/
theorem mapsTo_cylinders (h : Space ≃ₜ Space) (hfix : ∀ p : Space, p.2 ≤ 0 → h p = p)
    (him : h '' (cylinders ∪ Set.range param) = cylinders ∪ Set.range param) :
    h '' cylinders ⊆ cylinders := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra hxC
  obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 hx
  set S : Set Space := (fun r : ℝ × ℝ => (hopf i r.1, r.2)) '' Set.univ
  have hS : IsPreconnected S :=
    isPreconnected_univ.image _ (hopf.contDiff_cylinderMap i).continuous.continuousOn
  have hSC : S ⊆ cylinders := by
    rintro _ ⟨r, -, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, r.1, rfl⟩
  have hsub : h '' S ⊆ cylinders ∪ Set.range param :=
    (Set.image_mono (hSC.trans Set.subset_union_left)).trans him.le
  have hb : (hopf i 0, (-1 : ℝ)) ∈ h '' S :=
    ⟨_, ⟨(0, -1), trivial, rfl⟩, hfix _ (by norm_num)⟩
  have hxS : h x ∈ h '' S := ⟨x, ⟨(s, x.2), trivial, Prod.ext hs rfl⟩, rfl⟩
  obtain ⟨y, -, hyC, hyT⟩ := isPreconnected_closed_iff.1 (hS.image h h.continuous.continuousOn)
    cylinders (Set.range param) isClosed_cylinders isCompact_range_param.isClosed hsub
    ⟨_, hb, Set.mem_iUnion.2 ⟨i, 0, rfl⟩⟩ ⟨h x, hxS, (hsub hxS).resolve_left hxC⟩
  exact Set.disjoint_left.1 disjoint_cylinders hyC hyT

/-- **The linked torus cannot be inverted**: no isotopy relative to the ends carries the
cylinders with the torus to the same surface with the other orientation of the torus. -/
theorem not_isotopicB : ¬ pos.IsotopicB neg := by
  rintro ⟨ψ, hψ, -, hfix, him, hch⟩
  set g := (ψ 1).toHomeomorph with hg
  have himg : g '' (cylinders ∪ Set.range param) = cylinders ∪ Set.range param := him
  have hgs : ∀ p : Space, p.2 ≤ 0 → g.symm p = p := fun p hp => by
    rw [Homeomorph.symm_apply_eq]
    exact (hfix 1 p (Or.inl hp)).symm
  have hback : g.symm '' cylinders ⊆ cylinders := by
    refine mapsTo_cylinders g.symm hgs ?_
    conv_lhs => rw [← himg]
    rw [Set.image_image]
    simp
  have hout : ∀ p, p ∉ cylinders → g p ∉ cylinders := fun p hp h =>
    hp (by simpa using hback ⟨_, h, rfl⟩)
  -- the angles of the moved torus
  set Γ : ℝ × (ℝ × ℝ) → Space := fun w => g ((param w.2).1, w.1) with hΓ
  have hΓc : Continuous Γ := g.continuous.comp
    ((continuous_fst.comp (contDiff_param.continuous.comp continuous_snd)).prodMk continuous_fst)
  have hΓC : ∀ w, Γ w ∉ cylinders := fun w => hout _ (notMem_cylinders w.2 w.1)
  have hΓ0 : ∀ q, Γ (0, q) = ((param q).1, 0) := fun q => hfix 1 _ (Or.inl le_rfl)
  obtain ⟨F₁, hF₁, eF₁, pF₁⟩ := exists_angle (fun w => Z (Γ w))
    (contDiff_Z.continuous.comp hΓc) (fun w => (ne_zero_of_notMem (hΓC w)).1)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun q => by simpa [hΓ0] using (Z_W_norm q 0).1)
  obtain ⟨F₂, hF₂, eF₂, pF₂⟩ := exists_angle (fun w => W (Γ w))
    (contDiff_W.continuous.comp hΓc) (fun w => (ne_zero_of_notMem (hΓC w)).2)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun q => by simpa [hΓ0] using (Z_W_norm q 0).2)
  -- the moved torus
  set P : ℝ × ℝ → Space := fun q => ψ 1 (param q) with hP'
  have hP : ContDiff ℝ ∞ P :=
    (hψ.comp (contDiff_const.prodMk contDiff_param))
  have hPC : ∀ q, P q ∉ cylinders := fun q => hΓC (1 / 2, q)
  obtain ⟨sF₁, sF₂, hw⟩ := wedge_angles hP hPC hF₁ hF₂ eF₁ eF₂
  have hneg : ∀ q, fderiv ℝ F₁ q (1, 0) * fderiv ℝ F₂ q (0, 1) -
      fderiv ℝ F₁ q (0, 1) * fderiv ℝ F₂ q (1, 0) < 0 := by
    intro q
    have hchart : IsPositiveChart pos.carrier pos.coframe (box q) param :=
      (isPositiveChart_param q).of_inter_eq (U₀ := cylindersᶜ) isClosed_cylinders.isOpen_compl
        (Set.ext fun p => ⟨fun h => ⟨Or.inr h.1, h.2⟩,
          fun h => ⟨h.1.resolve_left h.2, h.2⟩⟩)
        (fun r _ => notMem_cylinders r (1 / 2)) fun r _ => if_pos ⟨r, rfl⟩
    have hpos := (hch _ _ hchart).2.2.2.2 q (Metric.mem_ball_self Real.pi_pos)
    have hPT : P q ∈ Set.range param :=
      ((himg.le ⟨param q, Or.inr ⟨q, rfl⟩, rfl⟩ : P q ∈ cylinders ∪ _)).resolve_left (hPC q)
    have hco : neg.coframe (P q) = (angles (P q)).swap := if_pos hPT
    change 0 < wedge (neg.coframe (P q)) (fderiv ℝ P q (1, 0)) (fderiv ℝ P q (0, 1)) at hpos
    rw [hco] at hpos
    have h := hw q
    simp only [wedge, Prod.fst_swap, Prod.snd_swap] at h hpos
    have hn : 0 < Complex.normSq (Z (P q)) * Complex.normSq (W (P q)) :=
      mul_pos (Complex.normSq_pos.2 (ne_zero_of_notMem (hPC q)).1)
        (Complex.normSq_pos.2 (ne_zero_of_notMem (hPC q)).2)
    nlinarith
  -- periodicity
  set c : ℝ := 2 * Real.pi
  have hper : ∀ e : ℝ × ℝ, Circle.exp e.1 = 1 → Circle.exp e.2 = 1 →
      (∀ q, F₁ (q + e) = F₁ q + e.1) ∧ ∀ q, F₂ (q + e) = F₂ q + e.2 := by
    intro e h1 h2
    have : ∀ t q, Γ (t, q + e) = Γ (t, q) := fun t q => by
      simp only [hΓ]
      rw [param_eq_of_exp_eq (q := q + e) (q' := q) (by simp [Circle.exp_add, h1])
        (by simp [Circle.exp_add, h2])]
    exact ⟨pF₁ e fun t q => by simp [this], pF₂ e fun t q => by simp [this]⟩
  obtain ⟨p₁, p₂⟩ := hper (c, 0) (by simp [c, Circle.exp_two_pi]) (by simp)
  obtain ⟨r₁, r₂⟩ := hper (0, c) (by simp) (by simp [c, Circle.exp_two_pi])
  set a : ℝ × ℝ → ℝ := fun q => F₁ q - q.1
  set b : ℝ × ℝ → ℝ := fun q => F₂ q - q.2
  have hj := integral_jacobian (a := a) (b := b) (c := c)
    ((sF₁.sub contDiff_fst).of_le (WithTop.coe_le_coe.2 le_top))
    ((sF₂.sub contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top))
    (fun y => by have := p₁ (0, y); simp [a] at this ⊢; linarith)
    (fun x => by have := r₁ (x, 0); simp [a] at this ⊢; linarith)
    (fun y => by have := p₂ (0, y); simp [b] at this ⊢; linarith)
    (fun x => by have := r₂ (x, 0); simp [b] at this ⊢; linarith)
  have hd₁ : ∀ q, fderiv ℝ a q = fderiv ℝ F₁ q - ContinuousLinearMap.fst ℝ ℝ ℝ := fun q =>
    (((sF₁.differentiable (by simp)).differentiableAt).hasFDerivAt.sub hasFDerivAt_fst).fderiv
  have hd₂ : ∀ q, fderiv ℝ b q = fderiv ℝ F₂ q - ContinuousLinearMap.snd ℝ ℝ ℝ := fun q =>
    (((sF₂.differentiable (by simp)).differentiableAt).hasFDerivAt.sub hasFDerivAt_snd).fderiv
  simp [hd₁, hd₂] at hj
  have hle : ∫ y in (0 : ℝ)..c, ∫ x in (0 : ℝ)..c,
      (fderiv ℝ F₁ (x, y) (1, 0) * fderiv ℝ F₂ (x, y) (0, 1) -
        fderiv ℝ F₁ (x, y) (0, 1) * fderiv ℝ F₂ (x, y) (1, 0)) ≤ 0 := by
    have hc : (0 : ℝ) ≤ c := Real.two_pi_pos.le
    have key : ∀ f : ℝ → ℝ, (∀ x, f x ≤ 0) → ∫ x in (0 : ℝ)..c, f x ≤ 0 := fun f hf => by
      have := intervalIntegral.integral_nonneg_of_forall (μ := MeasureTheory.volume) hc
        (f := fun x => -f x) fun x => by linarith [hf x]
      rw [intervalIntegral.integral_neg] at this
      linarith
    exact key _ fun y => key _ fun x => (hneg (x, y)).le
  have hc2 : 0 < c * c := mul_pos Real.two_pi_pos Real.two_pi_pos
  linarith

end InvertedTorus

end Knot

end
