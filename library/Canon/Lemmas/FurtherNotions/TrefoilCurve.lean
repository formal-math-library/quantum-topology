/-
The curve of the trefoil knot as a spectral curve.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Curve
import Canon.Lemmas.FurtherTheory.RamifiedRoot.DoublePole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The curve `ℓ m⁶ = -1` of the trefoil knot

The factor `ℓ m⁶ + 1` of the A-polynomial of the trefoil knot defines a sphere with the coordinate
`m²`.  On it `u = log m` is not ramified, so that the stable forms of the topological recursion are
zero, and the Bergman kernel has elementary integrals in the coordinate `u`.

## Main definitions

* `FurtherNotions.TrefoilCurve.curve`: the spectral curve.
* `FurtherNotions.TrefoilCurve.path`: the path on which `u` runs through an interval of real numbers.

## Main results

* `FurtherNotions.TrefoilCurve.form_eq_zero`: the stable forms of a curve without ramification are zero.
* `FurtherNotions.TrefoilCurve.integral_diagonal`, `FurtherNotions.TrefoilCurve.integral_disjoint`:
  integrals of the Bergman kernel.
* `FurtherNotions.TrefoilCurve.tendsto_diagonal_factor`: the inverse of the prime form.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold Real

namespace FurtherNotions.TrefoilCurve

open Canon.Models.RiemannSphereOnePoint FurtherTheory FurtherTheory.SphereForms
open ArctanCurve (noCycles comp_extChartAt_infty)

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The function `m²`, the coordinate. -/
def x (p : OnePoint ℂ) : ℂ := p.elim 0 id

/-- The function `ℓ = -1 / m⁶`. -/
def ℓ (p : OnePoint ℂ) : ℂ := p.elim 0 fun z => -(z ^ 3)⁻¹

/-- The inversion of the sphere inverts `m²`. -/
theorem x_sphereInv (p : OnePoint ℂ) : x (sphereInv p) = (x p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty => simp [x]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [x]
    · rw [sphereInv_coe_of_ne hz]
      rfl

/-- It inverts `ℓ`. -/
theorem ℓ_sphereInv (p : OnePoint ℂ) : ℓ (sphereInv p) = (ℓ p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty => simp [ℓ]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [ℓ]
    · rw [sphereInv_coe_of_ne hz]
      show -((z⁻¹) ^ 3)⁻¹ = (-(z ^ 3)⁻¹)⁻¹
      rw [inv_pow, inv_neg]

/-- The functions are meromorphic. -/
theorem meromorphic (p : OnePoint ℂ) :
    MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  have h1 : ∀ a, MeromorphicAt (fun z : ℂ => x z) a := fun a => MeromorphicAt.id a
  have h2 : ∀ a, MeromorphicAt (fun z : ℂ => ℓ z) a := fun a => by
    show MeromorphicAt (fun z : ℂ => -(z ^ 3)⁻¹) a
    fun_prop
  induction p using OnePoint.rec with
  | infty =>
    rw [comp_extChartAt_infty x_sphereInv, comp_extChartAt_infty ℓ_sphereInv]
    exact ⟨(h1 _).inv, (h2 _).inv⟩
  | coe a => exact ⟨h1 _, h2 _⟩

/-- The function `m²` takes no value twice in the plane. -/
theorem exists_finite_injOn :
    ∃ s : Set (OnePoint ℂ), s.Finite ∧ InjOn (fun p => (x p, ℓ p)) sᶜ := by
  refine ⟨_, finite_singleton OnePoint.infty, fun p hp q hq h => ?_⟩
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z =>
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe w => exact congrArg _ (congrArg Prod.fst h)

/-- The differential of `u` in the plane. -/
theorem dlog_x (z : ℂ) : dlog x z = z⁻¹ := by
  rw [dlog, SphereForms.extChartAt_coe]
  show logDeriv (fun z : ℂ => z) z = z⁻¹
  simp [logDeriv_apply]

/-- The differential of `u` has no zeros. -/
theorem not_pos (p : OnePoint ℂ) :
    ¬0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / 2) p) (extChartAt 𝓘(ℂ) p p) := by
  have key : ∀ (f : ℂ → ℂ) (a k : ℂ), k ≠ 0 → (∀ z, z ≠ 0 → f z = k * z⁻¹) →
      ¬0 < meromorphicOrderAt f a := fun f a k hk hf h => by
    have h1 := (tendsto_zero_of_meromorphicOrderAt_pos h).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := a) (s := {a}ᶜ)))
    have h2 : ∀ᶠ z in 𝓝[≠] a, f z * id z = k := by
      have h3 : ∀ᶠ z in 𝓝[≠] a, z ≠ 0 := by
        rcases eq_or_ne a 0 with rfl | ha
        · exact self_mem_nhdsWithin
        · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds ha)
      filter_upwards [h3] with z hz
      rw [hf z hz, id, inv_mul_cancel_right₀ hz]
    rw [zero_mul] at h1
    exact hk (tendsto_nhds_unique (tendsto_const_nhds.congr' (h2.mono fun z hz => hz.symm)) h1)
  induction p using OnePoint.rec with
  | infty =>
    refine key _ _ (-1 / 2) (by norm_num) fun z hz => ?_
    rw [chartCoeff_infty _ hz, dlog_x, inv_inv]
    field_simp
  | coe a =>
    refine key _ _ (1 / 2) (by norm_num) fun z _ => ?_
    rw [chartCoeff_coe, dlog_x]
    ring

/-- The spectral curve of `u = log m` and `v = log ℓ` for `ℓ = -1 / m⁶`. -/
def curve : SpectralCurve x ℓ noCycles noCycles where
  meromorphic := meromorphic
  exists_finite_injOn := exists_finite_injOn
  exists_irreducible := exists_irreducible (fun p => (meromorphic p).1) fun p => (meromorphic p).2
  exists_regular := ⟨(1 : ℂ), by
    rw [SphereForms.extChartAt_coe]
    show AnalyticAt ℂ (fun z : ℂ => -(z ^ 3)⁻¹) 1
    fun_prop (disch := simp), by simp [ℓ]⟩
  isMarking := Sphere.isMarking _ _
  bergman := bergman
  isNormalised := SphereForms.isNormalised _
  ramification := ∅
  mem_ramification p := iff_of_false (Finset.notMem_empty p) (not_pos p)
  conj _ := id
  isDeckInvolution_conj a h := absurd h (Finset.notMem_empty a)
  regular a h := absurd h (Finset.notMem_empty a)
  deriv_ne_zero a h := absurd h (Finset.notMem_empty a)

/-- Without ramification points the stable forms are zero. -/
theorem form_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}
    {S : SpectralCurve x ℓ A B} (hS : S.ramification = ∅) {h n : ℕ} (hn : n = 0 ∨ 2 < 2 * h + n)
    (p : Fin n → X) : S.form h n p = 0 := by
  unfold SpectralCurve.form
  split
  · rfl
  · omega
  · omega
  · simp [hS]

/-- The path on which `u` runs from `a` to `b`. -/
def path (a b t : ℝ) : OnePoint ℂ := ((Real.exp (2 * (a + t * (b - a))) : ℝ) : ℂ)

/-- The branch of `v` on it. -/
def branch (a b t : ℝ) : ℂ := π * Complex.I - 6 * (a + t * (b - a) : ℝ)

/-- It is one. -/
theorem exp_branch (a b t : ℝ) : Complex.exp (branch a b t) = ℓ (path a b t) := by
  show _ = -((((Real.exp (2 * (a + t * (b - a))) : ℝ) : ℂ)) ^ 3)⁻¹
  rw [branch, Complex.exp_sub, Complex.exp_pi_mul_I, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
    Complex.ofReal_exp, neg_div, one_div]
  congr 3
  push_cast
  ring

/-- The inversion maps it to the path with the opposite values. -/
theorem sphereInv_comp_path (a b : ℝ) : sphereInv ∘ path a b = path (-a) (-b) := funext fun t => by
  have h : ((Real.exp (2 * (a + t * (b - a))) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  rw [Function.comp_apply, path, sphereInv_coe_of_ne h, path, ← Complex.ofReal_inv, ← Real.exp_neg]
  congr 4
  ring

/-- The derivative of the coordinate along the path. -/
theorem hasDerivAt_exp (a b t : ℝ) : HasDerivAt (fun t => Real.exp (2 * (a + t * (b - a))))
    (2 * (b - a) * Real.exp (2 * (a + t * (b - a)))) t := by
  refine (((((hasDerivAt_id t).mul_const (b - a)).const_add a).const_mul 2).exp).congr_deriv ?_
  simp only [id]
  ring

/-- The velocity of the path. -/
theorem velocity_path (a b t : ℝ) : velocity (path a b) t =
    (2 * (b - a) * Real.exp (2 * (a + t * (b - a))) : ℝ) := by
  have h : extChartAt 𝓘(ℂ) (path a b t) ∘ path a b =
      fun t : ℝ => ((Real.exp (2 * (a + t * (b - a))) : ℝ) : ℂ) := funext fun r => chartZero_coe _
  rw [velocity, h, (hasDerivAt_exp a b t).ofReal_comp.deriv]

/-- The differential of `u` along the path. -/
theorem du_path (a b t : ℝ) : curve.du (path a b t) * velocity (path a b) t = (b - a : ℝ) := by
  rw [velocity_path]
  show dlog x _ / 2 * _ = _
  rw [path, dlog_x]
  have h : ((Real.exp (2 * (a + t * (b - a))) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  generalize Real.exp (2 * (a + t * (b - a))) = r at h ⊢
  push_cast
  field_simp

/-- The Bergman kernel on two such paths. -/
theorem bergman_path (a b c d s t : ℝ) :
    curve.bergman (path a b s) (path c d t) * velocity (path c d) t * velocity (path a b) s =
      (2 * (b - a) * Real.exp (2 * (a + s * (b - a))) *
        (2 * (d - c) * Real.exp (2 * (c + t * (d - c)))) /
          (Real.exp (2 * (a + s * (b - a))) - Real.exp (2 * (c + t * (d - c)))) ^ 2 : ℝ) := by
  rw [velocity_path, velocity_path]
  show 1 / (((Real.exp (2 * (a + s * (b - a))) : ℝ) : ℂ) -
    ((Real.exp (2 * (c + t * (d - c))) : ℝ) : ℂ)) ^ 2 * _ * _ = _
  push_cast
  ring

/-- A difference of squares of exponentials. -/
theorem exp_sub_exp (a b : ℝ) : Real.exp (2 * b) - Real.exp (2 * a) =
    2 * (Real.exp a * Real.exp b) * Real.sinh (b - a) := by
  have h : ∀ c, Real.exp (2 * c) = Real.exp c * Real.exp c := fun c => by
    rw [← Real.exp_add, two_mul]
  have h1 := (Real.exp_pos a).ne'
  have h2 := (Real.exp_pos b).ne'
  rw [Real.sinh_eq, neg_sub, Real.exp_sub, Real.exp_sub, h, h]
  field_simp

/-- In the coordinate `u` it is `du du' / sinh² (u - u')`. -/
theorem bergman_path_eq_sinh (a b c d s t : ℝ) :
    curve.bergman (path a b s) (path c d t) * velocity (path c d) t * velocity (path a b) s =
      ((b - a) * (d - c) / Real.sinh (a + s * (b - a) - (c + t * (d - c))) ^ 2 : ℝ) := by
  rw [bergman_path, exp_sub_exp, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have h1 := (Real.exp_pos (2 * (a + s * (b - a)))).ne'
  have h2 := (Real.exp_pos (2 * (c + t * (d - c)))).ne'
  congr 1
  rw [← mul_div_mul_left ((b - a) * (d - c)) _ (mul_ne_zero four_ne_zero (mul_ne_zero h1 h2))]
  congr 1
  · ring
  · push_cast
    ring

/-- The regularised integral of the Bergman kernel over the square of a part of the path. -/
theorem integral_diagonal {a b p q : ℝ} (hab : a ≠ b) (hpq : p < q) : ∫ s in p..q, ∫ t in p..q,
    (curve.bergman (path a b s) (path a b t) * velocity (path a b) t * velocity (path a b) s -
      curve.du (path a b s) * velocity (path a b) s *
        (curve.du (path a b t) * velocity (path a b) t) /
          (∫ r in t..s, curve.du (path a b r) * velocity (path a b) r) ^ 2) =
      (2 * Real.log ((q - p) * (b - a) / Real.sinh ((q - p) * (b - a))) : ℝ) := by
  have hab' : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hpq' : q - p ≠ 0 := (sub_pos.2 hpq).ne'
  set r : ℝ → ℝ := fun t => Real.exp (2 * (a + t * (b - a))) with hr
  have hd : ∀ t, deriv (fun t => (r t : ℂ)) t = (2 * (b - a) * r t : ℝ) := fun t =>
    (hasDerivAt_exp a b t).ofReal_comp.deriv
  have hr0 : ∀ t, r t ≠ 0 := fun t => (Real.exp_pos _).ne'
  have hk : ((2 * (b - a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hab'
  have hφ : IsCoordinate (fun t => (r t : ℂ)) (Icc p q) := by
    have han : ∀ t, AnalyticAt ℝ r t := fun t => by rw [hr]; fun_prop
    refine ⟨fun t _ => (Complex.ofRealCLM.analyticAt _).comp (han t), fun t _ => ?_,
      fun s _ t _ h => ?_⟩
    · rw [hd]
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero hab') (hr0 t)
    · exact mul_right_cancel₀ hab' (add_left_cancel (mul_left_cancel₀ two_ne_zero
        (Real.exp_injective (Complex.ofReal_injective h))))
  have h1 := (hφ.integral_integral_doublePole_sub hpq
    (l := fun t => Complex.log (2 * (b - a) : ℝ) + (2 * (a + t * (b - a)) : ℝ)) (by fun_prop)
    fun t _ => by rw [hd, Complex.exp_add, Complex.exp_log hk, ← Complex.ofReal_exp,
      Complex.ofReal_mul (2 * (b - a))]).2
  have h2 : ∀ s t : ℝ, 1 / ((s : ℂ) - t) ^ 2 - deriv (fun t => (r t : ℂ)) s *
      deriv (fun t => (r t : ℂ)) t / (r s - r t : ℂ) ^ 2 =
        (1 / (s - t) ^ 2 - 2 * (b - a) * r s * (2 * (b - a) * r t) / (r s - r t) ^ 2 : ℝ) :=
    fun s t => by rw [hd, hd]; push_cast; rfl
  have h3 : ∀ s t : ℝ, curve.bergman (path a b s) (path a b t) * velocity (path a b) t *
      velocity (path a b) s - curve.du (path a b s) * velocity (path a b) s *
        (curve.du (path a b t) * velocity (path a b) t) /
          (∫ r in t..s, curve.du (path a b r) * velocity (path a b) r) ^ 2 =
      (-(1 / (s - t) ^ 2 - 2 * (b - a) * r s * (2 * (b - a) * r t) / (r s - r t) ^ 2) : ℝ) :=
    fun s t => by
      have h4 : (b - a) * (b - a) / ((s - t) * (b - a)) ^ 2 = 1 / (s - t) ^ 2 := by
        rw [mul_pow, mul_comm ((s - t) ^ 2), ← sq, ← div_div, div_self (pow_ne_zero 2 hab')]
      simp only [bergman_path, du_path]
      rw [intervalIntegral.integral_const, Complex.real_smul, neg_sub, ← h4]
      simp only [hr]
      push_cast
      rfl
  simp only [h2, h3, intervalIntegral.integral_ofReal, intervalIntegral.integral_neg] at h1 ⊢
  generalize (∫ s in p..q, ∫ t in p..q, (1 / (s - t) ^ 2 -
    2 * (b - a) * r s * (2 * (b - a) * r t) / (r s - r t) ^ 2)) = J at h1 ⊢
  set D : ℝ := (q - p) * (b - a) with hD
  have hD0 : D ≠ 0 := mul_ne_zero hpq' hab'
  have h5 : Real.sinh D ≠ 0 := fun h => hD0 (Real.sinh_injective (h.trans Real.sinh_zero.symm))
  have h6 : Real.exp (J / 2) = Real.sinh D / D := by
    refine Complex.ofReal_injective ?_
    have h7 : r q - r p = 2 * (Real.exp (a + p * (b - a)) * Real.exp (a + q * (b - a))) *
        Real.sinh D := by
      rw [hr, hD]
      refine (exp_sub_exp _ _).trans ?_
      congr 2
      ring
    have h8 : Complex.exp (-(Complex.log (2 * (b - a) : ℝ) + (2 * (a + p * (b - a)) : ℝ) +
        (Complex.log (2 * (b - a) : ℝ) + (2 * (a + q * (b - a)) : ℝ))) / 2) =
        ((2 * (b - a) * (Real.exp (a + p * (b - a)) * Real.exp (a + q * (b - a))))⁻¹ : ℝ) := by
      rw [← Real.exp_add, Complex.ofReal_inv, Complex.ofReal_mul (2 * (b - a)),
        ← Complex.exp_log hk, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_neg,
        Complex.exp_log hk]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat, h1, h8, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_mul, h7, hD]
    have := (Real.exp_pos (a + p * (b - a))).ne'
    have := (Real.exp_pos (a + q * (b - a))).ne'
    congr 1
    field_simp
  rw [← inv_div, Real.log_inv, ← h6, Real.log_exp]
  congr 1
  ring

/-- The inverse of the prime form for a part of the path. -/
theorem diagonal_factor {a b p q : ℝ} (hab : a ≠ b) (hpq : p < q) :
    Complex.exp ((∫ s in p..q, ∫ t in p..q,
      (curve.bergman (path a b s) (path a b t) * velocity (path a b) t * velocity (path a b) s -
        curve.du (path a b s) * velocity (path a b) s *
          (curve.du (path a b t) * velocity (path a b) t) /
            (∫ r in t..s, curve.du (path a b r) * velocity (path a b) r) ^ 2)) / 2) /
      (∫ t in p..q, curve.du (path a b t) * velocity (path a b) t) =
        ((Real.sinh ((q - p) * (b - a)))⁻¹ : ℝ) := by
  have h0 : (q - p) * (b - a) ≠ 0 :=
    mul_ne_zero (sub_pos.2 hpq).ne' (sub_ne_zero.2 hab.symm)
  have h1 : 0 < (q - p) * (b - a) / Real.sinh ((q - p) * (b - a)) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact div_pos_of_neg_of_neg h (Real.sinh_neg_iff.2 h)
    · exact div_pos h (Real.sinh_pos_iff.2 h)
  have h2 : ∫ t in p..q, curve.du (path a b t) * velocity (path a b) t =
      ((q - p) * (b - a) : ℝ) :=
    (intervalIntegral.integral_congr fun t _ => du_path a b t).trans
      (by rw [intervalIntegral.integral_const, Complex.real_smul, Complex.ofReal_mul])
  rw [integral_diagonal hab hpq, h2, Complex.ofReal_mul 2, Complex.ofReal_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero, ← Complex.ofReal_exp, Real.exp_log h1, ← Complex.ofReal_div,
    div_div_cancel_left' h0]

/-- The inverse of the prime form for the path. -/
theorem tendsto_diagonal_factor {a b : ℝ} (hab : a ≠ b) :
    Tendsto (fun ε : ℝ => Complex.exp ((∫ s in ε..1 - ε, ∫ t in ε..1 - ε,
      (curve.bergman (path a b s) (path a b t) * velocity (path a b) t * velocity (path a b) s -
        curve.du (path a b s) * velocity (path a b) s *
          (curve.du (path a b t) * velocity (path a b) t) /
            (∫ r in t..s, curve.du (path a b r) * velocity (path a b) r) ^ 2)) / 2) /
      (∫ t in ε..1 - ε, curve.du (path a b t) * velocity (path a b) t)) (𝓝[>] 0)
        (𝓝 ((Real.sinh (b - a))⁻¹ : ℝ)) := by
  have h0 : Real.sinh (b - a) ≠ 0 := fun h =>
    sub_ne_zero.2 hab.symm (Real.sinh_injective (h.trans Real.sinh_zero.symm))
  have h1 : Tendsto (fun ε : ℝ => (Real.sinh ((1 - ε - ε) * (b - a)))⁻¹) (𝓝[>] 0)
      (𝓝 (Real.sinh (b - a))⁻¹) := by
    refine Tendsto.inv₀ (Continuous.tendsto' ?_ _ _ ?_ |>.mono_left nhdsWithin_le_nhds) h0
    · fun_prop
    · simp
  refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos one_pos)] with ε hε
  exact (diagonal_factor hab (by linarith [hε.2])).symm

/-- The integral of the double pole over two intervals that do not meet. -/
theorem integral_integral_doublePole {φ φ' ψ ψ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hφ' : Continuous φ') (hψ' : Continuous ψ')
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ s ≠ ψ t) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, φ' s * ψ' t / (φ s - ψ t) ^ 2 =
      Real.log ((φ 1 - ψ 1) * (φ 0 - ψ 0) / ((φ 0 - ψ 1) * (φ 1 - ψ 0))) := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have k := fun s hs t ht => sub_ne_zero.2 (h s hs t ht)
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hc' : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have e1 : ∀ s ∈ uIcc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, φ' s * ψ' t / (φ s - ψ t) ^ 2 =
      φ' s / (φ s - ψ 1) - φ' s / (φ s - ψ 0) := fun s hs => by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => φ' s / (φ s - ψ t))
      (fun t ht => ?_) (ContinuousOn.intervalIntegrable fun t ht => ?_)
    · exact (((hψ t).const_sub _).inv (k s (hI ▸ hs) t (hI ▸ ht)) |>.const_mul (φ' s)).congr_deriv
        (by ring)
    · exact ((continuous_const.mul hψ').continuousAt.div
        ((continuous_const.sub hc').pow 2).continuousAt
        (pow_ne_zero 2 (k s (hI ▸ hs) t (hI ▸ ht)))).continuousWithinAt
  rw [intervalIntegral.integral_congr e1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.log (φ s - ψ 1) - Real.log (φ s - ψ 0)) (fun s hs => ?_)
      (ContinuousOn.intervalIntegrable fun s hs => ?_)]
  · rw [Real.log_div (mul_ne_zero (k _ h1 _ h1) (k _ h0 _ h0))
      (mul_ne_zero (k _ h0 _ h1) (k _ h1 _ h0)), Real.log_mul (k _ h1 _ h1) (k _ h0 _ h0),
      Real.log_mul (k _ h0 _ h1) (k _ h1 _ h0)]
    ring
  · exact (((hφ s).sub_const _).log (k s (hI ▸ hs) _ h1)).sub
      (((hφ s).sub_const _).log (k s (hI ▸ hs) _ h0))
  · exact ((hφ'.continuousAt.div (hc.sub continuous_const).continuousAt (k s (hI ▸ hs) _ h1)).sub
      (hφ'.continuousAt.div (hc.sub continuous_const).continuousAt
        (k s (hI ▸ hs) _ h0))).continuousWithinAt

/-- The integral of the Bergman kernel over two such paths that do not meet. -/
theorem integral_disjoint {a b c d : ℝ} (h : Disjoint (uIcc a b) (uIcc c d)) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, curve.bergman (path a b s) (path c d t) *
      velocity (path c d) t * velocity (path a b) s =
        (Real.log (Real.sinh (b - d) * Real.sinh (a - c) /
          (Real.sinh (a - d) * Real.sinh (b - c))) : ℝ) := by
  have h1 : ∀ {a b r : ℝ}, r ∈ Icc (0 : ℝ) 1 → a + r * (b - a) ∈ uIcc a b := fun hr => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨_, hr, rfl⟩
  have h2 : ∀ {p q}, p ∈ uIcc a b → q ∈ uIcc c d → Real.sinh (p - q) ≠ 0 := fun hp hq h0 =>
    disjoint_left.1 h hp
      (by rwa [sub_eq_zero.1 (Real.sinh_injective (h0.trans Real.sinh_zero.symm))])
  simp only [bergman_path, intervalIntegral.integral_ofReal]
  rw [integral_integral_doublePole (hasDerivAt_exp a b) (hasDerivAt_exp c d) (by fun_prop)
    (by fun_prop) fun s hs t ht h0 => disjoint_left.1 h (h1 hs)
      (by rw [mul_left_cancel₀ two_ne_zero (Real.exp_injective h0)]; exact h1 ht)]
  have h3 := h2 left_mem_uIcc right_mem_uIcc
  have h4 := h2 right_mem_uIcc left_mem_uIcc
  congr 2
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, exp_sub_exp]
  rw [div_eq_div_iff (by simp [h3, h4]) (mul_ne_zero h3 h4)]
  ring

/-- The integral of `v du` along the path. -/
theorem integral_action (a b : ℝ) : ∫ t in (0 : ℝ)..1, branch a b t *
    (curve.du (path a b t) * velocity (path a b) t) =
      π * Complex.I * (b - a) - 3 * (b ^ 2 - a ^ 2) := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (π * Complex.I * (b - a) * t -
      3 * ((a + t * (b - a)) ^ 2 : ℂ)))
      (branch a b t * (curve.du (path a b t) * velocity (path a b) t)) t := fun t _ => by
    rw [du_path, branch]
    have h1 := (hasDerivAt_id t).ofReal_comp
    refine ((h1.const_mul (π * Complex.I * (b - a))).sub
      ((((h1.mul_const (b - a : ℂ)).const_add (a : ℂ)).pow 2).const_mul 3)).congr_deriv ?_
    simp only [id]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · push_cast
    ring
  · simp only [du_path, branch]
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

end FurtherNotions.TrefoilCurve

end
