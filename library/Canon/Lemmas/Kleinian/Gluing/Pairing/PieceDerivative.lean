/-
The derivative of a piece of the pairing map.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Piece
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The orientation of a piece

Where the normal part of a null vector does not vanish, the piece is differentiable and its
derivative on `ℝ⁴` is the linear change of charts followed by a triangular map with positive
determinant.  So the Jacobian of the induced map of the plane has the sign of the determinant of
the change of charts.  The zero set of a linear function on the null vectors of the plane is null.

## Main results

* `Kleinian.Gluing.Pairing.volume_setOf_nullLift_eq_zero`: circles and lines are null.
* `Kleinian.Gluing.Pairing.Piece.jacobian_mul_det_pos`: the orientation.
-/

open Set Filter Topology MeasureTheory Complex ComplexConjugate
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- The zero set of a nonzero linear function on the null vectors of the plane is null. -/
theorem volume_setOf_nullLift_eq_zero {φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    volume {z : ℂ | φ (nullLift (z : OnePoint ℂ)) = 0} = 0 := by
  set k : Fin 4 → ℝ := fun i => φ (Pi.single i 1)
  have hk : ∀ v, φ v = ∑ i, v i * k i := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [k, map_sum]
  have hne : ∃ i, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (LinearMap.ext fun v => by simp [hk, h])
  set A := (k 0 + k 3) / 2
  set D := (k 0 - k 3) / 2
  have heq : ∀ z : ℂ, φ (nullLift (z : OnePoint ℂ)) =
      A * normSq z + (k 1 * z.re + k 2 * z.im) + D := fun z => by
    simp only [hk, Fin.sum_univ_four, nullLift_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, A, D]
    ring
  simp only [heq]
  by_cases hA : A = 0
  · set l : ℂ →L[ℝ] ℝ := k 1 • reCLM + k 2 • imCLM
    by_cases hl : l = 0
    · have h1 : k 1 = 0 := by simpa [l] using congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) hl
      have h2 : k 2 = 0 := by simpa [l] using congrArg (fun f : ℂ →L[ℝ] ℝ => f I) hl
      have hD : D ≠ 0 := fun hD => by
        obtain ⟨i, hi⟩ := hne
        simp only [A, D] at hA hD
        fin_cases i <;> simp_all <;> exact hi (by linarith)
      simp [hA, h1, h2, hD]
    · rcases eq_empty_or_nonempty {z : ℂ | A * normSq z + (k 1 * z.re + k 2 * z.im) + D = 0}
        with h | ⟨z₀, hz₀⟩
      · simp [h]
      · refine measure_mono_null (t := (AffineSubspace.mk' z₀ (LinearMap.ker l.toLinearMap) :
          Set ℂ)) (fun z hz => ?_) (Measure.addHaar_affineSubspace volume _ fun h => ?_)
        · simp only [mem_ofPred_eq, hA, zero_mul, zero_add] at hz hz₀
          simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
            ContinuousLinearMap.coe_coe, map_sub, l, add_apply,
            smul_apply, reCLM_apply, imCLM_apply, smul_eq_mul]
          linarith
        · refine hl (ContinuousLinearMap.ext fun v => ?_)
          have := congrArg AffineSubspace.direction h
          rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
          exact LinearMap.mem_ker.1 (this ▸ Submodule.mem_top : v ∈ LinearMap.ker l.toLinearMap)
  · set c : ℂ := ⟨-k 1 / (2 * A), -k 2 / (2 * A)⟩
    refine measure_mono_null (t := Metric.sphere c √(normSq c - D / A)) (fun z hz => ?_)
      (Measure.addHaar_sphere volume c _)
    rw [Metric.mem_sphere, dist_eq_norm, Complex.norm_def]
    congr 1
    simp only [mem_ofPred_eq] at hz
    simp only [c, normSq_apply, sub_re, sub_im] at hz ⊢
    field_simp
    linear_combination 4 * A * hz

namespace Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} [Fintype κ]
  (P : Piece E κ)

/-- The value at `z` of the derivative of the null vector in the direction `ξ`. -/
def liftDeriv (z : ℂ) : ℂ →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![z.re • reCLM + z.im • imCLM, reCLM, imCLM, z.re • reCLM + z.im • imCLM]

/-- The null vector is differentiable. -/
theorem hasFDerivAt_nullLift (z : ℂ) :
    HasFDerivAt (fun w : ℂ => nullLift (w : OnePoint ℂ)) (liftDeriv z) z := by
  have hn : HasFDerivAt (fun w : ℂ => normSq w) ((2 : ℝ) • (z.re • reCLM + z.im • imCLM)) z := by
    have h := (reCLM.hasFDerivAt (x := z)).fun_mul (reCLM.hasFDerivAt (x := z))
    have h' := (imCLM.hasFDerivAt (x := z)).fun_mul (imCLM.hasFDerivAt (x := z))
    refine ((h.add h').congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun w => normSq_apply w)
    ext v
    simp
    ring
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((hn.const_add 1).mul_const (2⁻¹ : ℝ)).congr_fderiv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    · ext v
      simp [liftDeriv]
    · simp [div_eq_mul_inv]
  · exact (reCLM.hasFDerivAt (x := z)).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)
  · exact (imCLM.hasFDerivAt (x := z)).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)
  · refine ((hn.sub_const 1).mul_const (2⁻¹ : ℝ)).congr_fderiv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    · ext v
      simp [liftDeriv]
    · simp [div_eq_mul_inv]

/-- The volume spanned by a null vector, two combinations with its derivatives and a vector. -/
theorem det_columns (y a b : ℂ) (μ m₁ m₂ : ℝ) (e : Fin 4 → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 4 =>
      ![(μ • nullLift (y : OnePoint ℂ)) i, (m₁ • nullLift (y : OnePoint ℂ) + μ • liftDeriv y a) i,
        (m₂ • nullLift (y : OnePoint ℂ) + μ • liftDeriv y b) i, e i] j) =
      μ ^ 3 * (a.re * b.im - a.im * b.re) * -lorentz (nullLift (y : OnePoint ℂ)) e := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove,
    lorentz_apply, liftDeriv, normSq_apply]
  ring

/-- The determinant of a map applied to the columns of a matrix. -/
theorem det_apply_columns (Λ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (v : Fin 4 → Fin 4 → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 4 => Λ (v j) i) =
      LinearMap.det Λ * Matrix.det (Matrix.of fun i j : Fin 4 => v j i) := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  have h := congrFun (Matrix.mulVec_mulVec (v j) (LinearMap.toMatrix' Λ) 1) i
  simp only [Matrix.of_apply, Matrix.one_mulVec, Matrix.mul_one] at h ⊢
  rw [← LinearMap.toMatrix'_mulVec Λ (v j)]
  rfl

/-- The scaling is differentiable where the form is positive, and its derivative is that of the
quotient of the forms. -/
theorem exists_hasFDerivAt_scale [FiniteDimensional ℝ E] {a : E} (hp : 0 < P.form a a)
    (hp' : 0 < P.form' a a) :
    ∃ dt : E →L[ℝ] ℝ, HasFDerivAt P.scale dt a ∧ dt a = 0 ∧
      ∀ e, P.scale a * (dt e * P.form a a) * 2 + P.scale a ^ 2 * (P.form a e + P.form e a) =
        P.form' a e + P.form' e a := by
  have hq : ∀ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, HasFDerivAt (fun x => B x x)
      (B.toContinuousBilinearMap a + B.toContinuousBilinearMap.flip a) a := fun B => by
    refine (((B.toContinuousBilinearMap.hasFDerivAt (x := a)).clm_apply
      (hasFDerivAt_id a)).congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · ext e
      simp
    · simp
  have hd : DifferentiableAt ℝ P.scale a := by
    unfold scale
    have h1 : DifferentiableAt ℝ (fun x => P.form' x x) a := (hq P.form').differentiableAt
    have h2 : DifferentiableAt ℝ (fun x => P.form x x) a := (hq P.form).differentiableAt
    simp only [div_eq_mul_inv]
    exact (h1.mul (h2.inv hp.ne')).sqrt (mul_ne_zero hp'.ne' (inv_ne_zero hp.ne'))
  refine ⟨_, hd.hasFDerivAt, ?_, fun e => ?_⟩
  · have h1 : HasDerivAt (fun r : ℝ => P.scale (r • a)) (fderiv ℝ P.scale a a) 1 := by
      have hr : HasDerivAt (fun r : ℝ => r • a) a 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const a
      exact HasFDerivAt.comp_hasDerivAt (1 : ℝ) (by rw [one_smul]; exact hd.hasFDerivAt) hr
    have h2 : HasDerivAt (fun r : ℝ => P.scale (r • a)) 0 1 := by
      refine (hasDerivAt_const (1 : ℝ) (P.scale a)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds (one_ne_zero (α := ℝ))] with r hr
      simp only [scale, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_div_mul_left _ _ hr, mul_div_mul_left _ _ hr]
    exact h1.unique h2
  · have hev : (fun x => P.scale x * P.scale x * P.form x x) =ᶠ[𝓝 a] fun x => P.form' x x := by
      have h1 : ∀ᶠ x in 𝓝 a, 0 < P.form x x :=
        ((hq P.form).continuousAt).eventually_const_lt hp
      have h2 : ∀ᶠ x in 𝓝 a, 0 < P.form' x x :=
        ((hq P.form').continuousAt).eventually_const_lt hp'
      filter_upwards [h1, h2] with x hx hx'
      rw [scale, Real.mul_self_sqrt (by positivity), div_mul_cancel₀ _ hx.ne']
    have h := ((hd.hasFDerivAt.fun_mul hd.hasFDerivAt).fun_mul (hq P.form)).congr_of_eventuallyEq
      hev.symm
    have := congrArg (fun f : E →L[ℝ] ℝ => f e) (h.unique (hq P.form'))
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, LinearMap.toContinuousBilinearMap_apply,
      smul_eq_mul] at this
    linarith

/-- The linear map of `ℝ⁴` given on the normal part by a triangular map preserves the products
with the point, up to the square of the factor. -/
theorem lorentz_triangular {X : Fin 4 → ℝ} (hX : lorentz X X = 0) {dt : E →L[ℝ] ℝ}
    (hdta : dt (P.chart.symm X).1 = 0)
    (hdte : ∀ e, P.scale (P.chart.symm X).1 *
        (dt e * P.form (P.chart.symm X).1 (P.chart.symm X).1) * 2 +
        P.scale (P.chart.symm X).1 ^ 2 *
          (P.form (P.chart.symm X).1 e + P.form e (P.chart.symm X).1) =
      P.form' (P.chart.symm X).1 e + P.form' e (P.chart.symm X).1) (e : Fin 4 → ℝ) :
    lorentz
        (P.chart' ((P.chart.symm X).1, P.scale (P.chart.symm X).1 • (P.chart.symm X).2 +
          dt (P.chart.symm X).1 • (P.chart.symm X).2))
        (P.chart' ((P.chart.symm e).1, P.scale (P.chart.symm X).1 • (P.chart.symm e).2 +
          dt (P.chart.symm e).1 • (P.chart.symm X).2)) =
      P.scale (P.chart.symm X).1 ^ 2 * lorentz X e := by
  set a := (P.chart.symm X).1
  set c := (P.chart.symm X).2
  set t := P.scale a
  have hXe : lorentz X e = -P.form a (P.chart.symm e).1 + ∑ i, c i * (P.chart.symm e).2 i := by
    rw [← P.lorentz_chart, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hs : ∀ x y, P.form x y = P.form y x := fun x y => by
    have h1 := P.lorentz_chart (x, 0) (y, 0)
    have h2 := P.lorentz_chart (y, 0) (x, 0)
    simp [lorentz_apply] at h1 h2
    linarith
  have hs' : ∀ x y, P.form' x y = P.form' y x := fun x y => by
    have h1 := P.lorentz_chart' (x, 0) (y, 0)
    have h2 := P.lorentz_chart' (y, 0) (x, 0)
    simp [lorentz_apply] at h1 h2
    linarith
  have hde := hdte (P.chart.symm e).1
  rw [hs (P.chart.symm e).1 a, hs' (P.chart.symm e).1 a] at hde
  have e1 : ∑ i, t * c i * (t * (P.chart.symm e).2 i) =
      t ^ 2 * ∑ i, c i * (P.chart.symm e).2 i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, t * c i * (dt (P.chart.symm e).1 * c i) =
      t * dt (P.chart.symm e).1 * P.form a a := by
    rw [P.form_eq_sum_sq hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [P.lorentz_chart', hXe, hdta]
  simp only [zero_smul, add_zero, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, e1, e2]
  linarith

/-- A triangular map with a positive factor on the second component has positive determinant. -/
theorem det_triangular_pos [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] ℝ) (c : κ → ℝ) {t : ℝ}
    (ht : 0 < t) :
    0 < LinearMap.det ((LinearMap.fst ℝ E (κ → ℝ)).prod
      (t • LinearMap.snd ℝ E (κ → ℝ) + (l.comp (LinearMap.fst ℝ E (κ → ℝ))).smulRight c)) := by
  set S := (LinearMap.fst ℝ E (κ → ℝ)).prod (√t • LinearMap.snd ℝ E (κ → ℝ) +
    ((1 / (√t + 1)) • (l.comp (LinearMap.fst ℝ E (κ → ℝ)))).smulRight c)
  have hs : √t * √t = t := Real.mul_self_sqrt ht.le
  have hs1 : √t + 1 ≠ 0 := by positivity
  have hS : S ∘ₗ S = (LinearMap.fst ℝ E (κ → ℝ)).prod
      (t • LinearMap.snd ℝ E (κ → ℝ) + (l.comp (LinearMap.fst ℝ E (κ → ℝ))).smulRight c) := by
    refine LinearMap.ext fun v => Prod.ext rfl (funext fun i => ?_)
    simp [S]
    field_simp
    linear_combination (v.2 i * (√t + 1)) * hs
  rw [← hS, LinearMap.det_comp]
  refine mul_self_pos.2 fun h0 => ?_
  obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  refine hv' ?_
  have h1 := congrArg Prod.fst (LinearMap.mem_ker.1 hv)
  have h2 := congrArg Prod.snd (LinearMap.mem_ker.1 hv)
  simp [S] at h1 h2
  refine Prod.ext h1 ?_
  simp only [h1, map_zero, mul_zero, zero_smul, add_zero] at h2
  exact (smul_eq_zero.1 h2).resolve_left (Real.sqrt_pos.2 ht).ne'

/-- **The derivative** of the map at a null vector with nonzero normal part: it fixes the
direction of the point, scales the products with it, and its determinant has the sign of the change
of charts. -/
theorem exists_hasFDerivAt_map [FiniteDimensional ℝ E] {X : Fin 4 → ℝ} (hX : lorentz X X = 0)
    (hp : 0 < P.form (P.chart.symm X).1 (P.chart.symm X).1)
    (hp' : 0 < P.form' (P.chart.symm X).1 (P.chart.symm X).1) :
    ∃ Λ : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ), HasFDerivAt P.map Λ X ∧ Λ X = P.map X ∧
      (∃ τ > (0 : ℝ), ∀ e, lorentz (Λ X) (Λ e) = τ * lorentz X e) ∧
      ∃ d > (0 : ℝ), LinearMap.det (Λ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        LinearMap.det (P.chart.symm.trans P.chart' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) * d := by
  obtain ⟨dt, hdt, hdta, hdte⟩ := P.exists_hasFDerivAt_scale hp hp'
  set t := P.scale (P.chart.symm X).1
  set c := (P.chart.symm X).2
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hp' hp)
  have hc0 : Continuous fun v => P.chart.symm v := LinearMap.continuous_of_finiteDimensional
    (P.chart.symm : (Fin 4 → ℝ) →ₗ[ℝ] E × (κ → ℝ))
  let T : (E × (κ → ℝ)) →ₗ[ℝ] (E × (κ → ℝ)) := (LinearMap.fst ℝ E (κ → ℝ)).prod
    (t • LinearMap.snd ℝ E (κ → ℝ) + (dt.toLinearMap.comp (LinearMap.fst ℝ E (κ → ℝ))).smulRight c)
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := (P.chart' : E × (κ → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ∘ₗ T ∘ₗ
    (P.chart.symm : (Fin 4 → ℝ) →ₗ[ℝ] E × (κ → ℝ))
  have hL : ∀ v, L v = P.chart' ((P.chart.symm v).1,
      t • (P.chart.symm v).2 + dt (P.chart.symm v).1 • c) := fun v => rfl
  refine ⟨LinearMap.toContinuousLinearMap L, ?_, ?_, ⟨t ^ 2, by positivity, fun e => ?_⟩,
    LinearMap.det T, det_triangular_pos dt.toLinearMap c ht, ?_⟩
  · let L₁ : (Fin 4 → ℝ) →L[ℝ] E × (κ → ℝ) :=
      ⟨(P.chart.symm : (Fin 4 → ℝ) →ₗ[ℝ] E × (κ → ℝ)), hc0⟩
    let L₂ : E × (κ → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      LinearMap.toContinuousLinearMap (P.chart' : E × (κ → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    have h1 := ((ContinuousLinearMap.fst ℝ E (κ → ℝ)).comp L₁).hasFDerivAt (x := X)
    have h2 := ((ContinuousLinearMap.snd ℝ E (κ → ℝ)).comp L₁).hasFDerivAt (x := X)
    have h3 := (hdt.comp X h1).fun_smul h2
    refine ((L₂.hasFDerivAt.comp X (h1.prodMk h3)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun v => rfl)
    ext v : 1
    show L₂ _ = L v
    rw [hL]
    simp [L₁, L₂, t, c]
  · show L X = _
    rw [hL, hdta, zero_smul, add_zero]
    rfl
  · show lorentz (L X) (L e) = _
    rw [hL, hL]
    exact P.lorentz_triangular hX hdta hdte e
  · show LinearMap.det L = _
    rw [← LinearMap.det_conj T P.chart, ← LinearMap.det_comp]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp [L]

/-- **The orientation.** Where the form is positive, the Jacobian of the induced map of the plane
has the sign of the determinant of the change of charts. -/
theorem jacobian_mul_det_pos [FiniteDimensional ℝ E] {g : ℂ → ℂ} {z : ℂ}
    (hp : 0 < P.form (P.chart.symm (nullLift (z : OnePoint ℂ))).1
      (P.chart.symm (nullLift (z : OnePoint ℂ))).1)
    (hp' : 0 < P.form' (P.chart.symm (nullLift (z : OnePoint ℂ))).1
      (P.chart.symm (nullLift (z : OnePoint ℂ))).1)
    (hmap : ∀ᶠ w : ℂ in 𝓝 z, P.map (nullLift (w : OnePoint ℂ)) =
      (P.map (nullLift (w : OnePoint ℂ)) 0 - P.map (nullLift (w : OnePoint ℂ)) 3) •
        nullLift (g w : OnePoint ℂ))
    (hμ : 0 < P.map (nullLift (z : OnePoint ℂ)) 0 - P.map (nullLift (z : OnePoint ℂ)) 3)
    (hg : DifferentiableAt ℝ g z) (hne :
      (fderiv ℝ g z 1).re * (fderiv ℝ g z I).im - (fderiv ℝ g z 1).im * (fderiv ℝ g z I).re ≠ 0) :
    0 < ((fderiv ℝ g z 1).re * (fderiv ℝ g z I).im -
        (fderiv ℝ g z 1).im * (fderiv ℝ g z I).re) *
      LinearMap.det (P.chart.symm.trans P.chart' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
  set X := nullLift (z : OnePoint ℂ)
  obtain ⟨Λ, hmapD, hΛX, ⟨τ, hτ, hΛτ⟩, d, hd0, hdetΛ⟩ :=
    P.exists_hasFDerivAt_map (lorentz_nullLift_self (z : OnePoint ℂ)) hp hp'
  set F := fun w : ℂ => P.map (nullLift (w : OnePoint ℂ))
  have hF : HasFDerivAt F (Λ.comp (liftDeriv z)) z :=
    HasFDerivAt.comp (g := P.map) z hmapD (hasFDerivAt_nullLift z)
  set y := g z
  set μ := F z 0 - F z 3 with hμdef
  let dμ : ℂ →L[ℝ] ℝ := ((ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ) -
    ContinuousLinearMap.proj 3).comp (Λ.comp (liftDeriv z))
  have hμD : HasFDerivAt (fun w => F w 0 - F w 3) dμ z :=
    ((ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ) -
      ContinuousLinearMap.proj 3).hasFDerivAt.comp z hF
  have hrhs := hμD.fun_smul ((hasFDerivAt_nullLift (g z)).comp z hg.hasFDerivAt)
  have key : ∀ ξ, Λ (liftDeriv z ξ) =
      dμ ξ • nullLift (y : OnePoint ℂ) + μ • liftDeriv y (fderiv ℝ g z ξ) := fun ξ => by
    have := congrArg (fun f : ℂ →L[ℝ] (Fin 4 → ℝ) => f ξ)
      (hF.unique (hrhs.congr_of_eventuallyEq hmap))
    simpa [y, μ, add_comm] using this
  have hFz : F z = μ • nullLift (y : OnePoint ℂ) := hmap.self_of_nhds
  set e : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hd := det_apply_columns (Λ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    ![(1 : ℝ) • X, (0 : ℝ) • X + (1 : ℝ) • liftDeriv z 1,
      (0 : ℝ) • X + (1 : ℝ) • liftDeriv z I, e]
  have hd1 : Matrix.det (Matrix.of fun i j : Fin 4 => (![(1 : ℝ) • X,
      (0 : ℝ) • X + (1 : ℝ) • liftDeriv z 1, (0 : ℝ) • X + (1 : ℝ) • liftDeriv z I, e] j) i) =
      -lorentz X e := by
    have := det_columns z 1 I 1 0 0 e
    simp only [one_re, one_im, I_re, I_im, one_pow, one_mul, mul_one, mul_zero, sub_zero] at this
    rw [← this]
    congr 1
    ext i j
    fin_cases j <;> rfl
  have hd2 : Matrix.det (Matrix.of fun i j : Fin 4 =>
      (Λ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (![(1 : ℝ) • X,
      (0 : ℝ) • X + (1 : ℝ) • liftDeriv z 1, (0 : ℝ) • X + (1 : ℝ) • liftDeriv z I, e] j) i) =
      μ ^ 3 * ((fderiv ℝ g z 1).re * (fderiv ℝ g z I).im -
        (fderiv ℝ g z 1).im * (fderiv ℝ g z I).re) * -lorentz (nullLift (y : OnePoint ℂ)) (Λ e) := by
    rw [← det_columns y _ _ μ (dμ 1) (dμ I) (Λ e)]
    congr 1
    ext i j
    have hcol : ∀ ξ, Λ ((0 : ℝ) • X + (1 : ℝ) • liftDeriv z ξ) =
        dμ ξ • nullLift (y : OnePoint ℂ) + μ • liftDeriv y (fderiv ℝ g z ξ) := fun ξ => by
      rw [zero_smul, one_smul, zero_add, key]
    have hcol0 : Λ ((1 : ℝ) • X) = μ • nullLift (y : OnePoint ℂ) := by
      rw [one_smul, hΛX]; exact hFz
    fin_cases j
    · exact congrFun hcol0 i
    · exact congrFun (hcol 1) i
    · exact congrFun (hcol I) i
    · rfl
  rw [hd1, hd2] at hd
  have hXe : lorentz X e < 0 := by
    simp [X, e, lorentz_apply]
    linarith [normSq_nonneg z]
  have hye : lorentz (nullLift (y : OnePoint ℂ)) (Λ e) < 0 := by
    have h2 : lorentz (Λ X) (Λ e) = μ * lorentz (nullLift (y : OnePoint ℂ)) (Λ e) := by
      rw [hΛX, show P.map X = μ • nullLift (y : OnePoint ℂ) from hFz, LinearMap.map_smul,
        LinearMap.smul_apply, smul_eq_mul]
    have h3 := hΛτ e
    rw [h2] at h3
    exact neg_of_mul_neg_right (h3.symm ▸ mul_neg_of_pos_of_neg hτ hXe) hμ.le
  rw [hdetΛ] at hd
  set δ := (fderiv ℝ g z 1).re * (fderiv ℝ g z I).im - (fderiv ℝ g z 1).im * (fderiv ℝ g z I).re
  set D := LinearMap.det (P.chart.symm.trans P.chart' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
  have hμ' : 0 < μ := hμ
  have h5 : 0 < (μ ^ 3 * -lorentz (nullLift (y : OnePoint ℂ)) (Λ e)) := by
    have : 0 < -lorentz (nullLift (y : OnePoint ℂ)) (Λ e) := by linarith
    positivity
  have h6 : 0 < d * -lorentz X e := mul_pos hd0 (by linarith)
  have h7 : 0 < δ ^ 2 := by rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  by_contra hneg
  have h8 : δ * D * (d * -lorentz X e) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) h6.le
  have h9 : δ * D * (d * -lorentz X e) =
      δ ^ 2 * (μ ^ 3 * -lorentz (nullLift (y : OnePoint ℂ)) (Λ e)) := by
    linear_combination (-δ) * hd
  linarith [mul_pos h7 h5]

end Piece

end Kleinian.Gluing.Pairing
