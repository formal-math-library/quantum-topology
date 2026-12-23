/-
Unitary propagators of bounded time-dependent generators.
-/
import Canon.Lemmas.Analysis.LipschitzFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unitary propagators in a C⋆-algebra

For a bounded continuous family `D` of self-adjoint elements of a C⋆-algebra, the equation
`U' = -i D U` has a unique solution through every unitary, it consists of unitaries, and the
two-parameter solutions form a cocycle.  The conjugation by two propagators differs by at most the
integral of the commutator of the difference of the generators.

* `LatticeDynamics.exists_propagator`: existence of the propagator.
* `LatticeDynamics.propagator_unique`: uniqueness.
* `LatticeDynamics.hasDerivAt_map_propagator`: images under star homomorphisms.
* `LatticeDynamics.norm_conj_sub_le`: comparison of two evolutions.
-/

open Set
open scoped NNReal CStarAlgebra

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A]

/-- The derivative of a propagator: `-i D U`. -/
noncomputable def generatorField (D : ℝ → A) (t : ℝ) (x : A) : A := -(Complex.I • (D t * x))

/-- The generator field is Lipschitz in the point with the bound of the generator. -/
theorem lipschitzWith_generatorField {D : ℝ → A} {C : ℝ≥0} (hD : ∀ t, ‖D t‖ ≤ C) (t : ℝ) :
    LipschitzWith C (generatorField D t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm,
    show generatorField D t x - generatorField D t y = Complex.I • (D t * (y - x)) by
      simp only [generatorField, mul_sub, smul_sub]; abel,
    norm_smul, Complex.norm_I, one_mul, norm_sub_rev x y]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hD t) (norm_nonneg _))

/-- The norm of the unit of a C⋆-algebra is at most one. -/
theorem norm_one_le : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · simp [Subsingleton.elim (1 : A) 0]
  · exact CStarRing.norm_one.le

/-- An element with `x⋆ x = 1` has norm at most one. -/
theorem norm_le_one_of_star_mul_self {x : A} (h : star x * x = 1) : ‖x‖ ≤ 1 := by
  have h1 : ‖star x * x‖ = ‖x‖ * ‖x‖ := CStarRing.norm_star_mul_self
  rw [h] at h1
  nlinarith [norm_one_le (A := A), norm_nonneg x]

/-- A unitary has norm at most one. -/
theorem norm_le_one_of_mem_unitary {x : A} (h : x ∈ unitary A) : ‖x‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (Unitary.star_mul_self_of_mem h)

/-- Conjugation by a unitary does not increase the norm. -/
theorem norm_star_mul_mul_le {u : A} (h : u ∈ unitary A) (a : A) : ‖star u * a * u‖ ≤ ‖a‖ := by
  calc ‖star u * a * u‖ ≤ ‖star u * a‖ * ‖u‖ := norm_mul_le _ _
    _ ≤ ‖star u‖ * ‖a‖ * ‖u‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖a‖ * 1 := by
        gcongr
        · rw [norm_star]; exact norm_le_one_of_mem_unitary h
        · exact norm_le_one_of_mem_unitary h
    _ = ‖a‖ := by ring

/-- The adjoint of the derivative of a propagator. -/
theorem star_generatorField {D : ℝ → A} (hsa : ∀ t, IsSelfAdjoint (D t)) (t : ℝ) (x : A) :
    star (generatorField D t x) = Complex.I • (star x * D t) := by
  simp [generatorField, star_mul, (hsa t).star_eq]

/-- A star homomorphism carries solutions of the propagator equation to solutions. -/
theorem hasDerivAt_map_propagator {B : Type*} [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) {D U : ℝ → A}
    {D' : ℝ → B} {t : ℝ} (hD : f (D t) = D' t) (hU : HasDerivAt U (generatorField D t (U t)) t) :
    HasDerivAt (fun r => f (U r)) (generatorField D' t (f (U t))) t := by
  refine (({ f.toAlgHom.toLinearMap.restrictScalars ℝ with cont := map_continuous f } :
    A →L[ℝ] B).hasFDerivAt.comp_hasDerivAt t hU).congr_deriv ?_
  show f (generatorField D t (U t)) = _
  simp only [generatorField, map_neg, map_smul, map_mul, hD]

/-- The radial retraction onto the ball of radius two. -/
noncomputable def clampBall (x : A) : A := ((2 / max 2 ‖x‖ : ℝ) : ℂ) • x

/-- The retraction fixes the ball of radius two. -/
theorem clampBall_of_le {x : A} (h : ‖x‖ ≤ 2) : clampBall x = x := by
  simp [clampBall, max_eq_left h]

/-- The retraction lands in the ball of radius two. -/
theorem norm_clampBall_le (x : A) : ‖clampBall x‖ ≤ 2 := by
  have h2 : (0 : ℝ) < max 2 ‖x‖ := lt_max_of_lt_left two_pos
  rw [clampBall, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ h2]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le

/-- The retraction is Lipschitz with constant two. -/
theorem norm_clampBall_sub_le (x y : A) : ‖clampBall x - clampBall y‖ ≤ 2 * ‖x - y‖ := by
  set a := max 2 ‖x‖
  set b := max 2 ‖y‖
  have ha : 0 < a := lt_max_of_lt_left two_pos
  have hb : 0 < b := lt_max_of_lt_left two_pos
  have h1 : clampBall x - clampBall y
      = ((2 / a : ℝ) : ℂ) • (x - y) + ((2 / a - 2 / b : ℝ) : ℂ) • y := by
    simp only [clampBall, Complex.ofReal_sub, sub_smul, smul_sub]
    abel
  have hab : |2 / a - 2 / b| * ‖y‖ ≤ 2 / a * ‖x - y‖ := by
    rw [show 2 / a - 2 / b = 2 / (a * b) * (b - a) by field_simp, abs_mul,
      abs_of_pos (by positivity)]
    have h3 : |b - a| ≤ ‖x - y‖ := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    calc 2 / (a * b) * |b - a| * ‖y‖ ≤ 2 / (a * b) * ‖x - y‖ * b :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (le_max_right _ _)
            (norm_nonneg _) (by positivity)
      _ = 2 / a * ‖x - y‖ := by field_simp
  have h2a : 2 / a ≤ 1 := (div_le_one ha).2 (le_max_left _ _)
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h2a (norm_nonneg (x - y)), norm_nonneg (x - y)]

/-- A bounded continuous family of self-adjoint generators has a solution of `U' = -i D U` through
the unit, and this solution consists of unitaries. -/
theorem exists_unitary_solution {D : ℝ → A} {C : ℝ≥0} (hcont : Continuous D)
    (hsa : ∀ t, IsSelfAdjoint (D t)) (hD : ∀ t, ‖D t‖ ≤ C) :
    ∃ U : ℝ → A, U 0 = 1 ∧ (∀ t, U t ∈ unitary A) ∧
      ∀ t, HasDerivAt U (generatorField D t (U t)) t := by
  set v : ℝ → A → A := fun t x => generatorField D t (clampBall x)
  have hlip : ∀ t, LipschitzWith (C * 2) (v t) := fun t =>
    (lipschitzWith_generatorField hD t).comp
      (LipschitzWith.of_dist_le_mul fun x y => by
        simpa [dist_eq_norm] using norm_clampBall_sub_le x y)
  have hbd : ∀ t x, ‖v t x‖ ≤ ((C * 2 : ℝ≥0) : ℝ) := fun t x => by
    simp only [v, generatorField, norm_neg, norm_smul, Complex.norm_I, one_mul, NNReal.coe_mul,
      NNReal.coe_ofNat]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hD t) (norm_clampBall_le x) (norm_nonneg _) C.coe_nonneg)
  obtain ⟨U, hU0, hU⟩ := LipschitzFlow.exists_isSol hlip
    (fun x => ((hcont.mul continuous_const).const_smul Complex.I).neg) hbd 0 (1 : A)
  have h1 : ∀ t, star (U t) * U t = 1 := by
    have hd : ∀ t, HasDerivAt (fun t => star (U t) * U t) 0 t := fun t => by
      refine ((hU t).star.mul (hU t)).congr_deriv ?_
      simp [v, (hsa t).star_eq, generatorField, clampBall,
        mul_assoc, smul_smul]
    intro t
    rw [is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0,
      hU0]
    simp
  have hlin : ∀ t, HasDerivAt U (generatorField D t (U t)) t := fun t => by
    have := hU t
    rwa [show v t (U t) = generatorField D t (U t) by
      simp only [v, clampBall_of_le ((norm_le_one_of_star_mul_self (h1 t)).trans one_le_two)]]
      at this
  refine ⟨U, hU0, fun t => Unitary.mem_iff.2 ⟨h1 t, ?_⟩, hlin⟩
  have hw : ∀ t, LipschitzWith (2 * C) fun x : A => -(Complex.I • (D t * x - x * D t)) := fun t =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, show -(Complex.I • (D t * x - x * D t)) -
        -(Complex.I • (D t * y - y * D t)) = Complex.I • (D t * (y - x) - (y - x) * D t) by
          simp only [mul_sub, sub_mul, smul_sub]; abel, norm_smul, Complex.norm_I, one_mul,
        norm_sub_rev x y, NNReal.coe_mul, NNReal.coe_ofNat]
      refine (norm_sub_le _ _).trans ?_
      nlinarith [norm_mul_le (D t) (y - x), norm_mul_le (y - x) (D t), hD t,
        mul_le_mul_of_nonneg_right (hD t) (norm_nonneg (y - x))]
  have hp : LipschitzFlow.IsSol (fun t x => -(Complex.I • (D t * x - x * D t)))
      fun t => U t * star (U t) := fun t => by
    refine ((hlin t).mul (hlin t).star).congr_deriv ?_
    rw [star_generatorField hsa]
    simp only [generatorField, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub]
    abel
  have hone : LipschitzFlow.IsSol (fun t x => -(Complex.I • (D t * x - x * D t)))
      fun _ : ℝ => (1 : A) := fun t => by simpa using hasDerivAt_const t (1 : A)
  exact congrFun (hp.eq_of_eq hw hone (s := 0) (by simp [hU0])) t

/-- A bounded continuous family of self-adjoint generators has a unitary propagator `U s t`, the
solution in `t` of `U' = -i D U` with `U s s = 1`. -/
theorem exists_propagator {D : ℝ → A} {C : ℝ≥0} (hcont : Continuous D)
    (hsa : ∀ t, IsSelfAdjoint (D t)) (hD : ∀ t, ‖D t‖ ≤ C) :
    ∃ U : ℝ → ℝ → A, (∀ s, U s s = 1) ∧ (∀ s t, U s t ∈ unitary A) ∧
      (∀ s t, HasDerivAt (U s) (generatorField D t (U s t)) t) ∧
      (∀ r s t, U r t * U s r = U s t) ∧ Continuous fun p : ℝ × ℝ => U p.1 p.2 := by
  obtain ⟨V, hV0, hVu, hV⟩ := exists_unitary_solution hcont hsa hD
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun t => (hV t).continuousAt
  refine ⟨fun s t => V t * star (V s), fun s => Unitary.mul_star_self_of_mem (hVu s),
    fun s t => mul_mem (hVu t) (Unitary.star_mem (hVu s)), fun s t => ?_, fun r s t => ?_,
    (hVc.comp continuous_snd).mul (hVc.comp continuous_fst).star⟩
  · simpa [generatorField, smul_mul_assoc, neg_mul, mul_assoc] using (hV t).mul_const (star (V s))
  · rw [mul_assoc, ← mul_assoc (star (V r)), Unitary.star_mul_self_of_mem (hVu r), one_mul]

/-- Two solutions of `U' = -i D U` on an interval that agree at its left end agree on it. -/
theorem propagator_unique {D : ℝ → A} {C : ℝ≥0} (hD : ∀ t, ‖D t‖ ≤ C) {a b : ℝ} {U V : ℝ → A}
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (generatorField D t (U t)) (Icc a b) t)
    (hV : ∀ t ∈ Icc a b, HasDerivWithinAt V (generatorField D t (V t)) (Icc a b) t)
    (h0 : U a = V a) : EqOn U V (Icc a b) := by
  have hmem : ∀ t ∈ Ico a b, Icc a b ∈ nhdsWithin t (Ici t) := fun t ht =>
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)
  exact ODE_solution_unique (fun t => lipschitzWith_generatorField hD t)
    (fun t ht => (hU t ht).continuousWithinAt)
    (fun t ht => (hU t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem t ht))
    (fun t ht => (hV t ht).continuousWithinAt)
    (fun t ht => (hV t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem t ht)) h0

/-- The derivative of a conjugation `U⋆ X U` along a propagator. -/
theorem hasDerivAt_conj {D : ℝ → A} (hsa : ∀ t, IsSelfAdjoint (D t)) {U X : ℝ → A} {X' : A}
    {t : ℝ} (hU : HasDerivAt U (generatorField D t (U t)) t) (hX : HasDerivAt X X' t) :
    HasDerivAt (fun r => star (U r) * X r * U r)
      (star (U t) * (Complex.I • (D t * X t - X t * D t) + X') * U t) t := by
  refine ((hU.star.mul hX).mul hU).congr_deriv ?_
  rw [star_generatorField hsa, Pi.mul_apply]
  simp only [generatorField, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub,
    add_mul, mul_add, mul_sub, sub_mul]
  abel

/-- Two evolutions of the same element differ by at most the integral of the commutator of the
difference of the generators with the second evolution. -/
theorem norm_conj_sub_le {D D' : ℝ → A} (hc : Continuous D) (hc' : Continuous D')
    (hsa : ∀ t, IsSelfAdjoint (D t)) (hsa' : ∀ t, IsSelfAdjoint (D' t))
    {U U' : ℝ → ℝ → A} (hU1 : ∀ s, U s s = 1) (hUu : ∀ s t, U s t ∈ unitary A)
    (hU : ∀ s t, HasDerivAt (U s) (generatorField D t (U s t)) t)
    (hU'1 : ∀ s, U' s s = 1) (hU'u : ∀ s t, U' s t ∈ unitary A)
    (hU' : ∀ s t, HasDerivAt (U' s) (generatorField D' t (U' s t)) t)
    (hU'm : ∀ r s t, U' r t * U' s r = U' s t)
    (a : A) (s t : ℝ) (bound : ℝ → ℝ) (hb : Continuous bound)
    (h : ∀ r ∈ uIcc s t, ‖(D r - D' r) * (star (U' r t) * a * U' r t)
      - (star (U' r t) * a * U' r t) * (D r - D' r)‖ ≤ bound r) :
    ‖star (U s t) * a * U s t - star (U' s t) * a * U' s t‖ ≤ |∫ r in s..t, bound r| := by
  have hinv : ∀ r, U' r t = star (U' t r) := fun r => by
    have h1 := hU'm r t t
    rw [hU'1] at h1
    calc U' r t = U' r t * (U' t r * star (U' t r)) := by
          rw [Unitary.mul_star_self_of_mem (hU'u t r), mul_one]
      _ = star (U' t r) := by rw [← mul_assoc, h1, one_mul]
  set X : ℝ → A := fun r => U' t r * a * star (U' t r) with hX
  set f : ℝ → A := fun r => star (U s r) * X r * U s r with hf
  set f' : ℝ → A := fun r =>
    star (U s r) * (Complex.I • ((D r - D' r) * X r - X r * (D r - D' r))) * U s r with hf'
  have hd : ∀ r, HasDerivAt f (f' r) r := fun r => by
    have hX' : HasDerivAt X (-(Complex.I • (D' r * X r - X r * D' r))) r := by
      refine (((hU' t r).mul_const a).mul (hU' t r).star).congr_deriv ?_
      rw [star_generatorField hsa']
      simp only [hX, generatorField, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub]
      abel
    refine (hasDerivAt_conj hsa (hU s r) hX').congr_deriv ?_
    simp only [hf', sub_mul, mul_sub, smul_sub, add_mul, mul_add, neg_sub]
    abel
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun r =>
    (((hU' t r).mul_const a).mul (hU' t r).star).continuousAt
  have hUc : Continuous (U s) := continuous_iff_continuousAt.2 fun r => (hU s r).continuousAt
  have hcont' : Continuous f' :=
    ((hUc.star.mul ((((hc.sub hc').mul hXc).sub (hXc.mul (hc.sub hc'))).const_smul
      Complex.I)).mul hUc)
  have hft : f t = star (U s t) * a * U s t := by simp [hf, hX, hU'1]
  have hfs : f s = star (U' s t) * a * U' s t := by simp [hf, hX, hU1, hinv s]
  rw [← hft, ← hfs,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (hcont'.intervalIntegrable s t)]
  refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ (hb.intervalIntegrable s t)
  refine (MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
  refine (norm_star_mul_mul_le (hUu s r) _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul,
    show X r = star (U' r t) * a * U' r t by rw [hinv r, star_star]]
  exact h r (uIoc_subset_uIcc hr)

end LatticeDynamics
