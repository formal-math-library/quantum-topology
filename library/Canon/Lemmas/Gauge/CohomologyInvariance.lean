/-
Gauge invariance of the cohomology of the covariant derivative complex.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz

/-!
# Gauge invariance of the cohomology of the covariant derivative complex

Let the gauge transformation `g` carry the connection `A` to `A' = g⁻¹ A g + g⁻¹ dg`.  The
covariant exterior derivative is covariant: `d_{A'} (g⁻¹ η g) = g⁻¹ (d_A η) g` for every smooth
form `η`.  Hence `η ↦ g⁻¹ η g` is an isomorphism of the covariant derivative complexes, and the
cohomology `H^k(M, d_A)` depends, up to isomorphism, only on the gauge equivalence class of `A`,
in every degree `k`.

## Main definitions

* `Gauge.conjForm u w η`: the form `u η w`.
* `Gauge.Conjugates u w A A'`: the functions `u` and `w`, inverse to each other, conjugate the
  connection `A` to `A' = u A w + u dw`, up to central elements of the algebra.
* `Gauge.GaugeTransformation.twistedCohomologyEquiv`: the isomorphism of the cohomologies.

## Main results

* `Gauge.covariantExtDeriv_conjForm`: `d_{A'} (u η w) = u (d_A η) w`.
* `Gauge.GaugeTransformation.covariantExtDeriv_conjForm`: the same for a gauge transformation.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A ring identity behind the gauge invariance of the covariant exterior derivative: the sum
over the vectors of the terms of `d (u η w) + [A' ∧ u η w]`, for `A' = u A w + u dw` and
`du = -u dw u`, is `u (dη + [A ∧ η]) w`. -/
theorem conj_sum_identity {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (ε : ι → ℤ) (u w : R)
    (hwu : w * u = 1) (a δ e : ι → R) (c : R) :
    ∑ i ∈ s, ε i • (u * e i * δ i) + (∑ i ∈ s, ε i • (-(u * δ i * u) * e i) + u * c) * w +
        ∑ i ∈ s, ε i • ((u * a i * w + u * δ i) * (u * e i * w) -
          u * e i * w * (u * a i * w + u * δ i)) =
      u * (c + ∑ i ∈ s, ε i • (a i * e i - e i * a i)) * w := by
  have key : ∀ i, u * e i * δ i + -(u * δ i * u) * e i * w +
      ((u * a i * w + u * δ i) * (u * e i * w) - u * e i * w * (u * a i * w + u * δ i)) =
      u * (a i * e i - e i * a i) * w := by
    intro i
    have h1 : u * a i * w * (u * e i * w) = u * a i * e i * w := by
      rw [mul_assoc (u * a i), ← mul_assoc w, ← mul_assoc w, hwu, one_mul, ← mul_assoc]
    have h2 : u * e i * w * (u * a i * w) = u * e i * a i * w := by
      rw [mul_assoc (u * e i), ← mul_assoc w, ← mul_assoc w, hwu, one_mul, ← mul_assoc]
    have h3 : u * e i * w * (u * δ i) = u * e i * δ i := by
      rw [mul_assoc (u * e i), ← mul_assoc w, hwu, one_mul]
    rw [add_mul, mul_add, h1, h2, h3]
    noncomm_ring
  rw [add_mul, Finset.sum_mul, mul_add, add_mul (u * c), Finset.mul_sum, Finset.sum_mul]
  simp only [smul_mul_assoc, mul_smul_comm]
  have hr : ∀ S₁ S₂ S₃ X : R, S₁ + (S₂ + X) + S₃ = X + (S₁ + S₂ + S₃) := fun _ _ _ _ => by abel
  rw [hr]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, ← smul_add, key]

/-- The form `u η w`: the values of the form `η` multiplied on the left by the function `u` and
on the right by the function `w`. -/
def conjForm (u w : M → 𝔸) {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸 := fun x =>
  ((ContinuousLinearMap.mul ℝ 𝔸).flip (w x)).compContinuousAlternatingMap
    ((ContinuousLinearMap.mul ℝ 𝔸 (u x)).compContinuousAlternatingMap (η x))

omit [IsManifold I ∞ M] in
/-- The values of the form `u η w`. -/
theorem conjForm_apply (u w : M → 𝔸) {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸)
    (x : M) (v : Fin k → TangentSpace I x) : conjForm u w η x v = u x * η x v * w x :=
  rfl

/-- The form `u η w` is smooth when `u`, `w` and `η` are. -/
theorem isSmoothForm_conjForm {u w : M → 𝔸} (hu : ContMDiff I 𝓘(ℝ, 𝔸) ∞ u)
    (hw : ContMDiff I 𝓘(ℝ, 𝔸) ∞ w) {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸}
    (hη : Manifold.IsSmoothForm I η) : Manifold.IsSmoothForm I (conjForm u w η) :=
  Manifold.IsSmoothForm.bilinear_comp (ContinuousLinearMap.mul ℝ 𝔸).flip hw
    (Manifold.IsSmoothForm.bilinear_comp (ContinuousLinearMap.mul ℝ 𝔸) hu hη)

omit [IsManifold I ∞ M] in
/-- The derivative of the inverse: if `u w = 1` and `w u = 1`, then `du = -u dw u`. -/
theorem mfderiv_eq_neg_mul_mfderiv_mul {u w : M → 𝔸} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x) (hw : MDifferentiableAt I 𝓘(ℝ, 𝔸) w x)
    (huw : ∀ y, u y * w y = 1) (hwu : ∀ y, w y * u y = 1) (a : TangentSpace I x) :
    NormedSpace.fromTangentSpace (u x) (mfderiv I 𝓘(ℝ, 𝔸) u x a) =
      -(u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x a) * u x) := by
  have d1 := hu.hasMFDerivAt.mul' hw.hasMFDerivAt
  have hid : u * w = fun _ => (1 : 𝔸) := funext huw
  rw [hid] at d1
  have d2 : HasMFDerivAt I 𝓘(ℝ, 𝔸) (fun _ : M => (1 : 𝔸)) x
      (0 : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, 𝔸) (1 : 𝔸)) := hasMFDerivAt_const 1 x
  have hder := congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L a) (d1.mfderiv.symm.trans d2.mfderiv)
  have hder' : u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x a) +
      NormedSpace.fromTangentSpace (u x) (mfderiv I 𝓘(ℝ, 𝔸) u x a) * w x = 0 := hder
  have h1 := congrArg (fun X => X * u x) (eq_neg_of_add_eq_zero_right hder')
  simp only [mul_assoc, hwu, mul_one, neg_mul] at h1
  rw [h1, mul_assoc]

/-- The value of the commutator. -/
theorem commutator_apply_apply (X Y : 𝔸) : commutator 𝔸 X Y = X * Y - Y * X :=
  rfl

/-- If `a - b` commutes with `z`, the brackets of `a` and of `b` with `z` agree. -/
theorem mul_sub_mul_eq_of_commute_sub {R : Type*} [Ring R] {a b z : R} (h : Commute (a - b) z) :
    a * z - z * a = b * z - z * b := by
  have h1 : a * z - b * z = z * a - z * b := by
    rw [← sub_mul, ← mul_sub]
    exact h.eq
  have h2 : a * z - z * a - (b * z - z * b) = a * z - b * z - (z * a - z * b) := by abel
  rw [← sub_eq_zero, h2, sub_eq_zero]
  exact h1

/-- Gauge covariance of the covariant exterior derivative: if `u w = 1 = w u` and
`A' = u A w + u dw` up to central elements of the algebra, then `d_{A'} (u η w) = u (d_A η) w`
for every smooth form `η`. -/
theorem covariantExtDeriv_conjForm {u w : M → 𝔸} (hu : ContMDiff I 𝓘(ℝ, 𝔸) ∞ u)
    (hw : ContMDiff I 𝓘(ℝ, 𝔸) ∞ w) (huw : ∀ x, u x * w x = 1) (hwu : ∀ x, w x * u x = 1)
    {A A' : Connection I M G}
    (hA : ∀ (x : M) (v : TangentSpace I x) (Y : 𝔸), Commute (A' x ![v] - (u x * A x ![v] * w x +
      u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v))) Y)
    {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸}
    (hη : Manifold.IsSmoothForm I η) :
    A'.covariantExtDeriv (conjForm u w η) = conjForm u w (A.covariantExtDeriv η) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hux : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x := (hu x).mdifferentiableAt (by simp)
  have hwx : MDifferentiableAt I 𝓘(ℝ, 𝔸) w x := (hw x).mdifferentiableAt (by simp)
  have hη₁ : Manifold.IsSmoothForm I
      (fun y => (ContinuousLinearMap.mul ℝ 𝔸 (u y)).compContinuousAlternatingMap (η y)) :=
    Manifold.IsSmoothForm.bilinear_comp (ContinuousLinearMap.mul ℝ 𝔸) hu hη
  have h1 := Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ 𝔸) hux
    (hη.differentiableWithinAt x) v
  have h2 := Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ 𝔸).flip hwx
    (hη₁.differentiableWithinAt x) v
  have e1 : Manifold.extDeriv I (conjForm u w η) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (u x * η x (Fin.removeNth i v) *
          NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i))) +
        (∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
            (-(u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)) * u x) *
              η x (Fin.removeNth i v)) +
          u x * Manifold.extDeriv I η x v) * w x := by
    refine h2.trans ?_
    refine congrArg₂ (· + ·) rfl (congrArg (fun X : 𝔸 => X * w x) (h1.trans ?_))
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
    rw [← mfderiv_eq_neg_mul_mfderiv_mul hux hwx huw hwu (v i)]
    rfl
  have e2 : Manifold.wedgeOne I (commutator 𝔸) A'.toFun (conjForm u w η) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        ((u x * A x ![v i] * w x +
            u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i))) *
          (u x * η x (Fin.removeNth i v) * w x) -
        u x * η x (Fin.removeNth i v) * w x * (u x * A x ![v i] * w x +
          u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)))) := by
    refine (Manifold.wedgeOne_apply (commutator 𝔸) A'.toFun (conjForm u w η) x v).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [commutator_apply_apply, conjForm_apply]
    exact congrArg (fun X : 𝔸 => (-1 : ℤ) ^ (i : ℕ) • X) (mul_sub_mul_eq_of_commute_sub (hA x (v i) _))
  have e3 : conjForm u w (A.covariantExtDeriv η) x v =
      u x * (Manifold.extDeriv I η x v + ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        (A x ![v i] * η x (Fin.removeNth i v) - η x (Fin.removeNth i v) * A x ![v i])) * w x := by
    rw [conjForm_apply]
    refine congrArg (fun X : 𝔸 => u x * X * w x) ?_
    exact congrArg (fun X : 𝔸 => Manifold.extDeriv I η x v + X)
      (Manifold.wedgeOne_apply (commutator 𝔸) A.toFun η x v)
  refine (congrArg₂ (fun X Y : 𝔸 => X + Y) e1 e2).trans (Eq.trans ?_ e3.symm)
  exact conj_sum_identity Finset.univ (fun i : Fin (k + 1) => (-1 : ℤ) ^ (i : ℕ)) (u x) (w x)
    (hwu x) (fun i => A x ![v i])
    (fun i => NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)))
    (fun i => η x (Fin.removeNth i v)) (Manifold.extDeriv I η x v)

/-- The functions `u` and `w` conjugate the connection `A` to the connection `A'`: they are
smooth and inverse to each other, `A' = u A w + u dw` up to central elements of the algebra, which
the bracket does not see, and `X ↦ u X w` preserves the span of the Lie algebra. -/
structure Conjugates (u w : M → 𝔸) (A A' : Connection I M G) : Prop where
  /-- The function `u` is smooth. -/
  contMDiff_left : ContMDiff I 𝓘(ℝ, 𝔸) ∞ u
  /-- The function `w` is smooth. -/
  contMDiff_right : ContMDiff I 𝓘(ℝ, 𝔸) ∞ w
  /-- The product `u w` is one. -/
  mul_eq_one : ∀ x, u x * w x = 1
  /-- The product `w u` is one. -/
  mul_eq_one' : ∀ x, w x * u x = 1
  /-- The connection `A'` is `u A w + u dw`, up to central elements of the algebra. -/
  carries : ∀ (x : M) (v : TangentSpace I x) (Y : 𝔸), Commute (A' x ![v] - (u x * A x ![v] * w x +
    u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v))) Y
  /-- Conjugation by `u` preserves the span of the Lie algebra. -/
  mem_span : ∀ x, ∀ X ∈ Submodule.span ℝ (lieAlgebra G),
    u x * X * w x ∈ Submodule.span ℝ (lieAlgebra G)

/-- If `u` and `w` conjugate `A` to `A'`, and conjugation by `w` preserves the span of the Lie
algebra, then `w` and `u` conjugate `A'` to `A`. -/
theorem Conjugates.symm {u w : M → 𝔸} {A A' : Connection I M G} (h : Conjugates u w A A')
    (hmem : ∀ x, ∀ X ∈ Submodule.span ℝ (lieAlgebra G),
      w x * X * u x ∈ Submodule.span ℝ (lieAlgebra G)) : Conjugates w u A' A where
  contMDiff_left := h.contMDiff_right
  contMDiff_right := h.contMDiff_left
  mul_eq_one := h.mul_eq_one'
  mul_eq_one' := h.mul_eq_one
  carries x v Y := by
    have hux : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x := (h.contMDiff_left x).mdifferentiableAt (by simp)
    have hwx : MDifferentiableAt I 𝓘(ℝ, 𝔸) w x := (h.contMDiff_right x).mdifferentiableAt (by simp)
    have h1 := h.mul_eq_one' x
    have hz := h.carries x v
    have hzw := (hz (w x)).eq
    have e : A x ![v] - (w x * A' x ![v] * u x +
        w x * NormedSpace.fromTangentSpace (u x) (mfderiv I 𝓘(ℝ, 𝔸) u x v)) =
        -(A' x ![v] - (u x * A x ![v] * w x +
          u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v))) := by
      have e1 : w x * A' x ![v] * u x = A' x ![v] - (u x * A x ![v] * w x +
          u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v)) +
          (A x ![v] + NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v) * u x) := by
        have e2 : w x * A' x ![v] = w x * (A' x ![v] - (u x * A x ![v] * w x +
            u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v))) +
            w x * (u x * A x ![v] * w x +
              u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v)) := by
          rw [← mul_add, sub_add_cancel]
        rw [e2, ← hzw, add_mul, mul_assoc _ (w x) (u x), h1, mul_one]
        congr 1
        simp only [mul_add, add_mul, ← mul_assoc, h1, one_mul]
        simp only [mul_assoc, h1, mul_one]
      rw [e1, mfderiv_eq_neg_mul_mfderiv_mul hux hwx h.mul_eq_one h.mul_eq_one' v]
      simp only [mul_neg, ← mul_assoc, h1, one_mul]
      abel
    rw [e]
    exact (hz Y).neg_left
  mem_span := hmem

variable {u w : M → 𝔸} {A A' : Connection I M G}

/-- If `u` and `w` conjugate `A` to `A'`, the form `u η w` is a smooth form with values in the
Lie algebra when `η` is. -/
theorem Conjugates.conjForm_mem (h : Conjugates u w A A') {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} (hη : η ∈ lieAlgebraForms I M G k) :
    conjForm u w η ∈ lieAlgebraForms I M G k :=
  ⟨isSmoothForm_conjForm h.contMDiff_left h.contMDiff_right hη.1,
    fun x v => h.mem_span x _ (hη.2 x v)⟩

/-- If `u` and `w` conjugate `A` to `A'`, then `d_{A'} (u η w) = u (d_A η) w` for every smooth
form `η`. -/
theorem Conjugates.covariantExtDeriv_conjForm (h : Conjugates u w A A') {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} (hη : Manifold.IsSmoothForm I η) :
    A'.covariantExtDeriv (conjForm u w η) = conjForm u w (A.covariantExtDeriv η) :=
  Gauge.covariantExtDeriv_conjForm h.contMDiff_left h.contMDiff_right h.mul_eq_one h.mul_eq_one'
    h.carries hη

omit [IsManifold I ∞ M] in
/-- The form `u η w` depends additively on `η`. -/
theorem conjForm_add (u w : M → 𝔸) {k : ℕ}
    (η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    conjForm u w (η + η') = conjForm u w η + conjForm u w η' := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  change u x * (η x v + η' x v) * w x = u x * η x v * w x + u x * η' x v * w x
  rw [mul_add, add_mul]

omit [IsManifold I ∞ M] in
/-- The form `u η w` depends homogeneously on `η`. -/
theorem conjForm_smul (u w : M → 𝔸) {k : ℕ} (c : ℝ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    conjForm u w (c • η) = c • conjForm u w η := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  change u x * (c • η x v) * w x = c • (u x * η x v * w x)
  rw [mul_smul_comm, smul_mul_assoc]

omit [IsManifold I ∞ M] in
/-- The form `u 0 w` is zero. -/
theorem conjForm_zero (u w : M → 𝔸) {k : ℕ} :
    conjForm u w (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  change u x * 0 * w x = 0
  rw [mul_zero, zero_mul]

omit [IsManifold I ∞ M] in
/-- If `w u = 1`, the form `w (u η w) u` is `η`. -/
theorem conjForm_conjForm {u w : M → 𝔸} (hwu : ∀ x, w x * u x = 1) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    conjForm w u (conjForm u w η) = η := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  change w x * (u x * η x v * w x) * u x = η x v
  rw [mul_assoc (u x), ← mul_assoc (w x), hwu, one_mul, mul_assoc, hwu, mul_one]

/-- If `u` and `w` conjugate `A` to `A'`, the map `η ↦ u η w` from the closed forms of the
covariant derivative complex of `A` to those of `A'`. -/
def Conjugates.kerMap (h : Conjugates u w A A') (k : ℕ) :
    LinearMap.ker (A.covariantExtDerivLinear k) →ₗ[ℝ]
      LinearMap.ker (A'.covariantExtDerivLinear k) where
  toFun η := ⟨⟨conjForm u w η.1.1, h.conjForm_mem η.1.2⟩, by
    rw [LinearMap.mem_ker]
    change A'.covariantExtDeriv (conjForm u w η.1.1) = 0
    have h0 : A.covariantExtDeriv η.1.1 = 0 := LinearMap.mem_ker.mp η.2
    rw [h.covariantExtDeriv_conjForm η.1.2.1, h0, conjForm_zero]⟩
  map_add' η η' := Subtype.ext (Subtype.ext (conjForm_add u w η.1.1 η'.1.1))
  map_smul' c η := Subtype.ext (Subtype.ext (conjForm_smul u w c η.1.1))

/-- If `u` and `w` conjugate `A` to `A'`, the map induced by `η ↦ u η w` from the cohomology of
the covariant derivative complex of `A` to that of `A'`. -/
def Conjugates.cohomologyMap (h : Conjugates u w A A') (k : ℕ) :
    A.twistedCohomology k →ₗ[ℝ] A'.twistedCohomology k :=
  Submodule.mapQ _ _ (h.kerMap k) (by
    intro η hη
    cases k with
    | zero =>
      have h0 : η.1.1 = 0 := (Submodule.mem_bot ℝ).mp hη
      refine (Submodule.mem_bot ℝ).mpr ?_
      change conjForm u w η.1.1 = 0
      rw [h0, conjForm_zero]
    | succ k =>
      obtain ⟨ζ, hζ⟩ := hη
      exact ⟨⟨conjForm u w ζ.1, h.conjForm_mem ζ.2⟩,
        (h.covariantExtDeriv_conjForm ζ.2.1).trans (congrArg (conjForm u w) hζ)⟩)

/-- If `u` and `w` conjugate `A` to `A'` and `w` and `u` conjugate `A'` to `A`, the map
`η ↦ u η w` induces a linear isomorphism from the cohomology of the covariant derivative complex
of `A` onto that of `A'`. -/
def Conjugates.cohomologyEquiv (h : Conjugates u w A A') (h' : Conjugates w u A' A) (k : ℕ) :
    A.twistedCohomology k ≃ₗ[ℝ] A'.twistedCohomology k :=
  LinearEquiv.ofLinearMap (h.cohomologyMap k) (h'.cohomologyMap k)
    (LinearMap.ext fun x => by
      obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg _ (Subtype.ext (Subtype.ext
        (conjForm_conjForm h.mul_eq_one η.1.1))))
    (LinearMap.ext fun x => by
      obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg _ (Subtype.ext (Subtype.ext
        (conjForm_conjForm h.mul_eq_one' η.1.1))))

/-- Conjugation by an invertible element of `G` whose inverse lies in `G` preserves the span of
the Lie algebra of `G`. -/
theorem mul_mul_inverse_mem_span_lieAlgebra [CompleteSpace 𝔸] {a : 𝔸} (ha : a ∈ G)
    (hu : IsUnit a) (ha' : Ring.inverse a ∈ G) {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    a * X * Ring.inverse a ∈ Submodule.span ℝ (lieAlgebra G) := by
  obtain ⟨b, rfl⟩ := hu
  rw [Ring.inverse_unit] at ha' ⊢
  exact units_conj_mem_span_lieAlgebra b ha ha' hX

/-- Conjugation by the inverse of an invertible element of `G` whose inverse lies in `G`
preserves the span of the Lie algebra of `G`. -/
theorem inverse_mul_mul_mem_span_lieAlgebra [CompleteSpace 𝔸] {a : 𝔸} (ha : a ∈ G)
    (hu : IsUnit a) (ha' : Ring.inverse a ∈ G) {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    Ring.inverse a * X * a ∈ Submodule.span ℝ (lieAlgebra G) := by
  obtain ⟨b, rfl⟩ := hu
  rw [Ring.inverse_unit] at ha' ⊢
  have h := units_conj_mem_span_lieAlgebra b⁻¹ ha' (by rwa [inv_inv]) hX
  rwa [inv_inv] at h

/-- A gauge transformation `g` carrying `A` to `A'`, where `G` is a group, gives functions
conjugating `A` to `A'`: the inverse of `g` and `g`. -/
theorem GaugeTransformation.conjugates [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) (g : GaugeTransformation I M G)
    {A A' : Connection I M G} (hc : g.Carries A A') :
    Conjugates (fun x => Ring.inverse (g x)) g.toFun A A' where
  contMDiff_left x := by
    obtain ⟨b, hb⟩ := (hG _ (g.mem' x)).1
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (g.toFun x) := by
      rw [← hb]
      exact contDiffAt_ringInverse ℝ b
    exact h1.comp_contMDiffAt (g.smooth' x)
  contMDiff_right := g.smooth'
  mul_eq_one x := Ring.inverse_mul_cancel _ (hG _ (g.mem' x)).1
  mul_eq_one' x := Ring.mul_inverse_cancel _ (hG _ (g.mem' x)).1
  carries x v Y := by
    have e : A' x ![v] - (Ring.inverse (g x) * A x ![v] * g x + Ring.inverse (g x) *
        NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v)) = 0 :=
      sub_eq_zero.mpr (hc x v)
    exact e ▸ Commute.zero_left Y
  mem_span x _ hX :=
    inverse_mul_mul_mem_span_lieAlgebra (g.mem' x) (hG _ (g.mem' x)).1 (hG _ (g.mem' x)).2 hX

/-- A gauge transformation `g` carrying `A` to `A'`, where `G` is a group, gives functions
conjugating `A'` to `A`: `g` and its inverse. -/
theorem GaugeTransformation.conjugates_symm [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) (g : GaugeTransformation I M G)
    {A A' : Connection I M G} (hc : g.Carries A A') :
    Conjugates g.toFun (fun x => Ring.inverse (g x)) A' A :=
  (g.conjugates hG hc).symm fun x _ hX =>
    mul_mul_inverse_mem_span_lieAlgebra (g.mem' x) (hG _ (g.mem' x)).1 (hG _ (g.mem' x)).2 hX

/-- Gauge covariance of the covariant exterior derivative: if the gauge transformation `g`
carries `A` to `A'`, where `G` is a group, then `d_{A'} (g⁻¹ η g) = g⁻¹ (d_A η) g` for every
smooth form `η`. -/
theorem GaugeTransformation.covariantExtDeriv_conjForm [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) (g : GaugeTransformation I M G)
    {A A' : Connection I M G} (hc : g.Carries A A') {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} (hη : Manifold.IsSmoothForm I η) :
    A'.covariantExtDeriv (conjForm (fun x => Ring.inverse (g x)) g.toFun η) =
      conjForm (fun x => Ring.inverse (g x)) g.toFun (A.covariantExtDeriv η) :=
  (g.conjugates hG hc).covariantExtDeriv_conjForm hη

/-- If the gauge transformation `g` carries `A` to `A'`, where `G` is a group, the map
`η ↦ g⁻¹ η g` induces a linear isomorphism from the cohomology of the covariant derivative
complex of `A` onto that of `A'`, in every degree. -/
def GaugeTransformation.twistedCohomologyEquiv [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) (g : GaugeTransformation I M G)
    {A A' : Connection I M G} (hc : g.Carries A A') (k : ℕ) :
    A.twistedCohomology k ≃ₗ[ℝ] A'.twistedCohomology k :=
  (g.conjugates hG hc).cohomologyEquiv (g.conjugates_symm hG hc) k

end Gauge

end
