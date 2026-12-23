/-
The integral of the Chern–Simons three-form for explicit connections over Euclidean three-space and
over the flat three-torus, and its first variation on the torus.
-/
import Canon.Lemmas.Gauge.ChernSimons.VectorSpace
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Canon.Lemmas.Gauge.SU2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# The Chern–Simons form over Euclidean three-space and over the three-torus

On `ℝᵐ` with its standard orientation, the integral `Manifold.integral` of a continuous form of
top degree with compact support is the Lebesgue integral of its coefficient on the standard
basis (`Manifold.integral_euclidean_of_continuous`).

Over `ℝ³` with its standard orientation, this file integrates the form
`Re trace (A ∧ dA + κ A ∧ A ∧ A)` for two families of connections with compact support, for a
smooth function `χ` with compact support:

* `A = χ (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` with constant matrices `Xᵢ`, where only the cubic term
  contributes: the integral is `3 κ Re trace (X₀ (X₁ X₂ - X₂ X₁)) ∫ χ ^ 3`
  (`Gauge.integral_csForm_smulLinear`);
* `A = χ (dx₀ + x₂ dx₁) X` with one matrix `X`, where only the quadratic term contributes: the
  integral is `-Re trace (X X) ∫ χ ^ 2` (`Gauge.integral_csForm_smulAbelian`).

It also provides concrete data for these families:

* smooth functions with compact support whose square or cube has a prescribed integral
  (`Gauge.exists_contDiff_integral_sq_eq`, `Gauge.exists_contDiff_integral_cube_eq`);
* the linear map `Gauge.su2Linear` from `ℝ³` onto the Lie algebra of `SU(2)`, for which the
  integral of the form, `A = χ (I dx₀ + J dx₁ + K dx₂)`, is `-12 κ ∫ χ ^ 3`
  (`Gauge.integral_csForm_su2`);
* the `1 × 1` matrix `i`, for which `Re trace (i i) = -1` (`Gauge.reTrace_I_mul_I`), so that
  the integral of the form, `A = χ (dx₀ + x₂ dx₁) i`, is `∫ χ ^ 2`;
* flat `SU(2)`-connections over `ℝ³` whose Chern–Simons form has any prescribed integral
  (`Gauge.exists_connection_isFlat_integral_csForm`): connections in coordinates
  (`Gauge.Connection.ofSU2Form`), the zero-curvature equation in coordinates
  (`Gauge.Connection.isFlat_ofSU2Form`) and the connection with Euler angles
  (`Gauge.Connection.eulerAngles`).

Over the flat torus `ℝ³ / ℤ³`, a closed three-manifold, forms are computed through their
pull-backs to `ℝ³` (`Gauge.Connection.pullbackFlatTorus`, `Gauge.integral_csForm_flatTorus`):

* for the connection `X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients
  (`Gauge.Connection.flatTorusLinear`), which is flat exactly when the `Xᵢ` commute, the integral
  of the form is `3 κ Re trace (X₀ (X₁ X₂ - X₂ X₁))` (`Gauge.integral_csForm_flatTorusLinear`);
* the first variation: for connections `A + t B` the derivative at `t = 0` of the integral of
  the Chern–Simons form is `2 ∫ Re trace (B ∧ F)`, with `F` the curvature of `A`
  (`Gauge.hasDerivAt_integral_csForm_flatTorus_curvature`); the proof integrates by parts on the
  torus (`Gauge.setIntegral_unitCube_reTrace_wedge_extDeriv`).
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- **Integration on Euclidean space.**  The integral over `ℝᵐ`, with its standard orientation,
of a continuous form `α` of degree `m` with compact support is the Lebesgue integral of the
coefficient of `α` on the standard basis: `∫ f dx₁ ∧ ⋯ ∧ dxₘ = ∫ f`. -/
theorem integral_euclidean_of_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) {α : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin m]→L[ℝ] F}
    (hα : Continuous α) (hc : HasCompactSupport α) :
    integral (𝓡 m) (Orientation.euclidean m) α =
      ∫ x, α x (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  unfold integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  exact chartSum_euclidean m hα hc (Module.finBasis ℝ (EuclideanSpace ℝ (Fin m)))
    (chartPartition (𝓡 m) (EuclideanSpace ℝ (Fin m))).1.toPartitionOfUnity id

/-- **Integration on the flat torus.**  The integral over the torus `ℝᵐ / ℤᵐ`, with its standard
orientation, of a form `α` of degree `m` whose pull-back to `ℝᵐ` is continuous is the Lebesgue
integral over the unit cube of the coefficient of the pull-back on the standard basis. -/
theorem integral_flatTorus_of_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) {α : (q : FlatTorus m) → TangentSpace (𝓡 m) q [⋀^Fin m]→L[ℝ] F}
    (hα : Continuous (FlatTorus.pullback α)) :
    integral (𝓡 m) (FlatTorus.orientation m) α =
      ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        FlatTorus.pullback α z (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  unfold integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  exact chartSum_flatTorus m hα (Module.finBasis ℝ (EuclideanSpace ℝ (Fin m)))
    (chartPartition (𝓡 m) (FlatTorus m)).1.toPartitionOfUnity id
    (chartPartition_isSubordinate (𝓡 m))

end Manifold

namespace Gauge

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- A connection over a normed space is determined by its form. -/
theorem Connection.eq_of_toFun_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {A B : Connection I M G} (h : A.toFun = B.toFun) :
    A = B := by
  cases A
  cases B
  cases h
  rfl

/-- A connection is determined by the values of its form on tangent vectors. -/
theorem Connection.ext_of_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {A B : Connection I M G}
    (h : ∀ (x : M) (v : TangentSpace I x), A x ![v] = B x ![v]) : A = B := by
  refine Connection.eq_of_toFun_eq (funext fun x => ContinuousAlternatingMap.ext fun w => ?_)
  have hw : w = ![w 0] := by
    funext i
    fin_cases i
    rfl
  rw [hw]
  exact h x (w 0)

/-- The multiple `c A` of a connection `A` by a real number `c`. -/
def Connection.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} (c : ℝ) (A : Connection I M G) : Connection I M G where
  toFun := c • A.toFun
  smooth' := A.smooth'.const_smul c
  mem_lieAlgebra' := fun x v => smul_mem_lieAlgebra (A.mem_lieAlgebra' x v) c

/-- The standard frame of `ℝ³`. -/
theorem single_eq_vecCons :
    (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] :=
  eq_vecCons_three _

section Scaling

variable (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (ha : ContDiff ℝ ∞ a) (hG : ∀ x v, a x v ∈ lieAlgebra G)
  (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)

/-- The product of a connection by a function with compact support has compact support. -/
theorem Connection.hasCompactSupport_smulOfContDiff (hc : HasCompactSupport χ) :
    HasCompactSupport (α := EuclideanSpace ℝ (Fin 3))
      (β := EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (Connection.smulOfContDiff a ha hG χ hχ).toFun := by
  refine hc.mono fun x hx => ?_
  intro h0
  apply hx
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (χ x • a x) (v 0) = 0
  rw [h0, zero_smul]
  rfl

/-- **The integral of the Chern–Simons form of `χ A`.**  Let `A` be a connection over `ℝ³` for
which the forms `Re trace (A ∧ dA)` and `Re trace (A ∧ A ∧ A)` have constant coefficients `q`
and `c` on the standard frame, and let `χ` be a smooth function with compact support.  Then
the integral of `Re trace (B ∧ dB + κ B ∧ B ∧ B)` for `B = χ A` is
`q ∫ χ ^ 2 + κ c ∫ χ ^ 3`. -/
theorem integral_csForm_smulOfContDiff (hc : HasCompactSupport χ) (κ q c : ℝ)
    (hq : ∀ x, (Connection.ofContDiff a ha hG).quadForm x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = q)
    (hcub : ∀ x, (Connection.ofContDiff a ha hG).cubicForm x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = c) :
    Manifold.integral (𝓡 3) (Manifold.Orientation.euclidean 3)
        ((Connection.smulOfContDiff a ha hG χ hχ).csForm κ) =
      q * (∫ x, χ x ^ 2) + κ * c * ∫ x, χ x ^ 3 := by
  rw [Manifold.integral_euclidean_of_continuous 3
    (Connection.continuous_csForm κ (Connection.smulOfContDiff a ha hG χ hχ))
    (Connection.hasCompactSupport_csForm κ _
      (Connection.hasCompactSupport_smulOfContDiff a ha hG χ hχ hc))]
  have h2 : Integrable fun x => χ x ^ 2 :=
    (hχ.continuous.pow 2).integrable_of_hasCompactSupport
      (hc.mono fun x hx h0 => hx (by simp [h0]))
  have h3 : Integrable fun x => χ x ^ 3 :=
    (hχ.continuous.pow 3).integrable_of_hasCompactSupport
      (hc.mono fun x hx h0 => hx (by simp [h0]))
  have hpt : ∀ x, (Connection.smulOfContDiff a ha hG χ hχ).csForm κ x
      (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) =
        q * χ x ^ 2 + κ * c * χ x ^ 3 := by
    intro x
    rw [single_eq_vecCons]
    refine (congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ =>
      ζ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1])
      (Connection.csForm_smulOfContDiff a ha hG χ hχ κ x)).trans ?_
    show χ x ^ 2 * (Connection.ofContDiff a ha hG).quadForm x
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] +
      (κ * χ x ^ 3) * (Connection.ofContDiff a ha hG).cubicForm x
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = _
    rw [hq x, hcub x]
    ring
  calc ∫ x, (Connection.smulOfContDiff a ha hG χ hχ).csForm κ x
        (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))
      = ∫ x, (q * χ x ^ 2 + κ * c * χ x ^ 3) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = q * (∫ x, χ x ^ 2) + κ * c * ∫ x, χ x ^ 3 := by
        rw [integral_add (h2.const_mul q) (h3.const_mul (κ * c)), integral_const_mul,
          integral_const_mul]

end Scaling

section Linear

variable (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (hΛ : ∀ v, Λ v ∈ lieAlgebra G) (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)

/-- The connection `χ (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` over `ℝ³`, for a linear map `Λ` with
`Λ eᵢ = Xᵢ` and a smooth function `χ`. -/
def Connection.smulLinear : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G :=
  Connection.smulOfContDiff (fun _ => Λ) contDiff_const (fun _ v => hΛ v) χ hχ

/-- **The cubic term.**  For the connection `A = χ (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` over `ℝ³`, with
`χ` smooth of compact support, the integral of `Re trace (A ∧ dA + κ A ∧ A ∧ A)` is
`3 κ Re trace (X₀ (X₁ X₂ - X₂ X₁)) ∫ χ ^ 3`. -/
theorem integral_csForm_smulLinear (hc : HasCompactSupport χ) (κ : ℝ) :
    Manifold.integral (𝓡 3) (Manifold.Orientation.euclidean 3)
        ((Connection.smulLinear Λ hΛ χ hχ).csForm κ) =
      3 * κ * reTrace n (Λ (EuclideanSpace.single 0 1) *
        (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
          Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))) * ∫ x, χ x ^ 3 := by
  unfold Connection.smulLinear
  rw [integral_csForm_smulOfContDiff (fun _ => Λ) contDiff_const (fun _ v => hΛ v) χ hχ hc κ 0
    (3 * reTrace n (Λ (EuclideanSpace.single 0 1) *
      (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
        Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))))]
  · ring
  · intro x
    refine (Connection.quadForm_ofContDiff_apply _ _ _ x _ _ _).trans ?_
    simp
  · intro x
    exact Connection.cubicForm_ofContDiff_apply _ _ _ x _ _ _

end Linear

section Abelian

variable (X : Matrix (Fin n) (Fin n) ℂ)

/-- The coefficients of the one-form `(dx₀ + x₂ dx₁) X` on `ℝ³`, for a matrix `X`. -/
def abelianCoeff :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  fun x => (EuclideanSpace.proj (0 : Fin 3)).smulRight X +
    x 2 • (EuclideanSpace.proj (1 : Fin 3)).smulRight X

theorem abelianCoeff_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    abelianCoeff X x v = (v 0 + x 2 * v 1) • X := by
  simp [abelianCoeff, add_smul, mul_smul]

theorem contDiff_abelianCoeff : ContDiff ℝ ∞ (abelianCoeff X) := by
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact contDiff_const.add (h2.smul contDiff_const)

theorem fderiv_abelianCoeff_apply (x u v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (abelianCoeff X) x u v = (u 2 * v 1) • X := by
  have h : fderiv ℝ (abelianCoeff X) x =
      (EuclideanSpace.proj (2 : Fin 3)).smulRight
        ((EuclideanSpace.proj (1 : Fin 3)).smulRight X) := by
    unfold abelianCoeff
    rw [fderiv_const_add]
    exact (((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)).smul_const
        ((EuclideanSpace.proj (1 : Fin 3)).smulRight X)).fderiv
  rw [h]
  simp [mul_smul]

variable {X} (hX : X ∈ lieAlgebra G) (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)

/-- The connection `χ (dx₀ + x₂ dx₁) X` over `ℝ³`, for a matrix `X` of the Lie algebra and a
smooth function `χ`. -/
def Connection.smulAbelian : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G :=
  Connection.smulOfContDiff (abelianCoeff X) (contDiff_abelianCoeff X)
    (fun x v => by
      rw [abelianCoeff_apply]
      exact smul_mem_lieAlgebra hX _) χ hχ

theorem Connection.smulAbelian_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    Connection.smulAbelian hX χ hχ x ![v] = χ x • ((v 0 + x 2 * v 1) • X) := by
  refine (Connection.smulOfContDiff_apply _ _ _ χ hχ x v).trans ?_
  rw [abelianCoeff_apply]

/-- **The quadratic term.**  For the connection `A = χ (dx₀ + x₂ dx₁) X` over `ℝ³`, with `χ`
smooth of compact support, the integral of `Re trace (A ∧ dA + κ A ∧ A ∧ A)` is
`-Re trace (X X) ∫ χ ^ 2`, whatever `κ` is. -/
theorem integral_csForm_smulAbelian (hc : HasCompactSupport χ) (κ : ℝ) :
    Manifold.integral (𝓡 3) (Manifold.Orientation.euclidean 3)
        ((Connection.smulAbelian hX χ hχ).csForm κ) =
      -reTrace n (X * X) * ∫ x, χ x ^ 2 := by
  unfold Connection.smulAbelian
  rw [integral_csForm_smulOfContDiff (abelianCoeff X) (contDiff_abelianCoeff X) _ χ hχ hc κ
    (-reTrace n (X * X)) 0]
  · ring
  · intro x
    refine (Connection.quadForm_ofContDiff_apply _ _ _ x _ _ _).trans ?_
    simp [abelianCoeff_apply, fderiv_abelianCoeff_apply]
  · intro x
    refine (Connection.cubicForm_ofContDiff_apply _ _ _ x _ _ _).trans ?_
    simp [abelianCoeff_apply]

end Abelian

section Bump

/-- The powers of a smooth bump function on `ℝ³` have positive integrals. -/
theorem integral_pow_bump_pos (f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3))) {k : ℕ}
    (hk : k ≠ 0) : 0 < ∫ x, f x ^ k := by
  have hsupp : Function.support (fun x => f x ^ k) = Metric.ball 0 f.rOut := by
    rw [← f.support_eq]
    ext x
    simp [hk]
  have hint : Integrable fun x => f x ^ k :=
    (f.continuous.pow k).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mono fun x hx h0 => hx (by simp [h0, hk]))
  refine (integral_pos_iff_support_of_nonneg (fun x => pow_nonneg f.nonneg k) hint).mpr ?_
  rw [hsupp]
  exact Metric.measure_ball_pos _ _ f.rOut_pos

/-- Every real number is a cube. -/
theorem exists_cube_eq (y : ℝ) : ∃ t : ℝ, t ^ 3 = y := by
  have key : ∀ y : ℝ, 0 ≤ y → ∃ t : ℝ, t ^ 3 = y := by
    intro y hy
    refine ⟨y ^ ((3 : ℕ) : ℝ)⁻¹, ?_⟩
    exact Real.rpow_inv_natCast_pow hy (by norm_num)
  rcases le_total 0 y with hy | hy
  · exact key y hy
  · obtain ⟨t, ht⟩ := key (-y) (by linarith)
    exact ⟨-t, by rw [neg_pow, ht]; norm_num⟩

/-- There are smooth functions with compact support on `ℝ³` whose square has a prescribed
integral `c ≥ 0`. -/
theorem exists_contDiff_integral_sq_eq {c : ℝ} (hc : 0 ≤ c) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∫ x, χ x ^ 2 = c := by
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := default
  have hpos := integral_pow_bump_pos f (k := 2) (by norm_num)
  refine ⟨fun x => Real.sqrt (c / ∫ x, f x ^ 2) * f x, contDiff_const.mul f.contDiff,
    f.hasCompactSupport.mul_left, ?_⟩
  simp only [mul_pow]
  rw [integral_const_mul, Real.sq_sqrt (div_nonneg hc hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- There are smooth functions with compact support on `ℝ³` whose cube has a prescribed
integral. -/
theorem exists_contDiff_integral_cube_eq (c : ℝ) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∫ x, χ x ^ 3 = c := by
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := default
  have hpos := integral_pow_bump_pos f (k := 3) (by norm_num)
  obtain ⟨t, ht⟩ := exists_cube_eq (c / ∫ x, f x ^ 3)
  refine ⟨fun x => t * f x, contDiff_const.mul f.contDiff, f.hasCompactSupport.mul_left, ?_⟩
  simp only [mul_pow]
  rw [integral_const_mul, ht, div_mul_cancel₀ _ hpos.ne']

end Bump

section SU2

/-- The linear map from `ℝ³` onto the Lie algebra of `SU(2)` given by the coordinates
`SU2Rep.su2Mat`. -/
def su2Linear : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    ((SU2Rep.su2.subtype ∘ₗ SU2Rep.su2Equiv.toLinearMap) ∘ₗ
      (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap)

theorem su2Linear_apply (v : EuclideanSpace ℝ (Fin 3)) :
    su2Linear v = SU2Rep.su2Mat (v 0) (v 1) (v 2) := rfl

theorem su2Linear_mem_lieAlgebra (v : EuclideanSpace ℝ (Fin 3)) :
    su2Linear v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  su2Mat_mem_lieAlgebra _ _ _

/-- The real part of the trace of `X (Y Z - Z Y)` for three matrices of the Lie algebra of
`SU(2)`: it is `-4` times the determinant of their coordinates. -/
theorem reTrace_su2Mat_triple (a b c a' b' c' a'' b'' c'' : ℝ) :
    reTrace 2 (SU2Rep.su2Mat a b c * (SU2Rep.su2Mat a' b' c' * SU2Rep.su2Mat a'' b'' c'' -
        SU2Rep.su2Mat a'' b'' c'' * SU2Rep.su2Mat a' b' c')) =
      -4 * (a * (b' * c'' - c' * b'') + b * (c' * a'' - a' * c'') +
        c * (a' * b'' - b' * a'')) := by
  rw [su2Mat_commutator, SU2Rep.su2Mat_mul, reTrace_apply]
  simp [SU2Rep.su2Mat, Matrix.trace_fin_two]
  ring

/-- The real part of the trace of `I (J K - K J)` for the standard basis `I`, `J`, `K` of the
Lie algebra of `SU(2)` is `-4`. -/
theorem reTrace_su2Linear_single :
    reTrace 2 (su2Linear (EuclideanSpace.single 0 1) *
      (su2Linear (EuclideanSpace.single 1 1) * su2Linear (EuclideanSpace.single 2 1) -
        su2Linear (EuclideanSpace.single 2 1) * su2Linear (EuclideanSpace.single 1 1))) =
      -4 := by
  simp only [su2Linear_apply]
  rw [reTrace_su2Mat_triple]
  simp

/-- For the `SU(2)`-connection `A = χ (I dx₀ + J dx₁ + K dx₂)` over `ℝ³`, with `χ` smooth of
compact support, the integral of `Re trace (A ∧ dA + κ A ∧ A ∧ A)` is `-12 κ ∫ χ ^ 3`. -/
theorem integral_csForm_su2 (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (κ : ℝ) :
    Manifold.integral (𝓡 3) (Manifold.Orientation.euclidean 3)
        ((Connection.smulLinear su2Linear su2Linear_mem_lieAlgebra χ hχ).csForm κ) =
      -12 * κ * ∫ x, χ x ^ 3 := by
  rw [integral_csForm_smulLinear su2Linear su2Linear_mem_lieAlgebra χ hχ hc κ,
    reTrace_su2Linear_single]
  ring

end SU2

section Abelian

/-- Two complex `1 × 1` matrices commute. -/
theorem mul_comm_of_fin_one (X Y : Matrix (Fin 1) (Fin 1) ℂ) : X * Y = Y * X := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, mul_comm]

/-- The real part of the trace of the square of the `1 × 1` matrix `i` is `-1`. -/
theorem reTrace_I_mul_I :
    reTrace 1 ((Matrix.of ![![Complex.I]] : Matrix (Fin 1) (Fin 1) ℂ) *
      Matrix.of ![![Complex.I]]) = -1 := by
  simp [reTrace_apply, Matrix.trace]

end Abelian

open Manifold

section Torus

/-- The pull-back to `ℝᵈ` of a connection on the flat torus `ℝᵈ / ℤᵈ`. -/
def Connection.pullbackFlatTorus {d : ℕ} (A : Connection (𝓡 d) (FlatTorus d) G) :
    Connection (𝓡 d) (EuclideanSpace ℝ (Fin d)) G where
  toFun := FlatTorus.pullback A.toFun
  smooth' := (Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin d)) _).2
    ((FlatTorus.isSmoothForm_iff _).1 A.smooth')
  mem_lieAlgebra' := fun z v => A.mem_lieAlgebra' (FlatTorus.proj z) v

/-- The exterior derivative of the form of a connection on the torus is, at the image of `z`,
the exterior derivative at `z` of the form of the pulled back connection. -/
theorem Connection.extDeriv_pullbackFlatTorus {d : ℕ} (A : Connection (𝓡 d) (FlatTorus d) G)
    (z : EuclideanSpace ℝ (Fin d)) (u v : EuclideanSpace ℝ (Fin d)) :
    (Manifold.extDeriv (𝓡 d) A.toFun (FlatTorus.proj z) :
        EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) ![u, v] =
      (Manifold.extDeriv (𝓡 d) A.pullbackFlatTorus.toFun z :
        EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) ![u, v] :=
  congrArg (fun ζ : EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ => ζ ![u, v])
    (congrFun (FlatTorus.pullback_extDeriv_self A.toFun) z)

/-- The pull-back of the form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` of a connection on the torus is
the form of the pulled back connection. -/
theorem Connection.pullback_csForm {d : ℕ} (κ : ℝ) (A : Connection (𝓡 d) (FlatTorus d) G) :
    FlatTorus.pullback (A.csForm κ) = A.pullbackFlatTorus.csForm κ := by
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v]
  refine (Connection.csForm_apply κ A (FlatTorus.proj z) (v 0) (v 1) (v 2)).trans ?_
  refine Eq.trans ?_ (Connection.csForm_apply κ A.pullbackFlatTorus z (v 0) (v 1) (v 2)).symm
  rw [A.extDeriv_pullbackFlatTorus z (v 1) (v 2), A.extDeriv_pullbackFlatTorus z (v 0) (v 2),
    A.extDeriv_pullbackFlatTorus z (v 0) (v 1)]
  rfl

/-- The curvature of a connection on the torus is, at the image of `z`, the curvature at `z` of
the pulled back connection. -/
theorem Connection.curvature_pullbackFlatTorus {d : ℕ} (A : Connection (𝓡 d) (FlatTorus d) G)
    (z : EuclideanSpace ℝ (Fin d)) :
    (A.curvature (FlatTorus.proj z) :
        EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) =
      A.pullbackFlatTorus.curvature z := by
  have hd : (Manifold.extDeriv (𝓡 d) A.toFun (FlatTorus.proj z) :
        EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) =
      Manifold.extDeriv (𝓡 d) A.pullbackFlatTorus.toFun z :=
    congrFun (FlatTorus.pullback_extDeriv_self A.toFun) z
  have key : ∀ a b c : EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ,
      a = b → a + c = b + c := fun a b c h => by rw [h]
  exact key _ _ _ hd

/-- A connection on the torus is flat exactly when its pull-back to `ℝᵈ` is flat. -/
theorem Connection.isFlat_pullbackFlatTorus_iff {d : ℕ} (A : Connection (𝓡 d) (FlatTorus d) G) :
    A.pullbackFlatTorus.IsFlat ↔ A.IsFlat := by
  constructor
  · intro h q
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    exact (A.curvature_pullbackFlatTorus z).trans (h z)
  · intro h z
    exact (A.curvature_pullbackFlatTorus z).symm.trans (h (FlatTorus.proj z))

/-- **The Chern–Simons form on the three-torus.**  The integral over the flat torus
`ℝ³ / ℤ³` of the form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` of a connection is the integral over the
unit cube of the coefficient on the standard frame of the form of the pulled back connection. -/
theorem integral_csForm_flatTorus (κ : ℝ) (A : Connection (𝓡 3) (FlatTorus 3) G) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3) (A.csForm κ) =
      ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        A.pullbackFlatTorus.csForm κ z (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  have hc : Continuous (FlatTorus.pullback (A.csForm κ)) := by
    rw [A.pullback_csForm]
    exact Connection.continuous_csForm κ _
  rw [Manifold.integral_flatTorus_of_continuous 3 hc, A.pullback_csForm]
  rfl

end Torus

section TorusLinear

variable (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (hΛ : ∀ v, Λ v ∈ lieAlgebra G)

/-- The connection `X₀ dx₀ + X₁ dx₁ + X₂ dx₂` on the flat three-torus `ℝ³ / ℤ³`, with constant
coefficients `Xᵢ = Λ eᵢ` in the Lie algebra, for a linear map `Λ`. -/
def Connection.flatTorusLinear : Connection (𝓡 3) (FlatTorus 3) G where
  toFun _ := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3))
    (Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1) Λ
  smooth' := (FlatTorus.isSmoothForm_iff _).2 contDiff_const
  mem_lieAlgebra' := fun _ v => hΛ (v 0)

/-- The pull-back to `ℝ³` of the connection with constant coefficients on the torus is the
connection with the same constant coefficients. -/
theorem Connection.pullbackFlatTorus_flatTorusLinear :
    (Connection.flatTorusLinear Λ hΛ).pullbackFlatTorus =
      Connection.ofContDiff (fun _ => Λ) contDiff_const (fun _ v => hΛ v) :=
  Connection.eq_of_toFun_eq rfl

/-- The curvature of the connection with constant coefficients `Λ` over `ℝ³` is, on `u` and
`v`, the commutator `Λ u Λ v - Λ v Λ u`. -/
theorem Connection.curvature_ofContDiff_const_apply (x u v : EuclideanSpace ℝ (Fin 3)) :
    (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).curvature x
      ![u, v] = Λ u * Λ v - Λ v * Λ u := by
  have h1 := Connection.extDeriv_ofContDiff_apply (G := G) (fun _ => Λ) contDiff_const
    (fun _ v => hΛ v) x u v
  have h2 := Manifold.wedgeOne_apply_one
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
    (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).toFun
    (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).toFun x u v
  unfold Connection.curvature
  refine (ContinuousAlternatingMap.add_apply _ _ _).trans ?_
  rw [h1, h2]
  simp
  rfl

/-- The connection `X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients on the torus is flat
exactly when the matrices `Xᵢ` commute. -/
theorem Connection.isFlat_flatTorusLinear_iff :
    (Connection.flatTorusLinear Λ hΛ).IsFlat ↔ ∀ u v, Λ u * Λ v = Λ v * Λ u := by
  rw [← Connection.isFlat_pullbackFlatTorus_iff, Connection.pullbackFlatTorus_flatTorusLinear]
  constructor
  · intro h u v
    have h1 := Connection.curvature_ofContDiff_const_apply Λ hΛ 0 u v
    rw [h 0] at h1
    exact (sub_eq_zero.1 h1.symm)
  · intro h x
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0, w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    refine (Connection.curvature_ofContDiff_const_apply Λ hΛ x (w 0) (w 1)).trans ?_
    rw [h (w 0) (w 1), sub_self]
    rfl

/-- **Constant connections on the three-torus.**  For the connection
`A = X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients on the flat torus `ℝ³ / ℤ³`, the
integral of `Re trace (A ∧ dA + κ A ∧ A ∧ A)` is `3 κ Re trace (X₀ (X₁ X₂ - X₂ X₁))`. -/
theorem integral_csForm_flatTorusLinear (κ : ℝ) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        ((Connection.flatTorusLinear Λ hΛ).csForm κ) =
      3 * κ * reTrace n (Λ (EuclideanSpace.single 0 1) *
        (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
          Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))) := by
  rw [integral_csForm_flatTorus, Connection.pullbackFlatTorus_flatTorusLinear]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 3),
      (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).csForm κ z
        (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) =
      3 * κ * reTrace n (Λ (EuclideanSpace.single 0 1) *
        (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
          Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))) := by
    intro z
    rw [single_eq_vecCons]
    refine (congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ =>
      ζ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1])
      (Connection.csForm_eq κ _ z)).trans ?_
    show (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).quadForm z
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] +
      κ * (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).cubicForm z
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = _
    have hq := Connection.quadForm_ofContDiff_apply (G := G) (fun _ => Λ) contDiff_const
      (fun _ v => hΛ v) z (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1)
    have hcu := Connection.cubicForm_ofContDiff_apply (G := G) (fun _ => Λ) contDiff_const
      (fun _ v => hΛ v) z (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1)
    refine (congrArg₂ (fun s t : ℝ => s + κ * t) hq hcu).trans ?_
    simp
    ring
  rw [setIntegral_congr_fun (Manifold.measurableSet_unitCube 3) fun z _ => hpt z,
    setIntegral_const, measureReal_def, Manifold.volume_unitCube, ENNReal.toReal_one, one_smul]

end TorusLinear

section TorusSU2

/-- For the `SU(2)`-connection `A = t (I dx₀ + J dx₁ + K dx₂)` with constant coefficients on the
flat three-torus, the integral of `Re trace (A ∧ dA + κ A ∧ A ∧ A)` is `-12 κ t ^ 3`. -/
theorem integral_csForm_flatTorus_su2 (t κ : ℝ) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        ((Connection.flatTorusLinear (t • su2Linear)
          (fun v => smul_mem_lieAlgebra (su2Linear_mem_lieAlgebra v) t)).csForm κ) =
      -12 * κ * t ^ 3 := by
  rw [integral_csForm_flatTorusLinear]
  have h := reTrace_cubic_smul t (su2Linear (EuclideanSpace.single 0 1))
    (su2Linear (EuclideanSpace.single 1 1)) (su2Linear (EuclideanSpace.single 2 1))
  rw [reTrace_su2Linear_single] at h
  refine (congrArg (fun s : ℝ => 3 * κ * s) h).trans ?_
  ring

end TorusSU2

section Variation

/-- The value of the form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` on a frame `e₀, e₁, e₂`, as a
function of the values `xᵢ = A eᵢ` of the connection form and `dᵢⱼ = dA (eᵢ, eⱼ)` of its
exterior derivative. -/
def csPoly (κ : ℝ) (x₀ x₁ x₂ d₀₁ d₀₂ d₁₂ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  reTrace n (x₀ * d₁₂ - x₁ * d₀₂ + x₂ * d₀₁) + 3 * κ * reTrace n (x₀ * (x₁ * x₂ - x₂ * x₁))

/-- The first-order part in `y`, `e` of `csPoly κ (x + t y) (d + t e)`. -/
def csPoly₁ (κ : ℝ) (x₀ x₁ x₂ d₀₁ d₀₂ d₁₂ y₀ y₁ y₂ e₀₁ e₀₂ e₁₂ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  reTrace n (y₀ * d₁₂ - y₁ * d₀₂ + y₂ * d₀₁) + reTrace n (x₀ * e₁₂ - x₁ * e₀₂ + x₂ * e₀₁) +
    3 * κ * reTrace n (y₀ * (x₁ * x₂ - x₂ * x₁) + x₀ * (y₁ * x₂ - x₂ * y₁) +
      x₀ * (x₁ * y₂ - y₂ * x₁))

/-- The second-order part in `y`, `e` of `csPoly κ (x + t y) (d + t e)`. -/
def csPoly₂ (κ : ℝ) (x₀ x₁ x₂ y₀ y₁ y₂ e₀₁ e₀₂ e₁₂ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  reTrace n (y₀ * e₁₂ - y₁ * e₀₂ + y₂ * e₀₁) +
    3 * κ * reTrace n (x₀ * (y₁ * y₂ - y₂ * y₁) + y₀ * (x₁ * y₂ - y₂ * x₁) +
      y₀ * (y₁ * x₂ - x₂ * y₁))

/-- The expansion of `csPoly κ (x + t y) (d + t e)` in powers of `t`. -/
theorem csPoly_add_smul (κ t : ℝ)
    (x₀ x₁ x₂ d₀₁ d₀₂ d₁₂ y₀ y₁ y₂ e₀₁ e₀₂ e₁₂ : Matrix (Fin n) (Fin n) ℂ) :
    csPoly κ (x₀ + t • y₀) (x₁ + t • y₁) (x₂ + t • y₂) (d₀₁ + t • e₀₁) (d₀₂ + t • e₀₂)
        (d₁₂ + t • e₁₂) =
      csPoly κ x₀ x₁ x₂ d₀₁ d₀₂ d₁₂ +
        t * csPoly₁ κ x₀ x₁ x₂ d₀₁ d₀₂ d₁₂ y₀ y₁ y₂ e₀₁ e₀₂ e₁₂ +
        t ^ 2 * csPoly₂ κ x₀ x₁ x₂ y₀ y₁ y₂ e₀₁ e₀₂ e₁₂ +
        t ^ 3 * (3 * κ * reTrace n (y₀ * (y₁ * y₂ - y₂ * y₁))) := by
  unfold csPoly csPoly₁ csPoly₂
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_add, map_add, map_sub, map_smul, smul_eq_mul, mul_assoc]
  ring

/-- The first-order part of the Chern–Simons polynomial, after moving the derivative from `y`
to `x`: for `κ = 2 / 3` it is twice `Re trace (B ∧ F)` on the frame. -/
theorem csPoly₁_eq (κ : ℝ) (x₀ x₁ x₂ d₀₁ d₀₂ d₁₂ y₀ y₁ y₂ e₀₁ e₀₂ e₁₂ : Matrix (Fin n) (Fin n) ℂ) :
    csPoly₁ κ x₀ x₁ x₂ d₀₁ d₀₂ d₁₂ y₀ y₁ y₂ e₀₁ e₀₂ e₁₂ =
      2 * reTrace n (y₀ * d₁₂ - y₁ * d₀₂ + y₂ * d₀₁) +
        3 * κ * reTrace n (y₀ * (x₁ * x₂ - x₂ * x₁) - y₁ * (x₀ * x₂ - x₂ * x₀) +
          y₂ * (x₀ * x₁ - x₁ * x₀)) +
        (reTrace n (x₀ * e₁₂ - x₁ * e₀₂ + x₂ * e₀₁) -
          reTrace n (y₀ * d₁₂ - y₁ * d₀₂ + y₂ * d₀₁)) := by
  unfold csPoly₁
  have h1 := reTrace_mul_cycle x₀ y₁ x₂
  have h2 := (reTrace_mul_cycle y₁ x₀ x₂).symm
  have h3 := (reTrace_mul_cycle y₂ x₀ x₁).symm
  have h4 := reTrace_mul_cycle x₀ y₂ x₁
  simp only [mul_add, mul_sub, map_add, map_sub, mul_assoc] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

/-- The derivative of the real part of the trace of a product of two matrix-valued maps. -/
theorem fderiv_reTrace_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Matrix (Fin n) (Fin n) ℂ} {z : E} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (e : E) :
    fderiv ℝ (fun x => reTrace n (f x * g x)) z e =
      reTrace n (f z * fderiv ℝ g z e) + reTrace n (g z * fderiv ℝ f z e) := by
  have h := ((reTrace n).hasFDerivAt.comp z (hf.hasFDerivAt.mul' hg.hasFDerivAt)).fderiv
  have h' : fderiv ℝ (fun x => reTrace n (f x * g x)) z =
      (reTrace n).comp (f z • fderiv ℝ g z + (fderiv ℝ f z).smulRight (g z)) := h
  rw [h']
  simp [reTrace_mul_comm (fderiv ℝ f z e) (g z)]

/-- The exterior derivative of a one-form on a normed space, on two vectors, in terms of the
derivatives of its coefficients. -/
theorem extDeriv_apply_pair {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {η : E → E [⋀^Fin 1]→L[ℝ] V} {z : E}
    (hη : DifferentiableAt ℝ η z) (u v : E) :
    _root_.extDeriv η z ![u, v] =
      fderiv ℝ (fun x => η x ![v]) z u - fderiv ℝ (fun x => η x ![u]) z v := by
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [extDeriv_apply hη, Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]

/-- The first vector of the standard frame of `ℝ³`. -/
abbrev e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- The second vector of the standard frame of `ℝ³`. -/
abbrev e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

/-- The third vector of the standard frame of `ℝ³`. -/
abbrev e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- The derivative in the direction `w` of `Re trace (α u β v)`, for two matrix-valued one-forms
`α`, `β` on `ℝ³` and vectors `u`, `v`, by the product rule. -/
def ibpTerm (α β : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (u v w z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  reTrace n (α z ![u] * fderiv ℝ (fun x => β x ![v]) z w) +
    reTrace n (β z ![v] * fderiv ℝ (fun x => α x ![u]) z w)

/-- The coefficient of a smooth one-form on a vector is a smooth function. -/
theorem contDiff_apply_vec {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {α : E → E [⋀^Fin 1]→L[ℝ] V}
    (hα : ContDiff ℝ ∞ α) (v : E) : ContDiff ℝ ∞ fun z => α z ![v] :=
  (ContinuousAlternatingMap.apply ℝ E V ![v]).contDiff.comp hα

theorem integrableOn_ibpTerm
    {α β : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (u v w : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (ibpTerm α β u v w) {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1} :=
  Manifold.integrableOn_unitCube
    (((reTrace n).continuous.comp ((contDiff_apply_vec hα u).continuous.mul
        (((contDiff_apply_vec hβ v).continuous_fderiv (by simp)).clm_apply continuous_const))).add
      ((reTrace n).continuous.comp ((contDiff_apply_vec hβ v).continuous.mul
        (((contDiff_apply_vec hα u).continuous_fderiv (by simp)).clm_apply continuous_const))))

/-- The integral over the unit cube of a derivative of `Re trace (α u β v)` is zero, for
periodic forms `α` and `β`. -/
theorem setIntegral_unitCube_ibpTerm
    {α β : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hαp : ∀ z j, α (z + EuclideanSpace.single j (1 : ℝ)) = α z)
    (hβp : ∀ z j, β (z + EuclideanSpace.single j (1 : ℝ)) = β z)
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1}, ibpTerm α β u v w z = 0 := by
  have hH : ContDiff ℝ 1 fun z => reTrace n (α z ![u] * β z ![v]) :=
    ((reTrace n).contDiff.comp ((contDiff_apply_vec hα u).mul (contDiff_apply_vec hβ v))).of_le
      (by simp)
  have h := Manifold.setIntegral_unitCube_fderiv hH (fun z j => by rw [hαp, hβp]) w
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) h
  exact (fderiv_reTrace_mul ((contDiff_apply_vec hα u).differentiable (by simp) z)
    ((contDiff_apply_vec hβ v).differentiable (by simp) z) w).symm

/-- Adding functions with zero integral does not change an integral. -/
theorem integral_add_sub_six {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {R g₁ g₂ g₃ g₄ g₅ g₆ : X → ℝ} (hR : Integrable R μ) (h₁ : Integrable g₁ μ)
    (h₂ : Integrable g₂ μ) (h₃ : Integrable g₃ μ) (h₄ : Integrable g₄ μ) (h₅ : Integrable g₅ μ)
    (h₆ : Integrable g₆ μ) (z₁ : ∫ x, g₁ x ∂μ = 0) (z₂ : ∫ x, g₂ x ∂μ = 0)
    (z₃ : ∫ x, g₃ x ∂μ = 0) (z₄ : ∫ x, g₄ x ∂μ = 0) (z₅ : ∫ x, g₅ x ∂μ = 0)
    (z₆ : ∫ x, g₆ x ∂μ = 0) :
    ∫ x, (R x + g₁ x - g₂ x - g₃ x + g₄ x + g₅ x - g₆ x) ∂μ = ∫ x, R x ∂μ := by
  have e : ∫ x, (R + g₁ - g₂ - g₃ + g₄ + g₅ - g₆) x ∂μ = ∫ x, R x ∂μ := by
    rw [integral_sub' (((((hR.add h₁).sub h₂).sub h₃).add h₄).add h₅) h₆,
      integral_add' ((((hR.add h₁).sub h₂).sub h₃).add h₄) h₅,
      integral_add' (((hR.add h₁).sub h₂).sub h₃) h₄, integral_sub' ((hR.add h₁).sub h₂) h₃,
      integral_sub' (hR.add h₁) h₂, integral_add' hR h₁, z₁, z₂, z₃, z₄, z₅, z₆]
    ring
  simpa only [Pi.add_apply, Pi.sub_apply] using e

/-- **Integration by parts on the torus.**  For two smooth matrix-valued one-forms `α` and `β`
on `ℝ³` which are periodic in every coordinate, with period one, the integrals over the unit
cube of the coefficients of `Re trace (α ∧ dβ)` and of `Re trace (β ∧ dα)` on the standard frame
are equal: their difference is the coefficient of `-d Re trace (α ∧ β)`. -/
theorem setIntegral_unitCube_reTrace_wedge_extDeriv
    {α β : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hαp : ∀ z j, α (z + EuclideanSpace.single j (1 : ℝ)) = α z)
    (hβp : ∀ z j, β (z + EuclideanSpace.single j (1 : ℝ)) = β z) :
    ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        reTrace n (α z ![e₀] * _root_.extDeriv β z ![e₁, e₂] -
          α z ![e₁] * _root_.extDeriv β z ![e₀, e₂] + α z ![e₂] * _root_.extDeriv β z ![e₀, e₁]) =
      ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        reTrace n (β z ![e₀] * _root_.extDeriv α z ![e₁, e₂] -
          β z ![e₁] * _root_.extDeriv α z ![e₀, e₂] + β z ![e₂] * _root_.extDeriv α z ![e₀, e₁]) := by
  have hdα : ∀ (u v : EuclideanSpace ℝ (Fin 3)) z, _root_.extDeriv α z ![u, v] =
      fderiv ℝ (fun x => α x ![v]) z u - fderiv ℝ (fun x => α x ![u]) z v := fun u v z =>
    extDeriv_apply_pair (hα.differentiable (by simp) z) u v
  have hdβ : ∀ (u v : EuclideanSpace ℝ (Fin 3)) z, _root_.extDeriv β z ![u, v] =
      fderiv ℝ (fun x => β x ![v]) z u - fderiv ℝ (fun x => β x ![u]) z v := fun u v z =>
    extDeriv_apply_pair (hβ.differentiable (by simp) z) u v
  have hR : IntegrableOn (fun z => reTrace n (β z ![e₀] * _root_.extDeriv α z ![e₁, e₂] -
      β z ![e₁] * _root_.extDeriv α z ![e₀, e₂] + β z ![e₂] * _root_.extDeriv α z ![e₀, e₁]))
      {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1} := by
    have hcd : ∀ u v : EuclideanSpace ℝ (Fin 3),
        Continuous fun z => _root_.extDeriv α z ![u, v] := fun u v =>
      (continuous_eval_const ![u, v]).comp
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin 3))
          (Matrix (Fin n) (Fin n) ℂ)).continuous.comp (hα.continuous_fderiv (by simp)))
    exact Manifold.integrableOn_unitCube ((reTrace n).continuous.comp
      ((((contDiff_apply_vec hβ e₀).continuous.mul (hcd e₁ e₂)).sub
        ((contDiff_apply_vec hβ e₁).continuous.mul (hcd e₀ e₂))).add
        ((contDiff_apply_vec hβ e₂).continuous.mul (hcd e₀ e₁))))
  have h1 := integrableOn_ibpTerm hα hβ e₀ e₂ e₁
  have h2 := integrableOn_ibpTerm hα hβ e₀ e₁ e₂
  have h3 := integrableOn_ibpTerm hα hβ e₁ e₂ e₀
  have h4 := integrableOn_ibpTerm hα hβ e₁ e₀ e₂
  have h5 := integrableOn_ibpTerm hα hβ e₂ e₁ e₀
  have h6 := integrableOn_ibpTerm hα hβ e₂ e₀ e₁
  have key : ∀ z, reTrace n (α z ![e₀] * _root_.extDeriv β z ![e₁, e₂] -
        α z ![e₁] * _root_.extDeriv β z ![e₀, e₂] + α z ![e₂] * _root_.extDeriv β z ![e₀, e₁]) =
      reTrace n (β z ![e₀] * _root_.extDeriv α z ![e₁, e₂] -
        β z ![e₁] * _root_.extDeriv α z ![e₀, e₂] + β z ![e₂] * _root_.extDeriv α z ![e₀, e₁]) +
      ibpTerm α β e₀ e₂ e₁ z - ibpTerm α β e₀ e₁ e₂ z - ibpTerm α β e₁ e₂ e₀ z +
      ibpTerm α β e₁ e₀ e₂ z + ibpTerm α β e₂ e₁ e₀ z - ibpTerm α β e₂ e₀ e₁ z := by
    intro z
    unfold ibpTerm
    rw [hdα, hdα, hdα, hdβ, hdβ, hdβ]
    simp only [mul_sub, map_sub, map_add]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall key)]
  exact integral_add_sub_six hR h1 h2 h3 h4 h5 h6
    (setIntegral_unitCube_ibpTerm hα hβ hαp hβp _ _ _)
    (setIntegral_unitCube_ibpTerm hα hβ hαp hβp _ _ _)
    (setIntegral_unitCube_ibpTerm hα hβ hαp hβp _ _ _)
    (setIntegral_unitCube_ibpTerm hα hβ hαp hβp _ _ _)
    (setIntegral_unitCube_ibpTerm hα hβ hαp hβp _ _ _)
    (setIntegral_unitCube_ibpTerm hα hβ hαp hβp _ _ _)

/-- The derivative at `t = 0` of the integral of `csPoly κ (x + t y) (d + t e)`, for continuous
matrix-valued maps `x`, `d`, `y`, `e`, is the integral of the first-order part. -/
theorem hasDerivAt_integral_csPoly {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hint : ∀ f : X → ℝ, Continuous f → Integrable f μ) (κ : ℝ)
    {x₀ x₁ x₂ d₀₁ d₀₂ d₁₂ y₀ y₁ y₂ e₀₁ e₀₂ e₁₂ : X → Matrix (Fin n) (Fin n) ℂ}
    (hx₀ : Continuous x₀) (hx₁ : Continuous x₁) (hx₂ : Continuous x₂)
    (hd₀₁ : Continuous d₀₁) (hd₀₂ : Continuous d₀₂) (hd₁₂ : Continuous d₁₂)
    (hy₀ : Continuous y₀) (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    (he₀₁ : Continuous e₀₁) (he₀₂ : Continuous e₀₂) (he₁₂ : Continuous e₁₂) :
    HasDerivAt (fun t : ℝ => ∫ z, csPoly κ (x₀ z + t • y₀ z) (x₁ z + t • y₁ z) (x₂ z + t • y₂ z)
        (d₀₁ z + t • e₀₁ z) (d₀₂ z + t • e₀₂ z) (d₁₂ z + t • e₁₂ z) ∂μ)
      (∫ z, csPoly₁ κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) (y₀ z) (y₁ z) (y₂ z)
        (e₀₁ z) (e₀₂ z) (e₁₂ z) ∂μ) 0 := by
  have h0 : Integrable (fun z => csPoly κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z)) μ :=
    hint _ (by unfold csPoly; fun_prop)
  have h1 : Integrable (fun z => csPoly₁ κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z)
      (y₀ z) (y₁ z) (y₂ z) (e₀₁ z) (e₀₂ z) (e₁₂ z)) μ :=
    hint _ (by unfold csPoly₁; fun_prop)
  have h2 : Integrable (fun z => csPoly₂ κ (x₀ z) (x₁ z) (x₂ z) (y₀ z) (y₁ z) (y₂ z)
      (e₀₁ z) (e₀₂ z) (e₁₂ z)) μ :=
    hint _ (by unfold csPoly₂; fun_prop)
  have h3 : Integrable (fun z => 3 * κ * reTrace n (y₀ z * (y₁ z * y₂ z - y₂ z * y₁ z))) μ :=
    hint _ (by fun_prop)
  have hexp : (fun t : ℝ => ∫ z, csPoly κ (x₀ z + t • y₀ z) (x₁ z + t • y₁ z) (x₂ z + t • y₂ z)
        (d₀₁ z + t • e₀₁ z) (d₀₂ z + t • e₀₂ z) (d₁₂ z + t • e₁₂ z) ∂μ) =
      fun t : ℝ => (∫ z, csPoly κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) ∂μ) +
        t * (∫ z, csPoly₁ κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) (y₀ z) (y₁ z) (y₂ z)
          (e₀₁ z) (e₀₂ z) (e₁₂ z) ∂μ) +
        t ^ 2 * (∫ z, csPoly₂ κ (x₀ z) (x₁ z) (x₂ z) (y₀ z) (y₁ z) (y₂ z)
          (e₀₁ z) (e₀₂ z) (e₁₂ z) ∂μ) +
        t ^ 3 * ∫ z, 3 * κ * reTrace n (y₀ z * (y₁ z * y₂ z - y₂ z * y₁ z)) ∂μ := by
    funext t
    simp only [csPoly_add_smul]
    have s1 : Integrable (fun z => csPoly κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) +
        t * csPoly₁ κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) (y₀ z) (y₁ z) (y₂ z)
          (e₀₁ z) (e₀₂ z) (e₁₂ z)) μ := h0.add (h1.const_mul t)
    have s2 : Integrable (fun z => csPoly κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) +
        t * csPoly₁ κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) (y₀ z) (y₁ z) (y₂ z)
          (e₀₁ z) (e₀₂ z) (e₁₂ z) +
        t ^ 2 * csPoly₂ κ (x₀ z) (x₁ z) (x₂ z) (y₀ z) (y₁ z) (y₂ z) (e₀₁ z) (e₀₂ z) (e₁₂ z)) μ :=
      s1.add (h2.const_mul (t ^ 2))
    rw [integral_add s2 (h3.const_mul (t ^ 3)), integral_add s1 (h2.const_mul (t ^ 2)),
      integral_add h0 (h1.const_mul t), integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [hexp]
  have hd : HasDerivAt (fun t : ℝ =>
      (∫ z, csPoly κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) ∂μ) +
        t * (∫ z, csPoly₁ κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) (y₀ z) (y₁ z) (y₂ z)
          (e₀₁ z) (e₀₂ z) (e₁₂ z) ∂μ) +
        t ^ 2 * (∫ z, csPoly₂ κ (x₀ z) (x₁ z) (x₂ z) (y₀ z) (y₁ z) (y₂ z)
          (e₀₁ z) (e₀₂ z) (e₁₂ z) ∂μ) +
        t ^ 3 * ∫ z, 3 * κ * reTrace n (y₀ z * (y₁ z * y₂ z - y₂ z * y₁ z)) ∂μ) _ 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const
    (∫ z, csPoly₁ κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) (y₀ z) (y₁ z) (y₂ z)
      (e₀₁ z) (e₀₂ z) (e₁₂ z) ∂μ)).const_add
    (∫ z, csPoly κ (x₀ z) (x₁ z) (x₂ z) (d₀₁ z) (d₀₂ z) (d₁₂ z) ∂μ)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (∫ z, csPoly₂ κ (x₀ z) (x₁ z) (x₂ z) (y₀ z) (y₁ z) (y₂ z) (e₀₁ z) (e₀₂ z) (e₁₂ z) ∂μ))).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const
      (∫ z, 3 * κ * reTrace n (y₀ z * (y₁ z * y₂ z - y₂ z * y₁ z)) ∂μ))
  simpa using hd

/-- The exterior derivative of a smooth one-form on a normed space, on two vectors, is a
continuous function. -/
theorem continuous_extDeriv_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {α : E → E [⋀^Fin 1]→L[ℝ] V}
    (hα : ContDiff ℝ ∞ α) (u v : E) : Continuous fun z => _root_.extDeriv α z ![u, v] :=
  (continuous_eval_const ![u, v]).comp
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V).continuous.comp
      (hα.continuous_fderiv (by simp)))

/-- **The first-order part after integration by parts.**  For smooth periodic matrix-valued
one-forms `α` and `β` on `ℝ³`, the integral over the unit cube of the first-order part of the
Chern–Simons polynomial is the integral of
`2 Re trace (β ∧ dα) + 3 κ Re trace (β ∧ α ∧ α)` on the standard frame. -/
theorem setIntegral_unitCube_csPoly₁ (κ : ℝ)
    {α β : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hαp : ∀ z j, α (z + EuclideanSpace.single j (1 : ℝ)) = α z)
    (hβp : ∀ z j, β (z + EuclideanSpace.single j (1 : ℝ)) = β z) :
    ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        csPoly₁ κ (α z ![e₀]) (α z ![e₁]) (α z ![e₂]) (_root_.extDeriv α z ![e₀, e₁])
          (_root_.extDeriv α z ![e₀, e₂]) (_root_.extDeriv α z ![e₁, e₂])
          (β z ![e₀]) (β z ![e₁]) (β z ![e₂]) (_root_.extDeriv β z ![e₀, e₁])
          (_root_.extDeriv β z ![e₀, e₂]) (_root_.extDeriv β z ![e₁, e₂]) =
      ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        (2 * reTrace n (β z ![e₀] * _root_.extDeriv α z ![e₁, e₂] -
            β z ![e₁] * _root_.extDeriv α z ![e₀, e₂] + β z ![e₂] * _root_.extDeriv α z ![e₀, e₁]) +
          3 * κ * reTrace n (β z ![e₀] * (α z ![e₁] * α z ![e₂] - α z ![e₂] * α z ![e₁]) -
            β z ![e₁] * (α z ![e₀] * α z ![e₂] - α z ![e₂] * α z ![e₀]) +
            β z ![e₂] * (α z ![e₀] * α z ![e₁] - α z ![e₁] * α z ![e₀]))) := by
  have a0 := (contDiff_apply_vec hα e₀).continuous
  have a1 := (contDiff_apply_vec hα e₁).continuous
  have a2 := (contDiff_apply_vec hα e₂).continuous
  have b0 := (contDiff_apply_vec hβ e₀).continuous
  have b1 := (contDiff_apply_vec hβ e₁).continuous
  have b2 := (contDiff_apply_vec hβ e₂).continuous
  have da01 := continuous_extDeriv_apply hα e₀ e₁
  have da02 := continuous_extDeriv_apply hα e₀ e₂
  have da12 := continuous_extDeriv_apply hα e₁ e₂
  have db01 := continuous_extDeriv_apply hβ e₀ e₁
  have db02 := continuous_extDeriv_apply hβ e₀ e₂
  have db12 := continuous_extDeriv_apply hβ e₁ e₂
  have hm : IntegrableOn (fun z =>
      2 * reTrace n (β z ![e₀] * _root_.extDeriv α z ![e₁, e₂] -
          β z ![e₁] * _root_.extDeriv α z ![e₀, e₂] + β z ![e₂] * _root_.extDeriv α z ![e₀, e₁]) +
        3 * κ * reTrace n (β z ![e₀] * (α z ![e₁] * α z ![e₂] - α z ![e₂] * α z ![e₁]) -
          β z ![e₁] * (α z ![e₀] * α z ![e₂] - α z ![e₂] * α z ![e₀]) +
          β z ![e₂] * (α z ![e₀] * α z ![e₁] - α z ![e₁] * α z ![e₀])))
      {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1} :=
    Manifold.integrableOn_unitCube (by fun_prop)
  have hab : IntegrableOn (fun z =>
      reTrace n (α z ![e₀] * _root_.extDeriv β z ![e₁, e₂] -
        α z ![e₁] * _root_.extDeriv β z ![e₀, e₂] + α z ![e₂] * _root_.extDeriv β z ![e₀, e₁]))
      {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1} :=
    Manifold.integrableOn_unitCube (by fun_prop)
  have hba : IntegrableOn (fun z =>
      reTrace n (β z ![e₀] * _root_.extDeriv α z ![e₁, e₂] -
        β z ![e₁] * _root_.extDeriv α z ![e₀, e₂] + β z ![e₂] * _root_.extDeriv α z ![e₀, e₁]))
      {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1} :=
    Manifold.integrableOn_unitCube (by fun_prop)
  simp only [csPoly₁_eq]
  have hdiff : IntegrableOn (fun z =>
      reTrace n (α z ![e₀] * _root_.extDeriv β z ![e₁, e₂] -
        α z ![e₁] * _root_.extDeriv β z ![e₀, e₂] + α z ![e₂] * _root_.extDeriv β z ![e₀, e₁]) -
      reTrace n (β z ![e₀] * _root_.extDeriv α z ![e₁, e₂] -
        β z ![e₁] * _root_.extDeriv α z ![e₀, e₂] + β z ![e₂] * _root_.extDeriv α z ![e₀, e₁]))
      {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1} := hab.sub hba
  rw [integral_add hm hdiff, integral_sub hab hba,
    setIntegral_unitCube_reTrace_wedge_extDeriv hα hβ hαp hβp, sub_self, add_zero]

/-- **The first variation of the Chern–Simons form on the three-torus.**  Let `A` be a
connection on the flat torus `ℝ³ / ℤ³`, `B` a matrix-valued one-form and `C t` connections with
`C t = A + t B`.  The derivative at `t = 0` of the integral of
`Re trace (C ∧ dC + κ C ∧ C ∧ C)` for `C = C t` is the integral over the unit cube of
`2 Re trace (B ∧ dA) + 3 κ Re trace (B ∧ A ∧ A)` on the standard frame, for the pull-backs of
`A` and `B` to `ℝ³`. -/
theorem hasDerivAt_integral_csForm_flatTorus (κ : ℝ) (A : Connection (𝓡 3) (FlatTorus 3) G)
    (B : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (C : ℝ → Connection (𝓡 3) (FlatTorus 3) G) (hC : ∀ t, (C t).toFun = A.toFun + t • B) :
    HasDerivAt (fun t => Manifold.integral (𝓡 3) (FlatTorus.orientation 3) ((C t).csForm κ))
      (∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        (2 * reTrace n (FlatTorus.pullback B z ![e₀] *
              _root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₁, e₂] -
            FlatTorus.pullback B z ![e₁] *
              _root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₀, e₂] +
            FlatTorus.pullback B z ![e₂] *
              _root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₀, e₁]) +
          3 * κ * reTrace n (FlatTorus.pullback B z ![e₀] *
              (FlatTorus.pullback A.toFun z ![e₁] * FlatTorus.pullback A.toFun z ![e₂] -
                FlatTorus.pullback A.toFun z ![e₂] * FlatTorus.pullback A.toFun z ![e₁]) -
            FlatTorus.pullback B z ![e₁] *
              (FlatTorus.pullback A.toFun z ![e₀] * FlatTorus.pullback A.toFun z ![e₂] -
                FlatTorus.pullback A.toFun z ![e₂] * FlatTorus.pullback A.toFun z ![e₀]) +
            FlatTorus.pullback B z ![e₂] *
              (FlatTorus.pullback A.toFun z ![e₀] * FlatTorus.pullback A.toFun z ![e₁] -
                FlatTorus.pullback A.toFun z ![e₁] * FlatTorus.pullback A.toFun z ![e₀])))) 0 := by
  have hBsm : IsSmoothForm (𝓡 3) B := by
    have h1 := hC 1
    rw [one_smul] at h1
    have h2 : B = (C 1).toFun - A.toFun := by rw [h1, add_sub_cancel_left]
    rw [h2]
    exact (C 1).smooth'.sub A.smooth'
  have ha : ContDiff ℝ ∞ (FlatTorus.pullback A.toFun) :=
    (FlatTorus.isSmoothForm_iff _).1 A.smooth'
  have hb : ContDiff ℝ ∞ (FlatTorus.pullback B) := (FlatTorus.isSmoothForm_iff _).1 hBsm
  have hap : ∀ z j, FlatTorus.pullback A.toFun (z + EuclideanSpace.single j (1 : ℝ)) =
      FlatTorus.pullback A.toFun z := fun z j =>
    FlatTorus.pullback_eq_of_proj_eq _ (FlatTorus.proj_add_single_one z j)
  have hbp : ∀ z j, FlatTorus.pullback B (z + EuclideanSpace.single j (1 : ℝ)) =
      FlatTorus.pullback B z := fun z j =>
    FlatTorus.pullback_eq_of_proj_eq _ (FlatTorus.proj_add_single_one z j)
  -- the integral for each `t`
  have hI : ∀ t : ℝ, Manifold.integral (𝓡 3) (FlatTorus.orientation 3) ((C t).csForm κ) =
      ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        csPoly κ (FlatTorus.pullback A.toFun z ![e₀] + t • FlatTorus.pullback B z ![e₀])
          (FlatTorus.pullback A.toFun z ![e₁] + t • FlatTorus.pullback B z ![e₁])
          (FlatTorus.pullback A.toFun z ![e₂] + t • FlatTorus.pullback B z ![e₂])
          (_root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₀, e₁] +
            t • _root_.extDeriv (FlatTorus.pullback B) z ![e₀, e₁])
          (_root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₀, e₂] +
            t • _root_.extDeriv (FlatTorus.pullback B) z ![e₀, e₂])
          (_root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₁, e₂] +
            t • _root_.extDeriv (FlatTorus.pullback B) z ![e₁, e₂]) := by
    intro t
    rw [integral_csForm_flatTorus]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hpb : (C t).pullbackFlatTorus.toFun =
        FlatTorus.pullback A.toFun + t • FlatTorus.pullback B := by
      show FlatTorus.pullback (C t).toFun = _
      rw [hC t]
      rfl
    have hd : (Manifold.extDeriv (𝓡 3) (C t).pullbackFlatTorus.toFun z :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) =
        _root_.extDeriv (FlatTorus.pullback A.toFun) z +
          t • _root_.extDeriv (FlatTorus.pullback B) z := by
      rw [hpb]
      refine (congrFun (Manifold.extDeriv_self (E := EuclideanSpace ℝ (Fin 3))
        (V := Matrix (Fin n) (Fin n) ℂ) (k := 1) _) z).trans ?_
      rw [_root_.extDeriv_add (ha.differentiable (by simp) z)
        ((hb.differentiable (by simp) z).const_smul t), _root_.extDeriv_smul]
    have hval : ∀ v : EuclideanSpace ℝ (Fin 3), (C t).pullbackFlatTorus z ![v] =
        FlatTorus.pullback A.toFun z ![v] + t • FlatTorus.pullback B z ![v] := fun v =>
      congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
        ζ ![v]) (congrFun hpb z)
    have hdval : ∀ u v : EuclideanSpace ℝ (Fin 3),
        (Manifold.extDeriv (𝓡 3) (C t).pullbackFlatTorus.toFun z :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) ![u, v] =
        _root_.extDeriv (FlatTorus.pullback A.toFun) z ![u, v] +
          t • _root_.extDeriv (FlatTorus.pullback B) z ![u, v] := fun u v =>
      congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
        ζ ![u, v]) hd
    rw [single_eq_vecCons]
    refine (Connection.csForm_apply κ (C t).pullbackFlatTorus z e₀ e₁ e₂).trans ?_
    rw [hval, hval, hval, hdval, hdval, hdval]
    rfl
  have hfun : (fun t => Manifold.integral (𝓡 3) (FlatTorus.orientation 3) ((C t).csForm κ)) =
      fun t => ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        csPoly κ (FlatTorus.pullback A.toFun z ![e₀] + t • FlatTorus.pullback B z ![e₀])
          (FlatTorus.pullback A.toFun z ![e₁] + t • FlatTorus.pullback B z ![e₁])
          (FlatTorus.pullback A.toFun z ![e₂] + t • FlatTorus.pullback B z ![e₂])
          (_root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₀, e₁] +
            t • _root_.extDeriv (FlatTorus.pullback B) z ![e₀, e₁])
          (_root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₀, e₂] +
            t • _root_.extDeriv (FlatTorus.pullback B) z ![e₀, e₂])
          (_root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₁, e₂] +
            t • _root_.extDeriv (FlatTorus.pullback B) z ![e₁, e₂]) := funext hI
  rw [hfun, ← setIntegral_unitCube_csPoly₁ κ ha hb hap hbp]
  exact hasDerivAt_integral_csPoly
    (μ := volume.restrict {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1})
    (fun f hf => Manifold.integrableOn_unitCube hf) κ
    (contDiff_apply_vec ha e₀).continuous (contDiff_apply_vec ha e₁).continuous
    (contDiff_apply_vec ha e₂).continuous (continuous_extDeriv_apply ha e₀ e₁)
    (continuous_extDeriv_apply ha e₀ e₂) (continuous_extDeriv_apply ha e₁ e₂)
    (contDiff_apply_vec hb e₀).continuous (contDiff_apply_vec hb e₁).continuous
    (contDiff_apply_vec hb e₂).continuous (continuous_extDeriv_apply hb e₀ e₁)
    (continuous_extDeriv_apply hb e₀ e₂) (continuous_extDeriv_apply hb e₁ e₂)

/-- The curvature of a connection on the torus, at the image of `z` and on two vectors, in terms
of the pull-back of the connection form. -/
theorem Connection.curvature_flatTorus_apply (A : Connection (𝓡 3) (FlatTorus 3) G)
    (z u v : EuclideanSpace ℝ (Fin 3)) :
    (A.curvature (FlatTorus.proj z) :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) ![u, v] =
      _root_.extDeriv (FlatTorus.pullback A.toFun) z ![u, v] +
        (FlatTorus.pullback A.toFun z ![u] * FlatTorus.pullback A.toFun z ![v] -
          FlatTorus.pullback A.toFun z ![v] * FlatTorus.pullback A.toFun z ![u]) := by
  have h1 : (Manifold.extDeriv (𝓡 3) A.toFun (FlatTorus.proj z) :
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) =
      _root_.extDeriv (FlatTorus.pullback A.toFun) z :=
    congrFun (FlatTorus.pullback_extDeriv A.toFun) z
  have h2 := Manifold.wedgeOne_apply_one (I := 𝓡 3)
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun A.toFun (FlatTorus.proj z) u v
  unfold Connection.curvature
  refine (ContinuousAlternatingMap.add_apply _ _ _).trans ?_
  rw [h1, h2]
  rfl

/-- On the torus, the pull-back of the curvature of a connection is continuous. -/
theorem Connection.continuous_pullback_curvature (A : Connection (𝓡 3) (FlatTorus 3) G) :
    Continuous (FlatTorus.pullback A.curvature) := by
  have ha : ContDiff ℝ ∞ (FlatTorus.pullback A.toFun) :=
    (FlatTorus.isSmoothForm_iff _).1 A.smooth'
  have h1 : Continuous (_root_.extDeriv (FlatTorus.pullback A.toFun)) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin n) (Fin n) ℂ)).continuous.comp (ha.continuous_fderiv (by simp))
  have h2 := continuous_wedgeOneAt (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
    ha.continuous ha.continuous
  have h3 : FlatTorus.pullback A.curvature = fun z =>
      _root_.extDeriv (FlatTorus.pullback A.toFun) z +
        Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
          (FlatTorus.pullback A.toFun z) (FlatTorus.pullback A.toFun z) := by
    funext z
    have h1 : (Manifold.extDeriv (𝓡 3) A.toFun (FlatTorus.proj z) :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) =
        _root_.extDeriv (FlatTorus.pullback A.toFun) z :=
      congrFun (FlatTorus.pullback_extDeriv A.toFun) z
    rw [← h1]
    rfl
  rw [h3]
  exact h1.add h2

/-- **The first variation with the curvature.**  On the flat torus `ℝ³ / ℤ³`, for connections
`C t = A + t B`, the derivative at `t = 0` of the integral of the Chern–Simons form
`Re trace (C ∧ dC + (2 / 3) C ∧ C ∧ C)` is `2 ∫ Re trace (B ∧ F)`, where `F` is the curvature
of `A`. -/
theorem hasDerivAt_integral_csForm_flatTorus_curvature (A : Connection (𝓡 3) (FlatTorus 3) G)
    (B : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (C : ℝ → Connection (𝓡 3) (FlatTorus 3) G) (hC : ∀ t, (C t).toFun = A.toFun + t • B) :
    HasDerivAt
      (fun t => Manifold.integral (𝓡 3) (FlatTorus.orientation 3) ((C t).csForm (2 / 3)))
      (2 * Manifold.integral (𝓡 3) (FlatTorus.orientation 3) (fun q =>
        (reTrace n).compContinuousAlternatingMap
          (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B
            A.curvature q))) 0 := by
  have hBsm : IsSmoothForm (𝓡 3) B := by
    have h1 := hC 1
    rw [one_smul] at h1
    have h2 : B = (C 1).toFun - A.toFun := by rw [h1, add_sub_cancel_left]
    rw [h2]
    exact (C 1).smooth'.sub A.smooth'
  have hb : ContDiff ℝ ∞ (FlatTorus.pullback B) := (FlatTorus.isSmoothForm_iff _).1 hBsm
  have hcont : Continuous (FlatTorus.pullback fun q =>
      (reTrace n).compContinuousAlternatingMap
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B
          A.curvature q)) :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin n) (Fin n) ℂ) ℝ (Fin 3) (reTrace n)).continuous.comp
      (continuous_wedgeOneAt (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        hb.continuous A.continuous_pullback_curvature)
  have hval : 2 * Manifold.integral (𝓡 3) (FlatTorus.orientation 3) (fun q =>
        (reTrace n).compContinuousAlternatingMap
          (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B
            A.curvature q)) =
      ∫ z in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        (2 * reTrace n (FlatTorus.pullback B z ![e₀] *
              _root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₁, e₂] -
            FlatTorus.pullback B z ![e₁] *
              _root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₀, e₂] +
            FlatTorus.pullback B z ![e₂] *
              _root_.extDeriv (FlatTorus.pullback A.toFun) z ![e₀, e₁]) +
          3 * (2 / 3 : ℝ) * reTrace n (FlatTorus.pullback B z ![e₀] *
              (FlatTorus.pullback A.toFun z ![e₁] * FlatTorus.pullback A.toFun z ![e₂] -
                FlatTorus.pullback A.toFun z ![e₂] * FlatTorus.pullback A.toFun z ![e₁]) -
            FlatTorus.pullback B z ![e₁] *
              (FlatTorus.pullback A.toFun z ![e₀] * FlatTorus.pullback A.toFun z ![e₂] -
                FlatTorus.pullback A.toFun z ![e₂] * FlatTorus.pullback A.toFun z ![e₀]) +
            FlatTorus.pullback B z ![e₂] *
              (FlatTorus.pullback A.toFun z ![e₀] * FlatTorus.pullback A.toFun z ![e₁] -
                FlatTorus.pullback A.toFun z ![e₁] * FlatTorus.pullback A.toFun z ![e₀]))) := by
    rw [Manifold.integral_flatTorus_of_continuous 3 hcont, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hw := Manifold.wedgeOne_apply_two (I := 𝓡 3)
      (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B A.curvature (FlatTorus.proj z)
      e₀ e₁ e₂
    have hpt : FlatTorus.pullback (fun q => (reTrace n).compContinuousAlternatingMap
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B
          A.curvature q)) z (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) =
        reTrace n (FlatTorus.pullback B z ![e₀] *
            (A.curvature (FlatTorus.proj z) :
              EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) ![e₁, e₂] -
          FlatTorus.pullback B z ![e₁] *
            (A.curvature (FlatTorus.proj z) :
              EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) ![e₀, e₂] +
          FlatTorus.pullback B z ![e₂] *
            (A.curvature (FlatTorus.proj z) :
              EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) ![e₀, e₁]) := by
      rw [single_eq_vecCons]
      exact congrArg (reTrace n) hw
    beta_reduce
    rw [hpt, A.curvature_flatTorus_apply, A.curvature_flatTorus_apply,
      A.curvature_flatTorus_apply]
    simp only [mul_add, map_add, map_sub]
    ring
  rw [hval]
  exact hasDerivAt_integral_csForm_flatTorus (2 / 3) A B C hC

end Variation

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curvature of the connection given by a smooth map `a` on a normed space: on `u`, `v` it
is `D_u a v - D_v a u + a u a v - a v a u`. -/
theorem Connection.curvature_ofContDiff_apply {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} (a : E → E →L[ℝ] 𝔸) (ha : ContDiff ℝ ∞ a)
    (hG : ∀ x v, a x v ∈ lieAlgebra G) (x u v : E) :
    (Connection.ofContDiff a ha hG).curvature x ![u, v] =
      fderiv ℝ a x u v - fderiv ℝ a x v u + (a x u * a x v - a x v * a x u) := by
  have h1 := Connection.extDeriv_ofContDiff_apply a ha hG x u v
  have h2 := Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ 𝔸)
    (Connection.ofContDiff a ha hG).toFun (Connection.ofContDiff a ha hG).toFun x u v
  unfold Connection.curvature
  refine (ContinuousAlternatingMap.add_apply _ _ _).trans ?_
  rw [h1, h2]
  rfl

end Coordinates

section SU2Coordinates

/-- The matrix of the Lie algebra of `SU(2)` with coordinates `a`, `b`, `c` is the combination
of the three basis matrices. -/
theorem su2Mat_eq_smul_add (a b c : ℝ) :
    SU2Rep.su2Mat a b c =
      a • SU2Rep.su2Mat 1 0 0 + b • SU2Rep.su2Mat 0 1 0 + c • SU2Rep.su2Mat 0 0 1 := by
  rw [SU2Rep.smul_su2Mat, SU2Rep.smul_su2Mat, SU2Rep.smul_su2Mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat]

/-- The one-form on `ℝ³` with values in the Lie algebra of `SU(2)` whose coordinates on the
vector `v` are `∑ j, m i j z * v j`, for three rows of coefficient functions. -/
def su2Form (m : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, ∑ j, m i j z •
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (su2Linear (EuclideanSpace.single i 1))

theorem su2Form_apply (m : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (z v : EuclideanSpace ℝ (Fin 3)) :
    su2Form m z v = SU2Rep.su2Mat (∑ j, m 0 j z * v j) (∑ j, m 1 j z * v j)
      (∑ j, m 2 j z * v j) := by
  rw [su2Mat_eq_smul_add]
  simp only [su2Form, Fin.sum_univ_three, su2Linear_apply]
  simp [add_smul, mul_smul]

theorem contDiff_su2Form {m : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) : ContDiff ℝ ∞ (su2Form m) := by
  unfold su2Form
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hm i j).smul contDiff_const

theorem hasFDerivAt_su2Form {m : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Dm : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    (hm : ∀ i j, HasFDerivAt (m i j) (Dm i j) z) :
    HasFDerivAt (su2Form m)
      (∑ i, ∑ j, (Dm i j).smulRight
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (su2Linear (EuclideanSpace.single i 1)))) z := by
  unfold su2Form
  exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => (hm i j).smul_const _

/-- The derivative of the form `Gauge.su2Form m`, in coordinates. -/
theorem fderiv_su2Form_apply {m : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : ∀ i j, Differentiable ℝ (m i j)) (z u v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (su2Form m) z u v =
      SU2Rep.su2Mat (∑ j, fderiv ℝ (m 0 j) z u * v j) (∑ j, fderiv ℝ (m 1 j) z u * v j)
        (∑ j, fderiv ℝ (m 2 j) z u * v j) := by
  rw [(hasFDerivAt_su2Form fun i j => (hm i j z).hasFDerivAt).fderiv, su2Mat_eq_smul_add]
  simp only [Fin.sum_univ_three, su2Linear_apply]
  simp [add_smul, mul_smul]

/-- The connection on `ℝ³` with structure group `SU(2)` whose form has the coefficient
functions `m`. -/
def Connection.ofSU2Form (m : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) :
    Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.ofContDiff (su2Form m) (contDiff_su2Form hm) fun z v => by
    rw [su2Form_apply]
    exact su2Mat_mem_lieAlgebra _ _ _

/-- **Zero curvature in coordinates.**  The `SU(2)`-connection on `ℝ³` with coefficient
functions `m` is flat as soon as `D_u (m v) - D_v (m u) + 2 (m u) × (m v) = 0` for all vectors
`u`, `v` at every point, where `m u` is the vector of the three coordinates of the form on `u`
and `×` is the cross product. -/
theorem Connection.isFlat_ofSU2Form {m : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j))
    (h : ∀ z u v : EuclideanSpace ℝ (Fin 3),
      (∑ j, fderiv ℝ (m 0 j) z u * v j) - (∑ j, fderiv ℝ (m 0 j) z v * u j) +
          2 * ((∑ j, m 1 j z * u j) * (∑ j, m 2 j z * v j) -
            (∑ j, m 2 j z * u j) * (∑ j, m 1 j z * v j)) = 0 ∧
        (∑ j, fderiv ℝ (m 1 j) z u * v j) - (∑ j, fderiv ℝ (m 1 j) z v * u j) +
          2 * ((∑ j, m 2 j z * u j) * (∑ j, m 0 j z * v j) -
            (∑ j, m 0 j z * u j) * (∑ j, m 2 j z * v j)) = 0 ∧
        (∑ j, fderiv ℝ (m 2 j) z u * v j) - (∑ j, fderiv ℝ (m 2 j) z v * u j) +
          2 * ((∑ j, m 0 j z * u j) * (∑ j, m 1 j z * v j) -
            (∑ j, m 1 j z * u j) * (∑ j, m 0 j z * v j)) = 0) :
    (Connection.ofSU2Form m hm).IsFlat := by
  have key : ∀ a b c a' b' c' a'' b'' c'' : ℝ, a - a' + a'' = 0 → b - b' + b'' = 0 →
      c - c' + c'' = 0 →
      SU2Rep.su2Mat a b c - SU2Rep.su2Mat a' b' c' + SU2Rep.su2Mat a'' b'' c'' = 0 := by
    intro a b c a' b' c' a'' b'' c'' ha hb hc
    obtain rfl : a'' = a' - a := by linarith
    obtain rfl : b'' = b' - b := by linarith
    obtain rfl : c'' = c' - c := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat] <;> ring
  have hd : ∀ i j, Differentiable ℝ (m i j) := fun i j => (hm i j).differentiable (by simp)
  intro x
  have main : ∀ u v : EuclideanSpace ℝ (Fin 3),
      (Connection.ofSU2Form m hm).curvature x ![u, v] = 0 := by
    intro u v
    refine (Connection.curvature_ofContDiff_apply _ _ _ x u v).trans ?_
    rw [fderiv_su2Form_apply hd, fderiv_su2Form_apply hd, su2Form_apply, su2Form_apply,
      su2Mat_commutator]
    obtain ⟨h0, h1, h2⟩ := h x u v
    exact key _ _ _ _ _ _ _ _ _ h0 h1 h2
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0, w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  exact main (w 0) (w 1)

/-- The form `Re trace (A ∧ A ∧ A)` of the `SU(2)`-connection on `ℝ³` with coefficient
functions `m`: on `u`, `v`, `w` it is `-12` times the determinant of the coordinates of the form
on the three vectors. -/
theorem Connection.cubicForm_ofSU2Form_apply (m : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) (z u v w : EuclideanSpace ℝ (Fin 3)) :
    (Connection.ofSU2Form m hm).cubicForm z ![u, v, w] =
      -12 * ((∑ j, m 0 j z * u j) *
          ((∑ j, m 1 j z * v j) * (∑ j, m 2 j z * w j) -
            (∑ j, m 2 j z * v j) * (∑ j, m 1 j z * w j)) +
        (∑ j, m 1 j z * u j) *
          ((∑ j, m 2 j z * v j) * (∑ j, m 0 j z * w j) -
            (∑ j, m 0 j z * v j) * (∑ j, m 2 j z * w j)) +
        (∑ j, m 2 j z * u j) *
          ((∑ j, m 0 j z * v j) * (∑ j, m 1 j z * w j) -
            (∑ j, m 1 j z * v j) * (∑ j, m 0 j z * w j))) := by
  refine (Connection.cubicForm_ofContDiff_apply _ _ _ z u v w).trans ?_
  rw [su2Form_apply, su2Form_apply, su2Form_apply, reTrace_su2Mat_triple]
  ring

end SU2Coordinates

section EulerAngles

open Real

/-- The derivative of a function of one coordinate of `ℝ³`. -/
theorem hasFDerivAt_coord {φ : ℝ → ℝ} {φ' : ℝ} (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3))
    (hφ : HasDerivAt φ φ' (z i)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => φ (z i))
      (φ' • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) z :=
  hφ.comp_hasFDerivAt z (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

variable (f B C : ℝ → ℝ)

/-- The coefficient functions of an `SU(2)`-connection on `ℝ³` in Euler angles.  In the basis
`J`, `K`, `L` of the Lie algebra its form is
`f (cos B J + sin B sin C K + sin B cos C L) dx + (B' / 2) (cos C K - sin C L) dy + (C' / 2) J dz`,
where `f` is a function of `x`, `B` of `y` and `C` of `z`; it is modelled on the form `g⁻¹ dg`
of a map `g` into `SU(2)` written with Euler angles. -/
def eulerCoeff : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
  ![![fun z => f (z 0) * cos (B (z 1)), fun _ => 0, fun z => deriv C (z 2) / 2],
    ![fun z => f (z 0) * sin (B (z 1)) * sin (C (z 2)),
      fun z => deriv B (z 1) / 2 * cos (C (z 2)), fun _ => 0],
    ![fun z => f (z 0) * sin (B (z 1)) * cos (C (z 2)),
      fun z => -(deriv B (z 1) / 2 * sin (C (z 2))), fun _ => 0]]

variable {f B C}

theorem contDiff_eulerCoeff (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (i j : Fin 3) : ContDiff ℝ ∞ (eulerCoeff f B C i j) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hB' : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
  have hC' : ContDiff ℝ ∞ (deriv C) := (contDiff_infty_iff_deriv.1 hC).2
  have f0 := hf.comp (hc 0)
  have b1 := hB.comp (hc 1)
  have c2 := hC.comp (hc 2)
  have db1 := hB'.comp (hc 1)
  have dc2 := hC'.comp (hc 2)
  fin_cases i <;> fin_cases j
  · exact f0.mul b1.cos
  · exact contDiff_const
  · exact dc2.div_const 2
  · exact (f0.mul b1.sin).mul c2.sin
  · exact (db1.div_const 2).mul c2.cos
  · exact contDiff_const
  · exact (f0.mul b1.sin).mul c2.cos
  · exact ((db1.div_const 2).mul c2.sin).neg
  · exact contDiff_const

/-- The `SU(2)`-connection on `ℝ³` with the coefficient functions `Gauge.eulerCoeff`. -/
def Connection.eulerAngles (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) :
    Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.ofSU2Form (eulerCoeff f B C) (contDiff_eulerCoeff hf hB hC)

/-- The connection with Euler angles is flat. -/
theorem Connection.isFlat_eulerAngles (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) : (Connection.eulerAngles hf hB hC).IsFlat := by
  have hB' : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
  have hC' : ContDiff ℝ ∞ (deriv C) := (contDiff_infty_iff_deriv.1 hC).2
  have df : ∀ y, HasDerivAt f (deriv f y) y := fun y =>
    (hf.differentiable (by simp) y).hasDerivAt
  have dB : ∀ y, HasDerivAt B (deriv B y) y := fun y =>
    (hB.differentiable (by simp) y).hasDerivAt
  have dC : ∀ y, HasDerivAt C (deriv C y) y := fun y =>
    (hC.differentiable (by simp) y).hasDerivAt
  have dB' : ∀ y, HasDerivAt (deriv B) (deriv (deriv B) y) y := fun y =>
    (hB'.differentiable (by simp) y).hasDerivAt
  have dC' : ∀ y, HasDerivAt (deriv C) (deriv (deriv C) y) y := fun y =>
    (hC'.differentiable (by simp) y).hasDerivAt
  refine Connection.isFlat_ofSU2Form _ fun z u v => ?_
  have e00 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 0 0) z w =
      deriv f (z 0) * w 0 * cos (B (z 1)) - f (z 0) * (sin (B (z 1)) * deriv B (z 1) * w 1) := by
    intro w
    have h := ((hasFDerivAt_coord 0 z (df (z 0))).mul
      (hasFDerivAt_coord 1 z (dB (z 1)).cos)).fderiv
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T w) h).trans ?_
    simp
    ring
  have e02 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 0 2) z w =
      deriv (deriv C) (z 2) * w 2 / 2 := by
    intro w
    have h := (hasFDerivAt_coord 2 z ((dC' (z 2)).div_const 2)).fderiv
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T w) h).trans ?_
    simp
    ring
  have e10 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 1 0) z w =
      deriv f (z 0) * w 0 * sin (B (z 1)) * sin (C (z 2)) +
        f (z 0) * (cos (B (z 1)) * deriv B (z 1) * w 1) * sin (C (z 2)) +
        f (z 0) * sin (B (z 1)) * (cos (C (z 2)) * deriv C (z 2) * w 2) := by
    intro w
    have h := (((hasFDerivAt_coord 0 z (df (z 0))).mul
      (hasFDerivAt_coord 1 z (dB (z 1)).sin)).mul (hasFDerivAt_coord 2 z (dC (z 2)).sin)).fderiv
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T w) h).trans ?_
    simp
    ring
  have e11 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 1 1) z w =
      deriv (deriv B) (z 1) * w 1 / 2 * cos (C (z 2)) -
        deriv B (z 1) / 2 * (sin (C (z 2)) * deriv C (z 2) * w 2) := by
    intro w
    have h := ((hasFDerivAt_coord 1 z ((dB' (z 1)).div_const 2)).mul
      (hasFDerivAt_coord 2 z (dC (z 2)).cos)).fderiv
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T w) h).trans ?_
    simp
    ring
  have e20 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 2 0) z w =
      deriv f (z 0) * w 0 * sin (B (z 1)) * cos (C (z 2)) +
        f (z 0) * (cos (B (z 1)) * deriv B (z 1) * w 1) * cos (C (z 2)) -
        f (z 0) * sin (B (z 1)) * (sin (C (z 2)) * deriv C (z 2) * w 2) := by
    intro w
    have h := (((hasFDerivAt_coord 0 z (df (z 0))).mul
      (hasFDerivAt_coord 1 z (dB (z 1)).sin)).mul (hasFDerivAt_coord 2 z (dC (z 2)).cos)).fderiv
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T w) h).trans ?_
    simp
    ring
  have e21 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 2 1) z w =
      -(deriv (deriv B) (z 1) * w 1 / 2 * sin (C (z 2)) +
        deriv B (z 1) / 2 * (cos (C (z 2)) * deriv C (z 2) * w 2)) := by
    intro w
    have h := (((hasFDerivAt_coord 1 z ((dB' (z 1)).div_const 2)).mul
      (hasFDerivAt_coord 2 z (dC (z 2)).sin)).neg).fderiv
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T w) h).trans ?_
    simp
    ring
  have e01 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 0 1) z w = 0 := by
    intro w
    have h : fderiv ℝ (eulerCoeff f B C 0 1) z = 0 :=
      (hasFDerivAt_const (0 : ℝ) z).fderiv
    rw [h]
    rfl
  have e12 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 1 2) z w = 0 := by
    intro w
    have h : fderiv ℝ (eulerCoeff f B C 1 2) z = 0 :=
      (hasFDerivAt_const (0 : ℝ) z).fderiv
    rw [h]
    rfl
  have e22 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ (eulerCoeff f B C 2 2) z w = 0 := by
    intro w
    have h : fderiv ℝ (eulerCoeff f B C 2 2) z = 0 :=
      (hasFDerivAt_const (0 : ℝ) z).fderiv
    rw [h]
    rfl
  have hpyth := sin_sq_add_cos_sq (C (z 2))
  simp only [Fin.sum_univ_three, e00, e01, e02, e10, e11, e12, e20, e21, e22]
  have m00 : eulerCoeff f B C 0 0 z = f (z 0) * cos (B (z 1)) := rfl
  have m01 : eulerCoeff f B C 0 1 z = 0 := rfl
  have m02 : eulerCoeff f B C 0 2 z = deriv C (z 2) / 2 := rfl
  have m10 : eulerCoeff f B C 1 0 z = f (z 0) * sin (B (z 1)) * sin (C (z 2)) := rfl
  have m11 : eulerCoeff f B C 1 1 z = deriv B (z 1) / 2 * cos (C (z 2)) := rfl
  have m12 : eulerCoeff f B C 1 2 z = 0 := rfl
  have m20 : eulerCoeff f B C 2 0 z = f (z 0) * sin (B (z 1)) * cos (C (z 2)) := rfl
  have m21 : eulerCoeff f B C 2 1 z = -(deriv B (z 1) / 2 * sin (C (z 2))) := rfl
  have m22 : eulerCoeff f B C 2 2 z = 0 := rfl
  rw [m00, m01, m02, m10, m11, m12, m20, m21, m22]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (f (z 0) * sin (B (z 1)) * deriv B (z 1) * (u 1 * v 0 - u 0 * v 1)) * hpyth
  · ring
  · ring

/-- The form `Re trace (A ∧ A ∧ A)` of the connection with Euler angles. -/
theorem Connection.cubicForm_eulerAngles_apply (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) (z u v w : EuclideanSpace ℝ (Fin 3)) :
    (Connection.eulerAngles hf hB hC).cubicForm z ![u, v, w] =
      3 * (f (z 0) * (deriv B (z 1) * sin (B (z 1))) * deriv C (z 2)) *
        (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
          u 2 * (v 0 * w 1 - v 1 * w 0)) := by
  have hpyth := sin_sq_add_cos_sq (C (z 2))
  have m00 : eulerCoeff f B C 0 0 z = f (z 0) * cos (B (z 1)) := rfl
  have m01 : eulerCoeff f B C 0 1 z = 0 := rfl
  have m02 : eulerCoeff f B C 0 2 z = deriv C (z 2) / 2 := rfl
  have m10 : eulerCoeff f B C 1 0 z = f (z 0) * sin (B (z 1)) * sin (C (z 2)) := rfl
  have m11 : eulerCoeff f B C 1 1 z = deriv B (z 1) / 2 * cos (C (z 2)) := rfl
  have m12 : eulerCoeff f B C 1 2 z = 0 := rfl
  have m20 : eulerCoeff f B C 2 0 z = f (z 0) * sin (B (z 1)) * cos (C (z 2)) := rfl
  have m21 : eulerCoeff f B C 2 1 z = -(deriv B (z 1) / 2 * sin (C (z 2))) := rfl
  have m22 : eulerCoeff f B C 2 2 z = 0 := rfl
  refine (Connection.cubicForm_ofSU2Form_apply _ _ z u v w).trans ?_
  simp only [Fin.sum_univ_three]
  rw [m00, m01, m02, m10, m11, m12, m20, m21, m22]
  linear_combination (3 * (f (z 0) * (deriv B (z 1) * sin (B (z 1))) * deriv C (z 2)) *
    (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0))) * hpyth

/-- The integral over `ℝ³` of a product of functions of the three coordinates is the product of
their integrals. -/
theorem integral_euclidean_three_mul (F₀ F₁ F₂ : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), F₀ (x 0) * F₁ (x 1) * F₂ (x 2) =
      (∫ x, F₀ x) * (∫ x, F₁ x) * ∫ x, F₂ x := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (g := fun y : Fin 3 → ℝ => ∏ i, (![F₀, F₁, F₂] : Fin 3 → ℝ → ℝ) i (y i))
  rw [integral_fintype_prod_volume_eq_prod] at h
  simp only [Fin.prod_univ_three] at h
  exact h

/-- **The Chern–Simons form of the connection with Euler angles.**  When `f` and the
derivatives of `B` and `C` vanish outside the unit interval, the integral over `ℝ³` of the
Chern–Simons form of the flat connection with Euler angles is
`-(∫ f) (∫ B' sin B) (∫ C')`. -/
theorem integral_csForm_eulerAngles (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) (hf0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → f x = 0)
    (hB0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv B x = 0)
    (hC0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv C x = 0) :
    Manifold.integral (𝓡 3) (Manifold.Orientation.euclidean 3)
        ((Connection.eulerAngles hf hB hC).csForm (2 / 3)) =
      -((∫ x, f x) * (∫ x, deriv B x * sin (B x)) * ∫ x, deriv C x) := by
  have hcs : ∀ z, (Connection.eulerAngles hf hB hC).csForm (2 / 3) z =
      ((2 / 3 : ℝ) - 1) • (Connection.eulerAngles hf hB hC).cubicForm z :=
    (Connection.isFlat_eulerAngles hf hB hC).csForm_eq (2 / 3)
  have hval : ∀ z u v w : EuclideanSpace ℝ (Fin 3),
      (Connection.eulerAngles hf hB hC).csForm (2 / 3) z ![u, v, w] =
        -(f (z 0) * (deriv B (z 1) * sin (B (z 1))) * deriv C (z 2)) *
          (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
            u 2 * (v 0 * w 1 - v 1 * w 0)) := by
    intro z u v w
    rw [hcs z]
    refine (ContinuousAlternatingMap.smul_apply _ _ _).trans ?_
    rw [Connection.cubicForm_eulerAngles_apply, smul_eq_mul]
    ring
  have hzero : ∀ z : EuclideanSpace ℝ (Fin 3),
      f (z 0) * (deriv B (z 1) * sin (B (z 1))) * deriv C (z 2) = 0 →
      (Connection.eulerAngles hf hB hC).csForm (2 / 3) z = 0 := by
    intro z hz
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [eq_vecCons_three w]
    refine (hval z (w 0) (w 1) (w 2)).trans ?_
    rw [hz, neg_zero, zero_mul]
    rfl
  have hc : HasCompactSupport (α := EuclideanSpace ℝ (Fin 3))
      (β := EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)
      ((Connection.eulerAngles hf hB hC).csForm (2 / 3)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)
      fun z hz => hzero z ?_
    by_contra hne
    have h0 : z 0 ∈ Icc (0 : ℝ) 1 := by
      by_contra h
      exact hne (by rw [hf0 _ h, zero_mul, zero_mul])
    have h1 : z 1 ∈ Icc (0 : ℝ) 1 := by
      by_contra h
      exact hne (by rw [hB0 _ h, zero_mul, mul_zero, zero_mul])
    have h2 : z 2 ∈ Icc (0 : ℝ) 1 := by
      by_contra h
      exact hne (by rw [hC0 _ h, mul_zero])
    refine hz ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  rw [Manifold.integral_euclidean_of_continuous 3
    (Connection.continuous_csForm (2 / 3) (Connection.eulerAngles hf hB hC)) hc,
    ← integral_euclidean_three_mul, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  rw [single_eq_vecCons]
  refine (hval z _ _ _).trans ?_
  simp

end EulerAngles

section Transition

open Real

/-- Outside the unit interval the derivative of a function of `Real.smoothTransition` is
zero. -/
theorem deriv_comp_smoothTransition_eq_zero (φ : ℝ → ℝ) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv (fun y => φ (smoothTransition y)) x = 0 := by
  rcases lt_or_ge x 0 with h | h
  · have he : (fun y => φ (smoothTransition y)) =ᶠ[nhds x] fun _ => φ 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [smoothTransition.zero_of_nonpos (le_of_lt hy)]
    rw [he.deriv_eq, deriv_const]
  · have h1 : 1 < x := by
      by_contra h1
      exact hx ⟨h, not_lt.1 h1⟩
    have he : (fun y => φ (smoothTransition y)) =ᶠ[nhds x] fun _ => φ 1 := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      rw [smoothTransition.one_of_one_le (le_of_lt hy)]
    rw [he.deriv_eq, deriv_const]

/-- The integral over the line of the derivative of a smooth function of
`Real.smoothTransition` is the difference of its values at `1` and `0`. -/
theorem integral_deriv_comp_smoothTransition {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, deriv (fun y => φ (smoothTransition y)) x = φ 1 - φ 0 := by
  have hh : ContDiff ℝ ∞ fun y => φ (smoothTransition y) :=
    hφ.comp smoothTransition.contDiff
  have h0 : ∀ x, x ∉ Ioc (-1 : ℝ) 2 → deriv (fun y => φ (smoothTransition y)) x = 0 :=
    fun x hx => deriv_comp_smoothTransition_eq_zero φ fun h =>
      hx ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 2),
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hh.differentiable (by simp)).differentiableAt)
      ((hh.continuous_deriv (by simp)).intervalIntegrable _ _),
    smoothTransition.one_of_one_le (by norm_num), smoothTransition.zero_of_nonpos (by norm_num)]

/-- **Flat connections of every value.**  Over `ℝ³` there is, for every real number `r`, a flat
`SU(2)`-connection whose Chern–Simons form has integral `r`. -/
theorem exists_connection_isFlat_integral_csForm (r : ℝ) :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧
        Manifold.integral (𝓡 3) (Manifold.Orientation.euclidean 3) (A.csForm (2 / 3)) = r := by
  have hσ : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hφ : ContDiff ℝ ∞ fun y : ℝ => -r / 2 * y := contDiff_const.mul contDiff_id
  have hf : ContDiff ℝ ∞ (deriv fun y => -r / 2 * smoothTransition y) :=
    (contDiff_infty_iff_deriv.1 (hφ.comp hσ)).2
  have hB : ContDiff ℝ ∞ fun y => π * smoothTransition y := contDiff_const.mul hσ
  refine ⟨Connection.eulerAngles hf hB hσ, Connection.isFlat_eulerAngles hf hB hσ, ?_⟩
  have i0 : ∫ x, deriv (fun y => -r / 2 * smoothTransition y) x = -r / 2 := by
    have h := integral_deriv_comp_smoothTransition hφ
    rw [mul_one, mul_zero, sub_zero] at h
    exact h
  have i1 : ∫ x, deriv (fun y => π * smoothTransition y) x *
      sin (π * smoothTransition x) = 2 := by
    have hcos : ContDiff ℝ ∞ fun y : ℝ => -cos (π * y) :=
      (contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg
    have h := integral_deriv_comp_smoothTransition hcos
    rw [mul_one, mul_zero, cos_pi, cos_zero] at h
    have he : ∀ x, deriv (fun y => -cos (π * smoothTransition y)) x =
        deriv (fun y => π * smoothTransition y) x * sin (π * smoothTransition x) := by
      intro x
      have hd : HasDerivAt (fun y => -cos (π * smoothTransition y))
          (-(-sin (π * smoothTransition x) * deriv (fun y => π * smoothTransition y) x)) x :=
        (hB.differentiable (by simp) x).hasDerivAt.cos.neg
      rw [hd.deriv]
      ring
    rw [← integral_congr_ae (Filter.Eventually.of_forall he), h]
    norm_num
  have i2 : ∫ x, deriv smoothTransition x = 1 := by
    have h := integral_deriv_comp_smoothTransition (φ := fun y => y) contDiff_id
    rw [sub_zero] at h
    exact h
  rw [integral_csForm_eulerAngles hf hB hσ
    (fun x hx => deriv_comp_smoothTransition_eq_zero (fun y => -r / 2 * y) hx)
    (fun x hx => deriv_comp_smoothTransition_eq_zero (fun y => π * y) hx)
    (fun x hx => deriv_comp_smoothTransition_eq_zero (fun y => y) hx), i0, i1, i2]
  ring

end Transition

end Gauge
