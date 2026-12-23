/-
The volume form of a flat connection as the pull-back of the volume form of hyperbolic space.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Gauge.CheegerChernSimons.Primitive
import Canon.Lemmas.Gauge.KirkKlassen.VolumeForm

/-!
# The volume form and the developing map

Let `A` be an `SL(2, ℂ)` connection and `h` a primitive, `dh = h A`, with values in `SL(2, ℂ)`.
The developing map of `A` sends `y` to the point `h(y) · (0, 1)` of hyperbolic space.

* `Gauge.Connection.volumeForm_eq_det`: the volume form of `A` on three tangent vectors is the
  determinant of the velocities of the point `(0, 1)` under the three values of `A`.
* `Gauge.Connection.volumeForm_eq_pullback`: the volume form of `A` is the pull-back of the volume
  form `dx dy dt / t³` of hyperbolic space by the developing map.
-/

open ComplexConjugate Hyperbolic
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- The velocity at the point `(0, 1)` of the upper half-space, in the coordinates
`(Re z, Im z, t)`, of the one-parameter group of a `2 × 2` matrix of trace zero. -/
def halfSpaceVelocity (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![(X 0 1 + conj (X 1 0)).re, (X 0 1 + conj (X 1 0)).im, 2 * (X 0 0).re]

/-- The point `g · (0, 1)` of the upper half-space in coordinates, for an invertible matrix `g` of
determinant one. -/
def halfSpacePoint (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ × ℝ :=
  ((Complex.normSq (g 1 1) + Complex.normSq (g 1 0))⁻¹ •
      (g 0 1 * conj (g 1 1) + g 0 0 * conj (g 1 0)),
    (Complex.normSq (g 1 1) + Complex.normSq (g 1 0))⁻¹)

theorem halfSpacePoint_eq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    halfSpacePoint g = ((g • UpperHalfSpace.mk 0 1 one_pos).z,
      (g • UpperHalfSpace.mk 0 1 one_pos).t) := by
  have h : g • UpperHalfSpace.mk 0 1 one_pos =
      poincareExtension g (UpperHalfSpace.mk 0 1 one_pos) := rfl
  rw [h, halfSpacePoint, poincareExtension]
  simp [div_eq_inv_mul, mul_add]

/-- The derivative of the point `g · (0, 1)`. -/
theorem exists_hasFDerivAt_halfSpacePoint (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : Complex.normSq (g 1 1) + Complex.normSq (g 1 0) ≠ 0) :
    ∃ F' : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ × ℝ, HasFDerivAt halfSpacePoint F' g ∧
      ∀ Y, F' Y = ((Complex.normSq (g 1 1) + Complex.normSq (g 1 0))⁻¹ •
            (g 0 1 * conj (Y 1 1) + Y 0 1 * conj (g 1 1) +
              (g 0 0 * conj (Y 1 0) + Y 0 0 * conj (g 1 0))) -
          ((Y 1 1 * conj (g 1 1) + Y 1 0 * conj (g 1 0)).re * 2 /
              (Complex.normSq (g 1 1) + Complex.normSq (g 1 0)) ^ 2) •
            (g 0 1 * conj (g 1 1) + g 0 0 * conj (g 1 0)),
        -((Y 1 1 * conj (g 1 1) + Y 1 0 * conj (g 1 0)).re * 2) /
          (Complex.normSq (g 1 1) + Complex.normSq (g 1 0)) ^ 2) := by
  set e : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have he : ∀ i j, HasFDerivAt (fun m : Matrix (Fin 2) (Fin 2) ℂ => m i j) (e i j) g := fun i j =>
    (e i j).hasFDerivAt
  have hc : ∀ i j, HasFDerivAt (fun m : Matrix (Fin 2) (Fin 2) ℂ => conj (m i j))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L e i j) g := fun i j =>
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L e i j).hasFDerivAt
  have hw := ((he 0 1).mul (hc 1 1)).add ((he 0 0).mul (hc 1 0))
  have hN := (Complex.reCLM.hasFDerivAt.comp g
    (((he 1 1).mul (hc 1 1)).add ((he 1 0).mul (hc 1 0)))).congr_of_eventuallyEq
      (f₁ := fun m : Matrix (Fin 2) (Fin 2) ℂ => Complex.normSq (m 1 1) + Complex.normSq (m 1 0))
      (Filter.Eventually.of_forall fun m => by simp [Complex.mul_conj])
  have hi := (hasDerivAt_inv hg).comp_hasFDerivAt g hN
  refine ⟨_, (hi.smul hw).prodMk hi, fun Y => ?_⟩
  have heY : ∀ i j, e i j Y = Y i j := fun i j => rfl
  refine Prod.ext ?_ ?_ <;> simp [heY] <;> ring

/-- The linear map `M ↦ g M g*` on the Hermitian matrices `M = X + X*` of trace zero, as a matrix
that acts on rows.  The coordinates of `M` are `(Re M₀₁, Im M₀₁, M₀₀)`, as in `halfSpaceVelocity`.
The image `N` need not have trace zero, and its coordinates are `(Re N₀₁, Im N₀₁, N₁₁)`; so `g = 1`
gives the diagonal matrix with the entries `1`, `1`, `-1`. -/
def congruenceMatrix (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(g 0 1 * conj (g 1 0) + g 0 0 * conj (g 1 1)).re,
      (g 0 1 * conj (g 1 0) + g 0 0 * conj (g 1 1)).im, 2 * (g 1 0 * conj (g 1 1)).re;
    (g 0 1 * conj (g 1 0) - g 0 0 * conj (g 1 1)).im,
      (g 0 0 * conj (g 1 1) - g 0 1 * conj (g 1 0)).re, -(2 * (g 1 0 * conj (g 1 1)).im);
    (g 0 0 * conj (g 1 0) - g 0 1 * conj (g 1 1)).re,
      (g 0 0 * conj (g 1 0) - g 0 1 * conj (g 1 1)).im,
      Complex.normSq (g 1 0) - Complex.normSq (g 1 1)]

theorem det_congruenceMatrix (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (congruenceMatrix g).det =
      -((Complex.normSq (g 1 1) + Complex.normSq (g 1 0)) * Complex.normSq g.det) := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [congruenceMatrix, Complex.normSq_apply]
  ring

/-- The derivative of the point `g · (0, 1)` in the direction `g X`, for `X` of trace zero. -/
theorem halfSpacePoint_deriv_entries (g X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.trace = 0) :
    ![(g 0 1 * conj ((g * X) 1 1) + (g * X) 0 1 * conj (g 1 1) +
          (g 0 0 * conj ((g * X) 1 0) + (g * X) 0 0 * conj (g 1 0))).re,
        (g 0 1 * conj ((g * X) 1 1) + (g * X) 0 1 * conj (g 1 1) +
          (g 0 0 * conj ((g * X) 1 0) + (g * X) 0 0 * conj (g 1 0))).im,
        ((g * X) 1 1 * conj (g 1 1) + (g * X) 1 0 * conj (g 1 0)).re * 2] =
      Matrix.vecMul (halfSpaceVelocity X) (congruenceMatrix g) := by
  have h1 : X 1 1 = -X 0 0 := by
    rw [Matrix.trace_fin_two] at hX
    exact eq_neg_of_add_eq_zero_right hX
  funext i
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      halfSpaceVelocity, congruenceMatrix, h1, Complex.normSq_apply] <;> ring

/-- The triple product of the Hermitian parts of three matrices of trace zero. -/
theorem neg_two_mul_im_trace_hermitianPart {X Y Z : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0)
    (hY : Y.trace = 0) (hZ : Z.trace = 0) :
    -2 * (Matrix.trace (hermitianPart 2 X * (hermitianPart 2 Y * hermitianPart 2 Z -
        hermitianPart 2 Z * hermitianPart 2 Y))).im =
      (Matrix.of ![halfSpaceVelocity X, halfSpaceVelocity Y, halfSpaceVelocity Z]).det := by
  have h : ∀ W : Matrix (Fin 2) (Fin 2) ℂ, W.trace = 0 → W 1 1 = -W 0 0 := fun W hW => by
    rw [Matrix.trace_fin_two] at hW
    exact eq_neg_of_add_eq_zero_right hW
  rw [Matrix.det_fin_three, Matrix.trace_fin_two]
  simp [hermitianPart_apply, Matrix.mul_apply, Fin.sum_univ_two, halfSpaceVelocity, h X hX, h Y hY,
    h Z hZ, Matrix.star_apply]
  ring

/-- The coordinates of the derivative of a quotient. -/
theorem quotient_coordinates (w W : ℂ) (n N : ℝ) :
    ![(N⁻¹ • w - (n / N ^ 2) • W).re, (N⁻¹ • w - (n / N ^ 2) • W).im, -n / N ^ 2] =
      Matrix.vecMul ![w.re, w.im, n]
        !![N⁻¹, 0, 0; 0, N⁻¹, 0; -(W.re / N ^ 2), -(W.im / N ^ 2), -(1 / N ^ 2)] := by
  funext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Complex.smul_re, Complex.smul_im,
      -Complex.real_smul] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The volume form of an `SL(2, ℂ)` connection on three tangent vectors is the determinant of the
velocities of the point `(0, 1)` of the upper half-space under the three values. -/
theorem Connection.volumeForm_eq_det (A : Connection I M (specialLinearMker 2)) (x : M)
    (v : Fin 3 → TangentSpace I x) :
    A.volumeForm x v = (Matrix.of fun i => halfSpaceVelocity (A x ![v i])).det := by
  rw [eq_vecCons_three v, A.volumeForm_apply, neg_two_mul_im_trace_hermitianPart
    (A.trace_eq_zero x _) (A.trace_eq_zero x _) (A.trace_eq_zero x _)]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- **The volume form of an `SL(2, ℂ)` connection is the pull-back of the volume form
`dx dy dt / t³` of hyperbolic space by the developing map** `y ↦ h(y) · (0, 1)`, where `h` is a
primitive of the connection, `dh = h A`. -/
theorem Connection.volumeForm_eq_pullback (A : Connection I M (specialLinearMker 2)) {U : Set M}
    {h : M → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hh : IsUnitPrimitiveOn A U fun y => Matrix.SpecialLinearGroup.toGL (h y)) {x : M}
    (hx : x ∈ U) (v : Fin 3 → TangentSpace I x) :
    let D : M → ℂ × ℝ := fun y => ((h y • UpperHalfSpace.mk 0 1 one_pos).z,
      (h y • UpperHalfSpace.mk 0 1 one_pos).t)
    A.volumeForm x v = (Matrix.of fun i => ![(mfderiv I 𝓘(ℝ, ℂ × ℝ) D x (v i)).1.re,
      (mfderiv I 𝓘(ℝ, ℂ × ℝ) D x (v i)).1.im, (mfderiv I 𝓘(ℝ, ℂ × ℝ) D x (v i)).2]).det /
        (D x).2 ^ 3 := by
  intro D
  set g := (h x : Matrix (Fin 2) (Fin 2) ℂ) with hg
  have hN : Complex.normSq (g 1 1) + Complex.normSq (g 1 0) ≠ 0 := fun h0 => by
    have h1 : 0 < (halfSpacePoint g).2 := by
      rw [hg, halfSpacePoint_eq]
      exact UpperHalfSpace.t_pos _
    simp [halfSpacePoint, h0] at h1
  obtain ⟨F', hF, hF'⟩ := exists_hasFDerivAt_halfSpacePoint g hN
  have hD : D = halfSpacePoint ∘ fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun y => (halfSpacePoint_eq (h y)).symm
  have hd : ∀ w : TangentSpace I x, mfderiv I 𝓘(ℝ, ℂ × ℝ) D x w = F' (g * A x ![w]) := by
    intro w
    have h1 := HasMFDerivAt.comp (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (I'' := 𝓘(ℝ, ℂ × ℝ))
      (g := halfSpacePoint) (f := fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x hF.hasMFDerivAt
      (hh.hasMFDerivAt hx)
    rw [hD, h1.mfderiv]
    exact congrArg F' (hh.deriv_eq x hx w)
  set N := Complex.normSq (g 1 1) + Complex.normSq (g 1 0)
  set W := g 0 1 * conj (g 1 1) + g 0 0 * conj (g 1 0)
  set K : Matrix (Fin 3) (Fin 3) ℝ :=
    !![N⁻¹, 0, 0; 0, N⁻¹, 0; -(W.re / N ^ 2), -(W.im / N ^ 2), -(1 / N ^ 2)]
  set V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => halfSpaceVelocity (A x ![v i])
  have hrow : (Matrix.of fun i => ![(mfderiv I 𝓘(ℝ, ℂ × ℝ) D x (v i)).1.re,
      (mfderiv I 𝓘(ℝ, ℂ × ℝ) D x (v i)).1.im, (mfderiv I 𝓘(ℝ, ℂ × ℝ) D x (v i)).2]) =
      V * congruenceMatrix g * K := by
    funext i
    rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul]
    have h1 := halfSpacePoint_deriv_entries g (A x ![v i]) (A.trace_eq_zero x _)
    change _ = Matrix.vecMul (Matrix.vecMul (halfSpaceVelocity (A x ![v i])) _) K
    rw [← h1]
    change ![_, _, _] = _
    rw [hd, hF']
    exact quotient_coordinates _ W _ N
  have hK : K.det = -(N⁻¹ ^ 4) := by
    rw [Matrix.det_fin_three]
    simp [K]
    field_simp
  have hdet : g.det = 1 := (h x).2
  have hDx : (D x).2 = N⁻¹ := by
    rw [hD]
    rfl
  rw [hrow, Matrix.det_mul, Matrix.det_mul, det_congruenceMatrix, hK, hdet, hDx,
    A.volumeForm_eq_det, map_one]
  change V.det = V.det * -(N * 1) * -(N⁻¹ ^ 4) / N⁻¹ ^ 3
  field_simp

end Gauge
