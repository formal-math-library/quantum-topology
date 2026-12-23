/-
The flat connection `diag (i θ / 2, -i θ / 2) dt` on the circle and its parallel frames.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Circle
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Frames
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Point
import Canon.Lemmas.Gauge.ReidemeisterTorsion.LineConnection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A flat connection on the circle with holonomy

The `SU(2)`-connection `Gauge.circleRotationConnection θ` on the circle `ℝ / ℤ` is the form
`X dt` with `X = diag (i θ / 2, -i θ / 2)`.  It is flat, and its holonomy once round the circle
is `exp X`, which acts on the Lie algebra by the rotation of angle `θ` about the axis of `X`.

Over an arc of the circle, cut open at the angle `c`, its parallel sections of the adjoint
bundle are the constant combinations of the frame `Gauge.rotatingFrame θ c`: the basis
`Gauge.suTwoFrame` of the Lie algebra turned by the angle `-θ t` about its first vector, where
`t` is the angle of the point in `[c, c + 1)`.

* `Gauge.axisRotation α`: the rotation of angle `α` about the first axis of three-space.
* `Gauge.circleRotationConnection θ`: the connection.
* `Gauge.rotatingFrame θ c`: the parallel frame over the circle cut open at the angle `c`.
* `Gauge.mdifferentiableAt_rotatingFrame`: the frame is parallel.
* `Gauge.exists_eq_sum_smul_rotatingFrame`: the parallel sections over an arc are the constant
  combinations of the frame.
* `Gauge.isFrameSystem_circleRotationConnection`: on the circle triangulated by the boundary of
  a triangle these frames are a system of frames, whose transition matrices are the identity
  except one, the rotation of angle `θ`.
* `Gauge.not_isFrameSystem_circleRotationConnection_one`: when `cos θ ≠ 1` no system of frames
  has identity transition matrices.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Manifold IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

/-- The rotation of angle `α` about the first axis of three-space. -/
noncomputable def axisRotation (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos α, -Real.sin α; 0, Real.sin α, Real.cos α]

/-- The rotation of angle zero is the identity. -/
theorem axisRotation_zero : axisRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation]

/-- Rotations about the same axis compose by adding the angles. -/
theorem axisRotation_mul (α β : ℝ) : axisRotation α * axisRotation β = axisRotation (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- The transpose of a rotation is the rotation of the opposite angle. -/
theorem axisRotation_transpose (α : ℝ) : (axisRotation α)ᵀ = axisRotation (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation]

/-- Rotations are orthogonal matrices. -/
theorem axisRotation_transpose_mul_self (α : ℝ) : (axisRotation α)ᵀ * axisRotation α = 1 := by
  rw [axisRotation_transpose, axisRotation_mul, neg_add_cancel, axisRotation_zero]

/-- Rotations are orthogonal matrices. -/
theorem axisRotation_mul_transpose_self (α : ℝ) : axisRotation α * (axisRotation α)ᵀ = 1 := by
  rw [axisRotation_transpose, axisRotation_mul, add_neg_cancel, axisRotation_zero]

/-- The element `diag (i θ / 2, -i θ / 2)` of the Lie algebra of `SU(2)`. -/
noncomputable def rotationGenerator (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (θ / 2) • !![Complex.I, 0; 0, -Complex.I]

/-- The matrix `diag (i θ / 2, -i θ / 2)` lies in the Lie algebra of `SU(2)`. -/
theorem rotationGenerator_mem_lieAlgebra (θ : ℝ) :
    rotationGenerator θ ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  intro t
  have h := diagonal_mem_lieAlgebra_specialUnitaryGroup (t * (θ / 2))
  rw [mul_smul] at h
  exact h

section Connection

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The connection `X dt` on the circle `ℝ / ℤ`, for an element `X` of the Lie algebra of `G`:
its value on a tangent vector `v` is `v • X`. -/
noncomputable def circleConnectionOf (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    Connection (𝓡 1) (FlatTorus 1) G where
  toFun := circleForm X
  smooth' := isSmoothForm_circleForm X
  mem_lieAlgebra' := by
    intro x v t
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv]
    have h := hX (t * (show EuclideanSpace ℝ (Fin 1) from v 0) 0)
    rw [mul_smul] at h
    exact (congrArg (fun Y : 𝔸 => NormedSpace.exp (t • Y)) (circleForm_apply X x (v 0))).symm ▸ h

/-- The value of the connection `X dt` on a tangent vector `v` is `v • X`. -/
theorem circleConnectionOf_apply (X : 𝔸) (hX : X ∈ lieAlgebra G) (q : FlatTorus 1)
    (v : EuclideanSpace ℝ (Fin 1)) : circleConnectionOf X hX q ![v] = v 0 • X :=
  circleForm_apply X q v

/-- Every connection on the circle is flat: the circle has no forms of degree two. -/
theorem isFlat_circle (A : Connection (𝓡 1) (FlatTorus 1) G) : A.IsFlat := fun x =>
  congrFun (Manifold.eq_zero_of_finrank_lt (by simp) A.curvature) x

end Connection

/-- The `SU(2)`-connection `diag (i θ / 2, -i θ / 2) dt` on the circle `ℝ / ℤ`. -/
noncomputable def circleRotationConnection (θ : ℝ) :
    Connection (𝓡 1) (FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  circleConnectionOf (rotationGenerator θ) (rotationGenerator_mem_lieAlgebra θ)

/-- The value of the connection `diag (i θ / 2, -i θ / 2) dt` on a tangent vector `v`. -/
theorem circleRotationConnection_apply (θ : ℝ) (q : FlatTorus 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    circleRotationConnection θ q ![v] = v 0 • rotationGenerator θ :=
  circleForm_apply _ q v

/-- The basis of the Lie algebra of `SU(2)` obtained from `suTwoFrame` by the rotation of angle
`-θ t` about its first vector: the value at the parameter `t` of the parallel frame of the
connection `diag (i θ / 2, -i θ / 2) dt`. -/
noncomputable def turnedFrame (θ t : ℝ) (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotatedFrame (axisRotation (-(θ * t))) j

/-- The first vector of the frame `turnedFrame θ t` is the first vector of `suTwoFrame`. -/
theorem turnedFrame_zero (θ t : ℝ) : turnedFrame θ t 0 = suTwoFrame 0 := by
  simp [turnedFrame, rotatedFrame, axisRotation, Fin.sum_univ_three]

/-- The second vector of the frame `turnedFrame θ t`. -/
theorem turnedFrame_one (θ t : ℝ) :
    turnedFrame θ t 1 = Real.cos (θ * t) • suTwoFrame 1 + (-Real.sin (θ * t)) • suTwoFrame 2 := by
  simp [turnedFrame, rotatedFrame, axisRotation, Fin.sum_univ_three]

/-- The third vector of the frame `turnedFrame θ t`. -/
theorem turnedFrame_two (θ t : ℝ) :
    turnedFrame θ t 2 = Real.sin (θ * t) • suTwoFrame 1 + Real.cos (θ * t) • suTwoFrame 2 := by
  simp [turnedFrame, rotatedFrame, axisRotation, Fin.sum_univ_three]

/-- The frame `turnedFrame θ t` satisfies the equation of the parallel sections of the adjoint
bundle, `s' = s X - X s` with `X = diag (i θ / 2, -i θ / 2)`. -/
theorem hasDerivAt_turnedFrame (θ : ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun t => turnedFrame θ t j)
      (turnedFrame θ t j * rotationGenerator θ - rotationGenerator θ * turnedFrame θ t j) t := by
  have hm : HasDerivAt (fun t : ℝ => θ * t) θ t := by
    simpa using (hasDerivAt_id t).const_mul θ
  have hc : HasDerivAt (fun t : ℝ => Real.cos (θ * t)) (-Real.sin (θ * t) * θ) t := hm.cos
  have hs : HasDerivAt (fun t : ℝ => Real.sin (θ * t)) (Real.cos (θ * t) * θ) t := hm.sin
  have h0 : HasDerivAt (fun t => turnedFrame θ t 0)
      (turnedFrame θ t 0 * rotationGenerator θ - rotationGenerator θ * turnedFrame θ t 0) t := by
    have hz : turnedFrame θ t 0 * rotationGenerator θ - rotationGenerator θ * turnedFrame θ t 0 =
        0 := by
      rw [turnedFrame_zero]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [suTwoFrame, rotationGenerator] <;> ring
    rw [hz, funext (turnedFrame_zero θ)]
    exact hasDerivAt_const t _
  have h1 : HasDerivAt (fun t => turnedFrame θ t 1)
      (turnedFrame θ t 1 * rotationGenerator θ - rotationGenerator θ * turnedFrame θ t 1) t := by
    have hz : turnedFrame θ t 1 * rotationGenerator θ - rotationGenerator θ * turnedFrame θ t 1 =
        (-Real.sin (θ * t) * θ) • suTwoFrame 1 + (-(Real.cos (θ * t) * θ)) • suTwoFrame 2 := by
      rw [turnedFrame_one]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [suTwoFrame, rotationGenerator] <;>
        first | ring1 | (ring_nf; simp [Complex.I_sq]; done) | (ring_nf; simp [Complex.I_sq]; ring1)
    rw [hz, funext (turnedFrame_one θ)]
    exact (hc.smul_const (suTwoFrame 1)).add (hs.neg.smul_const (suTwoFrame 2))
  have h2 : HasDerivAt (fun t => turnedFrame θ t 2)
      (turnedFrame θ t 2 * rotationGenerator θ - rotationGenerator θ * turnedFrame θ t 2) t := by
    have hz : turnedFrame θ t 2 * rotationGenerator θ - rotationGenerator θ * turnedFrame θ t 2 =
        (Real.cos (θ * t) * θ) • suTwoFrame 1 + (-Real.sin (θ * t) * θ) • suTwoFrame 2 := by
      rw [turnedFrame_two]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [suTwoFrame, rotationGenerator] <;>
        first | ring1 | (ring_nf; simp [Complex.I_sq]; done) | (ring_nf; simp [Complex.I_sq]; ring1)
    rw [hz, funext (turnedFrame_two θ)]
    exact (hs.smul_const (suTwoFrame 1)).add (hc.smul_const (suTwoFrame 2))
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- The frame `turnedFrame θ t` is orthonormal for `-tr (X Y)`. -/
theorem turnedFrame_orthonormal (θ t : ℝ) (i j : Fin 3) :
    -(turnedFrame θ t i * turnedFrame θ t j).trace = if i = j then 1 else 0 :=
  rotatedFrame_orthonormal (axisRotation_transpose_mul_self _) i j

/-- The vectors of the frame `turnedFrame θ t` lie in the Lie algebra of `SU(2)`. -/
theorem turnedFrame_mem_span (θ t : ℝ) (j : Fin 3) :
    turnedFrame θ t j ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
  rotatedFrame_mem_span _ j

/-- The frame at the parameter `t - δ` in the frame at the parameter `t`: the coordinates are
the entries of the rotation of angle `θ δ`. -/
theorem turnedFrame_sub (θ t δ : ℝ) (j : Fin 3) :
    turnedFrame θ (t - δ) j = ∑ i, axisRotation (θ * δ) i j • turnedFrame θ t i := by
  have h := rotatedFrame_eq_sum (axisRotation (-(θ * (t - δ))))
    (axisRotation_mul_transpose_self (-(θ * t))) j
  rw [axisRotation_transpose, axisRotation_mul] at h
  have e : - -(θ * t) + -(θ * (t - δ)) = θ * δ := by ring
  rw [e] at h
  exact h

/-- Every element of the Lie algebra of `SU(2)` is the combination of the frame
`turnedFrame θ t` whose coefficients are its inner products with the vectors of the frame. -/
theorem eq_sum_traceForm_smul_turnedFrame (θ t : ℝ) {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))) :
    Y = ∑ j, traceForm 2 (turnedFrame θ t j) Y • turnedFrame θ t j := by
  obtain ⟨h1, h2⟩ := conjTranspose_eq_neg_of_mem_span_lieAlgebra hY
  obtain ⟨a, ha⟩ := exists_coordinates_suTwoFrame h1 h2
  have hP := axisRotation_mul_transpose_self (-(θ * t))
  have hY' : Y = ∑ j : Fin 3, (∑ i, a i * axisRotation (-(θ * t)) i j) • turnedFrame θ t j := by
    rw [ha]
    simp only [Finset.sum_smul, ← smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum]
    exact congrArg _ (suTwoFrame_eq_sum_rotatedFrame hP i)
  have hc : ∀ j, traceForm 2 (turnedFrame θ t j) Y =
      ∑ i, a i * axisRotation (-(θ * t)) i j := by
    intro j
    refine traceForm_eq_of_neg_trace_eq ?_
    conv_lhs => rw [hY']
    exact neg_trace_mul_sum_smul (turnedFrame θ t) (turnedFrame_orthonormal θ t) _ j
  conv_lhs => rw [hY']
  exact Finset.sum_congr rfl fun j _ => by rw [hc j]

/-- The parallel frame of the connection `diag (i θ / 2, -i θ / 2) dt` over the circle cut open
at the angle `c`: at a point of angle `t` in `[c, c + 1)` it is the basis `suTwoFrame` of the Lie
algebra turned by the angle `-θ t` about its first vector. -/
noncomputable def rotatingFrame (θ c : ℝ) (j : Fin 3) (q : FlatTorus 1) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  turnedFrame θ (circleLift c q) j

/-- At the point of angle `t` in `[c, c + 1)` the frame `rotatingFrame θ c` is the frame
`turnedFrame θ t`. -/
theorem rotatingFrame_angle (θ : ℝ) {c t : ℝ} (h1 : c ≤ t) (h2 : t < c + 1) (j : Fin 3) :
    rotatingFrame θ c j (FlatTorus.angle t) = turnedFrame θ t j := by
  unfold rotatingFrame
  rw [circleLift_angle, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, add_sub_cancel]

/-- **The frame is parallel.**  Off the point of angle `c`, the sections `rotatingFrame θ c j`
are differentiable, and their derivative is `s X - X s` with `X = diag (i θ / 2, -i θ / 2)`:
they are parallel sections of the adjoint bundle for the connection `X dt`. -/
theorem mdifferentiableAt_rotatingFrame (θ c : ℝ) (j : Fin 3) {q : FlatTorus 1}
    (hq : q ≠ FlatTorus.angle c) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (rotatingFrame θ c j) q ∧
      ∀ v : EuclideanSpace ℝ (Fin 1),
        mfderiv (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (rotatingFrame θ c j) q v =
          v 0 • (rotatingFrame θ c j q * rotationGenerator θ -
            rotationGenerator θ * rotatingFrame θ c j q) := by
  have hzq : FlatTorus.proj (FlatTorus.lift q) = q := FlatTorus.proj_lift q
  set z := FlatTorus.lift q with hz
  have hev : (rotatingFrame θ c j ∘ FlatTorus.proj) =ᶠ[𝓝 z]
      fun x => turnedFrame θ (x 0 - ⌊z 0 - c⌋) j := by
    filter_upwards [eventually_circleLift_proj_sub (hzq ▸ hq)] with x hx
    show turnedFrame θ (circleLift c (FlatTorus.proj x)) j = _
    rw [hx]
  have hval : rotatingFrame θ c j q = turnedFrame θ (z 0 - ⌊z 0 - c⌋) j := by
    have h := hev.self_of_nhds
    simp only [Function.comp_apply, hzq] at h
    exact h
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => x 0 - (⌊z 0 - c⌋ : ℝ))
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) z :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).sub_const _
  have hlin := (hasDerivAt_turnedFrame θ j (z 0 - ⌊z 0 - c⌋)).hasFDerivAt.comp z h1
  have hd := hlin.congr_of_eventuallyEq hev
  obtain ⟨hmd, hmf⟩ := mdifferentiableAt_flatTorus_of_comp hd.differentiableAt
  rw [hzq] at hmd hmf
  refine ⟨hmd, fun v => ?_⟩
  rw [hmf v, hd.fderiv, hval]
  rfl

/-- The linear form `Y ↦ -Re tr Y` on the complex matrices of size two, as a continuous linear
form over the real numbers. -/
noncomputable def negReTrace : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (-(Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin 2) ℝ ℂ))

/-- The value of the linear form `negReTrace`. -/
theorem negReTrace_apply (Y : Matrix (Fin 2) (Fin 2) ℂ) : negReTrace Y = -Y.trace.re :=
  rfl

/-- The form `-Re tr (X Y)` is the linear form `negReTrace` on the product. -/
theorem traceForm_eq_negReTrace_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm 2 X Y = negReTrace (X * Y) :=
  rfl

/-- **Parallel sections over an arc.**  Let `U` be an open connected set of the circle that does
not contain the point of angle `c`, and let `s` be a function with values in the Lie algebra of
`SU(2)` that is differentiable on `U` with `ds = s A - A s` there, for the connection
`A = diag (i θ / 2, -i θ / 2) dt`.  Then on `U` the function `s` is a combination with constant
coefficients of the frame `rotatingFrame θ c`. -/
theorem exists_eq_sum_smul_rotatingFrame (θ : ℝ) {U : Set (FlatTorus 1)} (hU : IsOpen U)
    (hc : IsPreconnected U) {c : ℝ} (hcut : ∀ x ∈ U, x ≠ FlatTorus.angle c)
    {s : FlatTorus 1 → Matrix (Fin 2) (Fin 2) ℂ}
    (hs : ∀ x ∈ U,
      s x ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) ∧
      MDifferentiableAt (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x ∧
      ∀ v : EuclideanSpace ℝ (Fin 1),
        mfderiv (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x v =
          s x * circleRotationConnection θ x ![v] - circleRotationConnection θ x ![v] * s x) :
    ∃ a : Fin 3 → ℝ, ∀ x ∈ U, s x = ∑ j, a j • rotatingFrame θ c j x := by
  -- the coordinates of `s` in the frame
  set a : Fin 3 → FlatTorus 1 → ℝ := fun j x => negReTrace (rotatingFrame θ c j x * s x) with ha
  have hcoord : ∀ x ∈ U, s x = ∑ j, a j x • rotatingFrame θ c j x := fun x hx =>
    eq_sum_traceForm_smul_turnedFrame θ (circleLift c x) (hs x hx).1
  -- they have vanishing derivative on `U`
  have hder : ∀ j, ∀ x ∈ U, HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (a j) x
      (0 : TangentSpace (𝓡 1) x →L[ℝ] ℝ) := by
    intro j x hx
    obtain ⟨s', hsd, hsv⟩ : ∃ s' : TangentSpace (𝓡 1) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        HasMFDerivAt (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x s' ∧
        ∀ v : EuclideanSpace ℝ (Fin 1), s' v = s x * circleRotationConnection θ x ![v] -
          circleRotationConnection θ x ![v] * s x :=
      ⟨_, (hs x hx).2.1.hasMFDerivAt, (hs x hx).2.2⟩
    obtain ⟨e', hed, hev⟩ : ∃ e' : TangentSpace (𝓡 1) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        HasMFDerivAt (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (rotatingFrame θ c j) x e' ∧
        ∀ v : EuclideanSpace ℝ (Fin 1), e' v = v 0 • (rotatingFrame θ c j x * rotationGenerator θ -
          rotationGenerator θ * rotatingFrame θ c j x) :=
      ⟨_, (mdifferentiableAt_rotatingFrame θ c j (hcut x hx)).1.hasMFDerivAt,
        (mdifferentiableAt_rotatingFrame θ c j (hcut x hx)).2⟩
    have hprod : HasMFDerivAt (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (rotatingFrame θ c j * s) x
        (rotatingFrame θ c j x • s' + MulOpposite.op (s x) • e') :=
      hed.mul' hsd
    have hcomp : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (a j) x
        (negReTrace.comp (rotatingFrame θ c j x • s' + MulOpposite.op (s x) • e')) :=
      (negReTrace.hasMFDerivAt (x := (rotatingFrame θ c j * s) x)).comp x hprod
    have key : ∀ v : EuclideanSpace ℝ (Fin 1), negReTrace (rotatingFrame θ c j x *
          (s x * v 0 • rotationGenerator θ - v 0 • rotationGenerator θ * s x) +
        v 0 • (rotatingFrame θ c j x * rotationGenerator θ -
          rotationGenerator θ * rotatingFrame θ c j x) * s x) = 0 := by
      intro v
      have e2 : rotatingFrame θ c j x *
            (s x * v 0 • rotationGenerator θ - v 0 • rotationGenerator θ * s x) +
          v 0 • (rotatingFrame θ c j x * rotationGenerator θ -
            rotationGenerator θ * rotatingFrame θ c j x) * s x =
          v 0 • (rotatingFrame θ c j x * s x * rotationGenerator θ -
            rotationGenerator θ * (rotatingFrame θ c j x * s x)) := by
        simp only [mul_sub, sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        abel
      rw [e2, negReTrace_apply, Matrix.trace_smul, Matrix.trace_sub,
        Matrix.trace_mul_comm (rotatingFrame θ c j x * s x) (rotationGenerator θ), sub_self,
        smul_zero]
      simp
    have hsv' : ∀ v : EuclideanSpace ℝ (Fin 1),
        s' v = s x * v 0 • rotationGenerator θ - v 0 • rotationGenerator θ * s x := fun v => by
      rw [hsv v, circleRotationConnection_apply]
    have hzero : (negReTrace : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ).comp
        (rotatingFrame θ c j x • s' + MulOpposite.op (s x) • e') = 0 :=
      ContinuousLinearMap.ext fun v =>
        (congrArg negReTrace (congrArg₂ (fun p q : Matrix (Fin 2) (Fin 2) ℂ =>
          rotatingFrame θ c j x * p + q * s x) (hsv' v) (hev v))).trans (key v)
    rw [hzero] at hcomp
    exact hcomp
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · refine ⟨fun j => a j x₀, fun x hx => ?_⟩
    rw [hcoord x hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected hU hc
      (fun y hy => (hder j y hy).mdifferentiableAt) (fun y hy => (hder j y hy).mfderiv) hx hx₀]

/-- Over an open set of the circle that does not contain the point of angle `c`, the sections
`rotatingFrame θ c j`, cut off outside the set, are parallel sections of the adjoint bundle for
the connection `diag (i θ / 2, -i θ / 2) dt`. -/
theorem indicator_rotatingFrame_mem_parallelSections (θ : ℝ) {c : ℝ} {U : Set (FlatTorus 1)}
    (hU : IsOpen U) (hcut : ∀ x ∈ U, x ≠ FlatTorus.angle c) (j : Fin 3) :
    U.indicator (rotatingFrame θ c j) ∈ parallelSections (circleRotationConnection θ) U := by
  intro x
  refine ⟨fun hx => Set.indicator_of_notMem hx _, fun hx => ?_⟩
  obtain ⟨h2, h3⟩ := mdifferentiableAt_rotatingFrame θ c j (hcut x hx)
  have hev : U.indicator (rotatingFrame θ c j) =ᶠ[𝓝 x] rotatingFrame θ c j := by
    filter_upwards [hU.mem_nhds hx] with y hy using Set.indicator_of_mem hy _
  have hxs : U.indicator (rotatingFrame θ c j) x = rotatingFrame θ c j x :=
    Set.indicator_of_mem hx _
  refine ⟨by rw [hxs]; exact turnedFrame_mem_span θ _ j, h2.congr_of_eventuallyEq hev,
    fun v => ?_⟩
  have hmf := hev.mfderiv_eq (I := 𝓡 1) (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
  rw [hxs]
  refine (congrArg (fun L : TangentSpace (𝓡 1) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
    hmf).trans ?_
  refine (h3 v).trans ?_
  have hA := circleRotationConnection_apply θ x v
  rw [hA]
  simp only [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- **A system of frames with holonomy.**  On the circle triangulated by the boundary of a
triangle, the connection `diag (i θ / 2, -i θ / 2) dt` has the system of frames
`rotatingFrame θ (circleCut s)`, cut off outside the open stars, orthonormal for `-Re tr (X Y)`.
Its transition matrices are the identity, except from the vertex `0` to the edge `{0, 2}`, across
which the angle jumps by a full turn: there it is the rotation of angle `θ` about the first axis,
the holonomy of the connection in the adjoint representation. -/
theorem isFrameSystem_circleRotationConnection (θ : ℝ) :
    IsFrameSystem (circleRotationConnection θ) (traceForm 2) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator (rotatingFrame θ (circleCut s) j))
      (twistPolygonMatrix 0 (axisRotation θ)) := by
  refine ⟨fun s hs => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := openStar_nonempty circleTriangulation hs
    refine LinearIndependent.of_comp (LinearMap.proj x₀) ?_
    have h1 : (LinearMap.proj x₀ : (FlatTorus 1 → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] _) ∘
        (fun j => (openStarB circleTriangulation s).indicator
          (rotatingFrame θ (circleCut s) j)) =
        rotatedFrame (axisRotation (-(θ * circleLift (circleCut s) x₀))) := by
      funext j
      simp [Set.indicator_of_mem hx₀, rotatingFrame, turnedFrame]
    exact h1 ▸ linearIndependent_rotatedFrame (axisRotation_transpose_mul_self _)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact indicator_rotatingFrame_mem_parallelSections θ (isOpen_openStar circleTriangulation s)
        (fun x hx => ne_angle_circleCut hs hx) j
    · intro f hf
      obtain ⟨a, ha⟩ := exists_eq_sum_smul_rotatingFrame θ (isOpen_openStar circleTriangulation s)
        (isPreconnected_openStar circleTriangulation hs) (fun x hx => ne_angle_circleCut hs hx)
        (s := f) (fun x hx => ⟨((hf x).2 hx).1, ((hf x).2 hx).2.1, fun v => ((hf x).2 hx).2.2 v⟩)
      have hfe : f = ∑ j : Fin 3, a j •
          ((openStarB circleTriangulation s).indicator (rotatingFrame θ (circleCut s) j)) := by
        funext y
        rw [Finset.sum_apply]
        by_cases hy : y ∈ openStarB circleTriangulation s
        · simp only [Pi.smul_apply, Set.indicator_of_mem hy]
          exact ha y hy
        · simp only [Pi.smul_apply, Set.indicator_of_notMem hy, smul_zero,
            Finset.sum_const_zero]
          exact (hf y).1 hy
      rw [hfe]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro x hx i j
    simp only [Set.indicator_of_mem hx]
    exact traceForm_eq_ite_of_neg_trace_eq (turnedFrame_orthonormal θ _) i j
  · intro s hs s' hs' hss' x hx j
    have hx' : x ∈ openStarB circleTriangulation s := openStar_anti circleTriangulation hss' hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    have hlift := circleLift_circleCut hs hs' hss' hx
    unfold rotatingFrame twistPolygonMatrix
    rw [hlift, turnedFrame_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (Fin.last (0 + 2) : Fin (0 + 3)) = (2 : Fin 3) := rfl
    rw [h2]
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero, axisRotation_zero]

/-- **The connection has holonomy.**  When `cos θ ≠ 1`, no system of frames of the connection
`diag (i θ / 2, -i θ / 2) dt` on the triangulated circle has identity transition matrices: going
once round the circle turns a parallel frame by the angle `θ`. -/
theorem not_isFrameSystem_circleRotationConnection_one {θ : ℝ} (hθ : Real.cos θ ≠ 1)
    (e : Finset (Fin circleTriangulation.numVertices) → Fin 3 → FlatTorus 1 →
      Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ IsFrameSystem (circleRotationConnection θ) (traceForm 2) circleTriangulation e
      (fun _ _ => 1) := by
  intro hFS
  obtain ⟨P, hP, hconj⟩ := (isFrameSystem_circleRotationConnection θ).exists_orthogonal hFS
  have hf : ∀ s : Finset (Fin 3), s.Nonempty ∧ s ≠ Finset.univ →
      s ∈ faces circleTriangulation := fun s h => mem_faces_circleTriangulation h
  -- the change of frames is carried along the inclusions of the faces
  have key : ∀ s s' : Finset (Fin 3), s ∈ faces circleTriangulation →
      s' ∈ faces circleTriangulation → s ⊆ s' →
      P s' = twistPolygonMatrix 0 (axisRotation θ) s s' * P s := by
    intro s s' hs hs' hss'
    have h1 := hconj s hs s' hs' hss'
    have h2 : P s' * (P s')ᵀ = 1 := mul_eq_one_comm.1 (hP s' hs')
    calc P s' = P s' * ((P s')ᵀ * twistPolygonMatrix 0 (axisRotation θ) s s' * P s) := by
          rw [← h1, mul_one]
      _ = twistPolygonMatrix 0 (axisRotation θ) s s' * P s := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have h0 := hf {0} (by decide)
  have h1 := hf {1} (by decide)
  have h2 := hf {2} (by decide)
  have h01 := hf {0, 1} (by decide)
  have h12 := hf {1, 2} (by decide)
  have h02 := hf {0, 2} (by decide)
  have hone : ∀ s s' : Finset (Fin 3), ¬ (s = {0} ∧ s' = {0, 2}) →
      twistPolygonMatrix 0 (axisRotation θ) s s' = 1 := fun s s' h => if_neg h
  have e1 := key {0} {0, 1} h0 h01 (by decide)
  have e2 := key {1} {0, 1} h1 h01 (by decide)
  have e3 := key {1} {1, 2} h1 h12 (by decide)
  have e4 := key {2} {1, 2} h2 h12 (by decide)
  have e5 := key {2} {0, 2} h2 h02 (by decide)
  have e6 := key {0} {0, 2} h0 h02 (by decide)
  rw [hone _ _ (by decide), Matrix.one_mul] at e1 e2 e3 e4 e5
  have e7 : twistPolygonMatrix 0 (axisRotation θ) {0} {0, 2} = axisRotation θ := if_pos ⟨rfl, rfl⟩
  rw [e7] at e6
  have e8 : P {0} = axisRotation θ * P {0} := by
    rw [← e6, e5, ← e4, e3, ← e2, e1]
  have e9 : axisRotation θ = 1 := by
    have h3 : P {0} * (P {0})ᵀ = 1 := mul_eq_one_comm.1 (hP {0} h0)
    calc axisRotation θ = axisRotation θ * (P {0} * (P {0})ᵀ) := by rw [h3, mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, ← e8, h3]
  have e10 := congrFun (congrFun e9 1) 1
  simp [axisRotation] at e10
  exact hθ e10

end Gauge
