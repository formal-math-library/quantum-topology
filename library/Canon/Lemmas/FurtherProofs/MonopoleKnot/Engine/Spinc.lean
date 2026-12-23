/-
Spin-c structures on Riemannian four-manifolds in frames that need not be continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Spin-c structures in dimension four

The spinors of a spin-c structure on an oriented Riemannian four-manifold are the sections of two
bundles of quaternions.  A vector acts from the positive to the negative spinors by left
multiplication with the conjugate of the corresponding quaternion, and the complex numbers act on
the right.  Both actions are parallel, which determines the connections up to an imaginary form, the
connection on the determinant line.

All other connections are given by real one-forms: half of the difference of the connections on the
determinant line.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle T`: a spin-c structure with a connection.
* `FurtherProofs.MonopoleKnot.SpincBundle.covariant`: the covariant derivative of a spinor.
* `FurtherProofs.MonopoleKnot.SpincBundle.dirac`: the Dirac operator.
* `FurtherProofs.MonopoleKnot.gaugeForm`: the real form of `g⁻¹ dg`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.covariant_phase`: gauge transformations.
* `FurtherProofs.MonopoleKnot.SpincBundle.dirac_phase`: the Dirac operator of the transform.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The quaternion with the given coordinates. -/
def toQuaternion (v : PiLp 2 fun _ : Fin 4 => ℝ) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm v

/-- The Clifford multiplication of a vector, given by its coordinates in an orthonormal frame, and a
positive spinor. -/
def clifford : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.mk₂ ℝ (fun v p => star (toQuaternion v) * p)
    (fun v w p => by rw [toQuaternion, map_add, star_add, add_mul]; rfl)
    (fun c v p => by rw [toQuaternion, map_smul, Quaternion.star_smul, smul_mul_assoc]; rfl)
    (fun v p q => mul_add _ _ _) fun c v p => mul_smul_comm _ _ _

theorem clifford_apply (v : PiLp 2 fun _ : Fin 4 => ℝ) (p : ℍ[ℝ]) :
    clifford v p = star (toQuaternion v) * p := rfl

theorem clifford_single_zero (p : ℍ[ℝ]) : clifford (EuclideanSpace.single 0 1) p = p := by
  have h (v : PiLp 2 fun _ : Fin 4 => ℝ) : toQuaternion v = ⟨v 0, v 1, v 2, v 3⟩ := rfl
  have h1 : toQuaternion (EuclideanSpace.single 0 1) = 1 := by
    rw [h]
    ext <;> simp
  rw [clifford_apply, h1, star_one, one_mul]

/-- The product of a complex number and a spinor. -/
def phase : ℂ →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.mk₂ ℝ (fun z p => p * (z : ℍ[ℝ]))
    (fun z w p => by rw [Quaternion.coeComplex_add, mul_add])
    (fun c z p => by
      have h : ((c • z : ℂ) : ℍ[ℝ]) = c • (z : ℍ[ℝ]) := by ext <;> simp
      rw [h, mul_smul_comm])
    (fun z p q => add_mul _ _ _) fun c z p => smul_mul_assoc _ _ _

theorem phase_apply (z : ℂ) (p : ℍ[ℝ]) : phase z p = p * (z : ℍ[ℝ]) := rfl

theorem phase_mul (z w : ℂ) (p : ℍ[ℝ]) : phase (z * w) p = phase z (phase w p) := by
  rw [mul_comm, phase_apply, Quaternion.coeComplex_mul, ← mul_assoc, phase_apply, phase_apply]

theorem phase_comm (z w : ℂ) (p : ℍ[ℝ]) : phase z (phase w p) = phase w (phase z p) := by
  rw [← phase_mul, mul_comm, phase_mul]

theorem phase_one (p : ℍ[ℝ]) : phase 1 p = p := by
  rw [phase_apply, Quaternion.coeComplex_one, mul_one]

theorem phase_eq (z : ℂ) (p : ℍ[ℝ]) : phase z p = z.re • p + z.im • phase Complex.I p := by
  have h : z = z.re • 1 + z.im • Complex.I := by simp [Complex.re_add_im]
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, phase_one]

theorem clifford_phase (v : PiLp 2 fun _ : Fin 4 => ℝ) (z : ℂ) (p : ℍ[ℝ]) :
    clifford v (phase z p) = phase z (clifford v p) := (mul_assoc _ _ _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A spin-c structure on a Riemannian four-manifold with a connection: the bundles of the positive
and the negative spinors, on which the complex numbers and the vectors act by parallel maps. -/
structure SpincBundle (T : MetricFrame I M 4) where
  /-- The positive spinors. -/
  plus : MetricBundle T ℍ[ℝ]
  /-- The negative spinors. -/
  minus : MetricBundle T ℍ[ℝ]
  isParallel_plus : IsParallel plus plus (phase Complex.I)
  isParallelPairing_clifford :
    IsParallelPairing (MetricBundle.trivial T ℝ).forms plus minus clifford

variable {T : MetricFrame I M 4} {x : M} {i : Fin 4}

variable (T) in
/-- The real form of `g⁻¹ dg` for a map `g` to the unit circle. -/
def gaugeForm (g : M → ℂ) (x : M) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 fun i => ((g x)⁻¹ * frameDeriv T.frame i g x).im

omit [CompleteSpace E] in
/-- The derivative of a map to the unit circle. -/
theorem frameDeriv_eq_gaugeForm_smul {g : M → ℂ} (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1) (i : Fin 4) :
    frameDeriv T.frame i g x = gaugeForm T g x i • (Complex.I * g x) := by
  have hd := MetricBundle.frameDeriv_inner (i := i) (MetricBundle.isDiffAt_trivial.2 hg)
    (MetricBundle.isDiffAt_trivial (T := T).2 hg)
  have h2 : (fun y => inner ℝ (g y) (g y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [h1] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have h3 : frameDeriv T.frame i (fun y => inner ℝ (g y) (g y)) x = 0 :=
    (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.frame i x)) h2.mfderiv_eq).trans
      (frameDeriv_fun_const _ _ _ _)
  rw [h3, MetricBundle.deriv_trivial, real_inner_comm] at hd
  have h0 : g x ≠ 0 := norm_ne_zero_iff.1 (by rw [h1.self_of_nhds]; exact one_ne_zero)
  have h4 : ((g x)⁻¹ * frameDeriv T.frame i g x).re = 0 := by
    have h5 : (g x)⁻¹ = (starRingEnd ℂ) (g x) := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1.self_of_nhds]
      simp
    have h6 : inner ℝ (g x) (frameDeriv T.frame i g x) = 0 := self_eq_neg.1
        (add_eq_zero_iff_eq_neg.1 hd.symm)
    rw [h5]
    simpa [Complex.inner, mul_comm] using h6
  have h7 : (g x)⁻¹ * frameDeriv T.frame i g x = gaugeForm T g x i • Complex.I := by
    rw [gaugeForm, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im ((g x)⁻¹ * frameDeriv T.frame i g x), h4]
    simp
  rw [← smul_mul_assoc, ← h7]
  field_simp

namespace SpincBundle

variable (S : SpincBundle T)

theorem isParallelPairing_phase :
    IsParallelPairing (MetricBundle.trivial T ℂ) S.plus S.plus phase where
  turn hk z p := by
    rw [phase_eq, map_add, map_smul, map_smul, S.isParallel_plus.turn hk, ← phase_eq]
    rfl
  form hk i z p := by
    rw [phase_eq, map_add, map_smul, map_smul, S.isParallel_plus.form hk, ← phase_eq]
    simp

/-- The complex numbers act on the negative spinors by parallel maps. -/
theorem isParallel_minus : IsParallel S.minus S.minus (phase Complex.I) where
  turn {k x} hk p := by
    have h1 := S.isParallelPairing_clifford.turn hk (EuclideanSpace.single 0 1)
    simp only [clifford_single_zero] at h1
    rw [h1, S.isParallel_plus.turn hk, clifford_phase, ← h1]
  form {k x} hk i p := by
    have h1 := S.isParallelPairing_clifford.form hk i (EuclideanSpace.single 0 1)
    simp only [clifford_single_zero] at h1
    rw [h1, S.isParallel_plus.form hk, clifford_phase, ← map_add, ← h1]

/-- The covariant derivative of the spinor `φ` along the frame for the connection given by the
form `a`. -/
def covariant (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (φ : M → ℍ[ℝ]) (i : Fin 4) (x : M) : ℍ[ℝ] :=
  S.plus.deriv i φ x + a x i • phase Complex.I (φ x)

/-- The Dirac operator of the connection given by the form `a`. -/
def dirac (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (φ : M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  ∑ i, clifford (EuclideanSpace.single i 1) (S.covariant a φ i x)

variable {S} {a : M → PiLp 2 fun _ : Fin 4 => ℝ} {φ : M → ℍ[ℝ]} {g : M → ℂ}

/-- **Gauge transformations of covariant derivatives.** -/
theorem covariant_phase (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1)
    (hφ : S.plus.IsDiffAt φ x) (i : Fin 4) :
    S.covariant (a - gaugeForm T g) (fun y => phase (g y) (φ y)) i x =
      phase (g x) (S.covariant a φ i x) := by
  rw [covariant, S.isParallelPairing_phase.deriv (MetricBundle.isDiffAt_trivial.2 hg) hφ,
    MetricBundle.deriv_trivial, frameDeriv_eq_gaugeForm_smul hg h1, covariant, map_add, map_smul,
    map_smul, LinearMap.smul_apply, phase_mul, phase_comm]
  have h : (a - gaugeForm T g) x i = a x i - gaugeForm T g x i := rfl
  rw [h, sub_smul]
  abel

/-- **Gauge transformations of the Dirac operator.** -/
theorem dirac_phase (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1)
    (hφ : S.plus.IsDiffAt φ x) :
    S.dirac (a - gaugeForm T g) (fun y => phase (g y) (φ y)) x = phase (g x) (S.dirac a φ x) := by
  simp only [dirac, covariant_phase hg h1 hφ, clifford_phase, map_sum]

end SpincBundle

end FurtherProofs.MonopoleKnot
