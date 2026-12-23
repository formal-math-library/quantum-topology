/-
Products of vectors and spinors on Riemannian four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Products of vectors and spinors

The Clifford multiplication carries a vector and a positive spinor to a negative one.  Its two
transposes carry a vector and a negative spinor to a positive one, and two spinors to a vector.
They commute with the gauges and the connections, too.  So every positive spinor is the product of
a vector with one negative spinor of length one.

## Main definitions

* `FurtherProofs.MonopoleKnot.cliffordStar`, `FurtherProofs.MonopoleKnot.spinorVector`: the
  transposes.
* `FurtherProofs.MonopoleKnot.phaseIsometry`: the product with a complex number of length one.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelPairing.transpose`: transposes are parallel.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmoothAt_eq`: sections with a given value.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The transpose of a parallel pairing is parallel. -/
theorem IsParallelPairing.transpose {V V' V'' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] {F : MetricBundle T V}
    {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    {C : V' →ₗ[ℝ] V'' →ₗ[ℝ] V} (hB : IsParallelPairing F F' F'' B)
    (h : ∀ p q r, ⟪p, C q r⟫ = ⟪B p q, r⟫) : IsParallelPairing F' F'' F C where
  turn {k x} hk q r := by
    refine ext_inner_left ℝ fun w => ?_
    obtain ⟨p, rfl⟩ := (F.turn k x).surjective w
    rw [LinearIsometryEquiv.inner_map_map, h, h, ← hB.turn hk, LinearIsometryEquiv.inner_map_map]
  form {k x} hk i q r := by
    refine ext_inner_left ℝ fun p => ?_
    have h1 := F.inner_form k i x p (C q r)
    have h2 := F''.inner_form k i x (B p q) r
    rw [hB.form hk, inner_add_left] at h2
    rw [h] at h1
    rw [inner_add_right, h, h]
    linarith

/-- A section with a given value, which is constant in a gauge. -/
theorem MetricBundle.exists_isSmoothAt_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) {k : T.Index} {z : M} (p : V) :
    ∃ u : M → V, (∀ y ∈ T.source k, F.IsSmoothAt u y) ∧ (∀ y, ‖u y‖ = ‖p‖) ∧ u z = p := by
  refine ⟨fun y => (F.turn k y).symm (F.turn k z p), fun y hy => ?_, fun y => by simp, by simp⟩
  refine (MetricBundle.isSmoothAt_iff hy).2 ((contMDiffAt_const
    (c := F.turn k z p)).congr_of_eventuallyEq (.of_forall fun _ => ?_))
  exact (F.turn k _).apply_symm_apply _

/-- The derivative of a section of length one is orthogonal to it. -/
theorem MetricBundle.inner_deriv_self {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {u : M → V} {z : M} (hu : F.IsDiffAt u z) (h1 : ∀ᶠ y in 𝓝 z, ‖u y‖ = 1) (i : Fin n) :
    ⟪F.deriv i u z, u z⟫ = 0 := by
  have h2 := MetricBundle.frameDeriv_inner (i := i) hu hu
  have h3 : (fun y => ⟪u y, u y⟫) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [h1] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have h4 : frameDeriv T.frame i (fun y => ⟪u y, u y⟫) z = 0 :=
    (congrArg (fun L : TangentSpace I z →L[ℝ] ℝ => L (T.frame i z)) h3.mfderiv_eq).trans
      (frameDeriv_fun_const _ _ _ _)
  rw [h4, real_inner_comm (F.deriv i u z)] at h2
  exact self_eq_neg.1 (add_eq_zero_iff_eq_neg.1 h2.symm)

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

theorem star_mul_self_eq_one {p : ℍ[ℝ]} (hp : ‖p‖ = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp, one_mul, Quaternion.coe_one]

/-- The product of a vector and a negative spinor. -/
def cliffordStar : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.mul ℝ ℍ[ℝ] ∘ₗ Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.toLinearMap

theorem cliffordStar_apply (v : PiLp 2 fun _ : Fin 4 => ℝ) (q : ℍ[ℝ]) :
    cliffordStar v q = toQuaternion v * q := rfl

theorem cliffordStar_phase (v : PiLp 2 fun _ : Fin 4 => ℝ) (z : ℂ) (q : ℍ[ℝ]) :
    cliffordStar v (phase z q) = phase z (cliffordStar v q) := (mul_assoc _ _ _).symm

/-- The vector whose product with a negative spinor `q` of length one is the positive spinor `p`. -/
def spinorVector : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  LinearMap.mk₂ ℝ (fun p q => Quaternion.linearIsometryEquivTuple (p * star q))
    (fun p p' q => by rw [add_mul, map_add])
    (fun c p q => by rw [smul_mul_assoc, map_smul])
    (fun p q q' => by rw [star_add, mul_add, map_add])
    fun c p q => by rw [Quaternion.star_smul, mul_smul_comm, map_smul]

theorem toQuaternion_spinorVector (p q : ℍ[ℝ]) : toQuaternion (spinorVector p q) = p * star q :=
  Quaternion.linearIsometryEquivTuple.symm_apply_apply _

theorem cliffordStar_spinorVector {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (p : ℍ[ℝ]) :
    cliffordStar (spinorVector p q) q = p := by
  rw [cliffordStar_apply, toQuaternion_spinorVector, mul_assoc, star_mul_self_eq_one hq, mul_one]

theorem clifford_spinorVector {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (q : ℍ[ℝ]) :
    clifford (spinorVector p q) p = q := by
  rw [clifford_apply, toQuaternion_spinorVector, star_mul, star_star, mul_assoc,
    star_mul_self_eq_one hp, mul_one]

theorem inner_cliffordStar (p : ℍ[ℝ]) (v : PiLp 2 fun _ : Fin 4 => ℝ) (q : ℍ[ℝ]) :
    ⟪p, cliffordStar v q⟫ = ⟪clifford v p, q⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, cliffordStar_apply, clifford_apply]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem inner_spinorVector (v : PiLp 2 fun _ : Fin 4 => ℝ) (p q : ℍ[ℝ]) :
    ⟪v, spinorVector p q⟫ = ⟪clifford v p, q⟫ := by
  have h : ⟪v, spinorVector p q⟫ = ⟪toQuaternion v, p * star q⟫ :=
    (Quaternion.linearIsometryEquivTuple.symm.inner_map_map _ _).symm.trans
      (congrArg _ (toQuaternion_spinorVector p q))
  rw [h, Quaternion.inner_def, Quaternion.inner_def, clifford_apply]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    star_mul, star_star, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

theorem inner_phase_phase {z : ℂ} (hz : ‖z‖ = 1) (p q : ℍ[ℝ]) :
    ⟪phase z p, phase z q⟫ = ⟪p, q⟫ := by
  have h1 : ‖(z : ℍ[ℝ])‖ = 1 := by
    have h := norm_phase z 1
    rwa [phase_apply, one_mul, norm_one, one_mul, hz] at h
  have h2 : (z : ℍ[ℝ]) * star (z : ℍ[ℝ]) = 1 := by
    rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, star_mul_self_eq_one h1]
  rw [Quaternion.inner_def, Quaternion.inner_def, phase_apply, phase_apply, star_mul, mul_assoc,
    ← mul_assoc (z : ℍ[ℝ]), h2, one_mul]

/-- The product with a complex number of length one. -/
def phaseIsometry {z : ℂ} (hz : ‖z‖ = 1) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun := phase z
  invFun := phase z⁻¹
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv p := by
    rw [← phase_mul, inv_mul_cancel₀ (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)), phase_one]
  right_inv p := by
    rw [← phase_mul, mul_inv_cancel₀ (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)), phase_one]
  norm_map' p := (norm_phase z p).trans (by rw [hz, mul_one])

theorem phaseIsometry_apply {z : ℂ} (hz : ‖z‖ = 1) (p : ℍ[ℝ]) : phaseIsometry hz p = phase z p :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} (S : SpincBundle T)

namespace SpincBundle

theorem isParallelPairing_spinorVector :
    IsParallelPairing S.plus S.minus (MetricBundle.trivial T ℝ).forms spinorVector :=
  S.isParallelPairing_clifford.transpose inner_spinorVector

theorem isParallelPairing_cliffordStar :
    IsParallelPairing (MetricBundle.trivial T ℝ).forms S.minus S.plus cliffordStar :=
  S.isParallelPairing_clifford.flip.transpose inner_cliffordStar

end SpincBundle

end FurtherProofs.MonopoleKnot
