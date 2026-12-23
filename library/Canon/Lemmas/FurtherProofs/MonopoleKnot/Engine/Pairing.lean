/-
The product of two positive spinors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Spinc

/-!
# The product of two positive spinors

The product `φ i χ*` of two positive spinors consists of a number and a self-dual two-form.  It is
the transpose of the double Clifford multiplication, so it commutes with the gauges and the
connections.

## Main definition

* `FurtherProofs.MonopoleKnot.spinorPairing`: the product.

## Main results

* `FurtherProofs.MonopoleKnot.inner_valueSymbol_spinorPairing`: the transpose.
* `FurtherProofs.MonopoleKnot.SpincBundle.isParallelPairing_spinorPairing`: it is parallel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The product `φ i χ*` of two positive spinors, a number and a self-dual two-form. -/
def spinorPairing : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  LinearMap.mk₂ ℝ (fun p q => Quaternion.linearIsometryEquivTuple (phase Complex.I p * star q))
    (fun p p' q => by rw [map_add, add_mul, map_add])
    (fun c p q => by rw [map_smul, smul_mul_assoc, map_smul])
    (fun p q q' => by rw [star_add, mul_add, map_add])
    fun c p q => by rw [Quaternion.star_smul, mul_smul_comm, map_smul]

theorem spinorPairing_apply (p q : ℍ[ℝ]) : spinorPairing p q =
    Quaternion.linearIsometryEquivTuple (phase Complex.I p * star q) := rfl

/-- **The product of spinors is the transpose of the double Clifford multiplication.** -/
theorem inner_valueSymbol_spinorPairing (k : Fin 4) (a : PiLp 2 fun _ : Fin 4 => ℝ) (p q : ℍ[ℝ]) :
    ⟪valueSymbol ℝ k a, spinorPairing p q⟫ =
      ⟪clifford a (phase Complex.I p), clifford (EuclideanSpace.single k 1) q⟫ := by
  have h1 (q : ℍ[ℝ]) : Quaternion.linearIsometryEquivTuple q =
      WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK] := rfl
  have h2 (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧
    (toQuaternion v).imI = v 1 ∧ (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [spinorPairing_apply, clifford_apply, clifford_apply, phase_apply, h1,
    Quaternion.inner_def, PiLp.inner_apply]
  simp only [star_mul, star_star, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, h2, Fin.sum_univ_four, valueSymbol_apply]
  fin_cases k <;> simp [symbolMatrix] <;> ring

/-- The first symbol is the identity. -/
theorem valueSymbol_zero (a : PiLp 2 fun _ : Fin 4 => ℝ) : valueSymbol ℝ 0 a = a := by
  ext i
  simp [valueSymbol_apply, symbolMatrix, Matrix.one_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

private theorem sum_inner_valueSymbol (c : Fin 4 → ℝ) (a : PiLp 2 fun _ : Fin 4 => ℝ)
    (p q : ℍ[ℝ]) : ⟪∑ m, c m • valueSymbol ℝ m a, spinorPairing p q⟫ =
      ⟪clifford a (phase Complex.I p), clifford (WithLp.toLp 2 c) q⟫ := by
  have h : (WithLp.toLp 2 c : PiLp 2 fun _ : Fin 4 => ℝ) =
      ∑ m, c m • EuclideanSpace.single m (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [h, map_sum, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [real_inner_smul_left, inner_valueSymbol_spinorPairing, map_smul, LinearMap.smul_apply,
    real_inner_smul_right]

/-- **The product of positive spinors is parallel.** -/
theorem SpincBundle.isParallelPairing_spinorPairing (S : SpincBundle T) :
    IsParallelPairing S.plus S.plus (MetricBundle.trivial T ℝ).values spinorPairing where
  turn {k x} hk p q := by
    refine ext_inner_left ℝ fun z => ?_
    obtain ⟨a, rfl⟩ := ((MetricBundle.trivial T ℝ).values.turn k x).surjective z
    have h1 := S.isParallelPairing_clifford.turn hk
    have h2 : (MetricBundle.trivial T ℝ).forms.turn k x (EuclideanSpace.single 0 1) =
        WithLp.toLp 2 fun m => T.turn k x m 0 := by
      ext m
      simp [MetricBundle.forms_turn_apply]
    rw [LinearIsometryEquiv.inner_map_map, ← valueSymbol_zero a, inner_valueSymbol_spinorPairing,
      MetricBundle.values_turn_valueSymbol, sum_inner_valueSymbol, ← S.isParallel_plus.turn hk,
      ← h1, ← h2, ← h1, LinearIsometryEquiv.inner_map_map]
  form {k x} hk i p q := by
    refine ext_inner_left ℝ fun a => ?_
    have h1 := S.isParallelPairing_clifford.form hk i
    have h2 : (MetricBundle.trivial T ℝ).forms.form k i x (EuclideanSpace.single 0 1) =
        WithLp.toLp 2 fun m => T.connection k i x 0 m := by
      ext m
      simp [MetricBundle.forms_form_apply, T.connection_swap k i m 0]
    have h3 := S.minus.inner_form k i x (clifford a (phase Complex.I p))
      (clifford (EuclideanSpace.single 0 1) q)
    rw [h1, h1, S.isParallel_plus.form hk, h2, inner_add_left, inner_add_right] at h3
    have h4 := MetricBundle.values_form_valueSymbol (MetricBundle.trivial T ℝ) k i x 0 a
    have h5 := (MetricBundle.trivial T ℝ).values.inner_form k i x (valueSymbol ℝ 0 a)
      (spinorPairing p q)
    rw [h4, inner_add_left, inner_valueSymbol_spinorPairing, sum_inner_valueSymbol] at h5
    rw [← valueSymbol_zero a, inner_add_right, inner_valueSymbol_spinorPairing,
      inner_valueSymbol_spinorPairing]
    linarith

end FurtherProofs.MonopoleKnot
