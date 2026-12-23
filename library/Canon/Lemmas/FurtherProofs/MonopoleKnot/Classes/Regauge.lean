/-
Other frames for spin-c structures on four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Spinc
import Mathlib.Analysis.CStarAlgebra.Unitary.Maps

/-!
# Spin-c structures in other frames

The frames at the points of a Riemannian four-manifold may be turned by rotations.  A rotation is of
the form `v ↦ a v b⁻¹` with unit quaternions `a` and `b`, which turn the positive and the negative
spinors.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpinTurn M`: rotations of the frames and of the spinors.
* `FurtherProofs.MonopoleKnot.SpincBundle.regauge`: a spin-c structure in the turned frames.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Rotations at the points of a four-manifold, with the rotations of the spinors. -/
structure SpinTurn (M : Type*) [TopologicalSpace M] where
  /-- The rotations of vectors. -/
  matrix : M → Matrix (Fin 4) (Fin 4) ℝ
  mem (x : M) : matrix x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  measurable_matrix (i j : Fin 4) : Measurable[borel M] fun x => matrix x i j
  /-- The rotations of the positive spinors. -/
  left : M → unitary ℍ[ℝ]
  measurable_left : @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => left x
  /-- The rotations of the negative spinors. -/
  right : M → unitary ℍ[ℝ]
  measurable_right : @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => right x
  toQuaternion_mulVec (x : M) (v : PiLp 2 fun _ : Fin 4 => ℝ) :
    toQuaternion (toLp 2 ((matrix x).mulVec v)) = left x * toQuaternion v * star (right x : ℍ[ℝ])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

theorem SpinTurn.clifford_mul (A : SpinTurn M) (x : M) (v : PiLp 2 fun _ : Fin 4 => ℝ) (p : ℍ[ℝ]) :
    clifford (toLp 2 ((A.matrix x).mulVec v)) (A.left x * p) = A.right x * clifford v p := by
  rw [clifford_apply, A.toQuaternion_mulVec, star_mul, star_mul, star_star, clifford_apply,
    mul_assoc, mul_assoc, ← mul_assoc (star (A.left x : ℍ[ℝ])),
    Unitary.star_mul_self_of_mem (A.left x).2, one_mul]

/-- The turned frames have the same Levi-Civita connection. -/
theorem connection_regauge {R : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hm : ∀ i j, Measurable[borel M] fun x => R x i j) (k : T.Index) (i : Fin 4) (x : M) :
    (T.regauge R hR hm).connection k i x = ∑ l, R x i l • T.connection k l x := by
  have h1 : (T.regauge R hR hm).gauge k = T.gauge k := by
    funext i y
    refine (sum_mul_smul _ _ (fun l => T.frame l y) i).symm.trans ?_
    show ∑ l, (T.turn k y * (R y)ᵀ * R y) i l • T.frame l y = _
    rw [Matrix.mul_assoc, transpose_mul_of_mem (hR y), mul_one]
    rfl
  have h2 {s s' : Fin 4 → (x : M) → TangentSpace I x} {v : Set M} (hs : IsLocalFrameOn I E ∞ s v)
      (hs' : IsLocalFrameOn I E ∞ s' v) (h : s = s') (a b c : Fin 4) :
      hs.coeff c x (VectorField.mlieBracket I (s a) (s b) x) =
        hs'.coeff c x (VectorField.mlieBracket I (s' a) (s' b) x) := by
    subst h
    rfl
  have h3 (a b c : Fin 4) : (T.regauge R hR hm).leviCivita k a b c x = T.leviCivita k a b c x := by
    have h := h2 ((T.regauge R hR hm).isLocalFrameOn_gauge k) (T.isLocalFrameOn_gauge k) h1
    simp only [MetricFrame.leviCivita, MetricFrame.bracket]
    rw [h, h, h]
    rfl
  ext j m
  simp only [MetricFrame.connection, h3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  show (T.turn k x * (R x)ᵀ) a i * _ = _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_apply]
  ring

/-- Measurable turns of the fibres by quaternions. -/
private theorem measurable_turn_mulLeft (F : MetricBundle T ℍ[ℝ]) {a : M → unitary ℍ[ℝ]}
    (ha : @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => a x) (k : T.Index) (p : ℍ[ℝ]) :
    @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x =>
      F.turn k x ((Unitary.mulLeft ℝ ℍ[ℝ] (a x)).symm p) := by
  borelize M
  borelize ℍ[ℝ]
  have h : StronglyMeasurable fun x => star (a x : ℍ[ℝ]) * p :=
    (ha.stronglyMeasurable.star).mul_const p
  exact (F.stronglyMeasurable_turn k h).measurable

/-- The same spin-c structure in turned frames. -/
def SpincBundle.regauge [CompleteSpace E] (S : SpincBundle T) (A : SpinTurn M) :
    SpincBundle (T.regauge A.matrix A.mem A.measurable_matrix) where
  plus := S.plus.regauge A.mem A.measurable_matrix (fun x => Unitary.mulLeft ℝ ℍ[ℝ] (A.left x))
    (measurable_turn_mulLeft S.plus A.measurable_left)
  minus := S.minus.regauge A.mem A.measurable_matrix (fun x => Unitary.mulLeft ℝ ℍ[ℝ] (A.right x))
    (measurable_turn_mulLeft S.minus A.measurable_right)
  isParallel_plus :=
    { turn := fun {k x} hk p => by
        show S.plus.turn k x (star (A.left x : ℍ[ℝ]) * phase Complex.I p) =
          phase Complex.I (S.plus.turn k x (star (A.left x : ℍ[ℝ]) * p))
        rw [← S.isParallel_plus.turn hk, phase_apply, phase_apply, mul_assoc]
      form := fun {k x} hk i p => by
        show (∑ j, A.matrix x i j • S.plus.form k j x) (phase Complex.I p) =
          phase Complex.I ((∑ j, A.matrix x i j • S.plus.form k j x) p)
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
          S.isParallel_plus.form hk] }
  isParallelPairing_clifford :=
    { turn := fun {k x} hk v p => by
        set w : PiLp 2 fun _ : Fin 4 => ℝ := toLp 2 ((A.matrix x)ᵀ.mulVec v)
        have h1 := A.clifford_mul x w (star (A.left x : ℍ[ℝ]) * p)
        have h2 : toLp 2 ((A.matrix x).mulVec w) = v := by
          show toLp 2 ((A.matrix x).mulVec ((A.matrix x)ᵀ.mulVec v)) = v
          rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
            (Matrix.mem_specialOrthogonalGroup_iff.1 (A.mem x)).1, Matrix.one_mulVec]
        have h3 : star (A.right x : ℍ[ℝ]) * clifford v p =
            clifford w (star (A.left x : ℍ[ℝ]) * p) := by
          rw [← mul_assoc (A.left x : ℍ[ℝ]), Unitary.mul_star_self_of_mem (A.left x).2, one_mul,
            h2] at h1
          rw [h1, ← mul_assoc, Unitary.star_mul_self_of_mem (A.right x).2, one_mul]
        have h4 : (MetricBundle.trivial (T.regauge A.matrix A.mem A.measurable_matrix) ℝ).forms.turn
            k x v = (MetricBundle.trivial T ℝ).forms.turn k x w := by
          ext i
          exact (sum_smul_sum_smul (T.turn k x) (A.matrix x)ᵀ (fun j => v j) i).symm
        show S.minus.turn k x (star (A.right x : ℍ[ℝ]) * clifford v p) =
          clifford _ (S.plus.turn k x (star (A.left x : ℍ[ℝ]) * p))
        rw [h3, h4, S.isParallelPairing_clifford.turn hk]
      form := fun {k x} hk i v p => by
        show (∑ j, A.matrix x i j • S.minus.form k j x) (clifford v p) = _ +
          clifford v ((∑ j, A.matrix x i j • S.plus.form k j x) p)
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
          S.isParallelPairing_clifford.form hk, smul_add, Finset.sum_add_distrib]
        let T' := T.regauge A.matrix A.mem A.measurable_matrix
        have h1 : (MetricBundle.trivial T' ℝ).forms.form k i x v =
            ∑ l, A.matrix x i l • (MetricBundle.trivial T ℝ).forms.form k l x v := by
          ext j
          have h2 (m : Fin 4) : T'.connection k i x j m =
              ∑ l, A.matrix x i l * T.connection k l x j m := by
            have h := congrFun (congrFun (connection_regauge (T := T) A.mem A.measurable_matrix
              k i x) j) m
            rw [Matrix.sum_apply] at h
            exact h
          simp only [ofLp_sum, Finset.sum_apply, ofLp_smul, Pi.smul_apply]
          show (0 : ℝ) - ∑ m, T'.connection k i x j m * v m =
            ∑ l, A.matrix x i l * ((0 : ℝ) - ∑ m, T.connection k l x j m * v m)
          simp only [h2, zero_sub, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul,
            mul_assoc]
          rw [Finset.sum_comm]
        rw [h1, map_sum, LinearMap.sum_apply]
        simp only [map_smul, LinearMap.smul_apply] }

end FurtherProofs.MonopoleKnot
