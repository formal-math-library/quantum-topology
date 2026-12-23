/-
Quaternions over nearby rotations of three-space.
-/
import Canon.Lemmas.GaugeAnalysis.WebLiftCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quaternions over nearby rotations

The unit quaternions over two rotations that differ by at most one are near one another up to a
sign, and the sign is positive when they are values of one continuous family over a connected set.
So limits of continuous lifts of equicontinuous rotations are continuous lifts of the limit.

## Main results

* `GaugeAnalysis.isClosed_setOf_liftsRotation`: lying over a rotation is a closed condition.
* `GaugeAnalysis.norm_sub_sq_le_of_isPreconnected`: a continuous lift moves no faster than the square
  root of the rotation.
-/

open scoped Quaternion Topology
open Set Filter InstantonWeb FarTopology.Excision

noncomputable section

namespace GaugeAnalysis

/-- Lying over a rotation is a closed condition. -/
theorem isClosed_setOf_liftsRotation :
    IsClosed {p : ℍ[ℝ] × End3 | LiftsRotation p.1 p.2} := by
  simp only [LiftsRotation, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq continuous_fst.norm continuous_const).inter
    (isClosed_iInter fun v => isClosed_eq ?_ ?_)
  · exact imQuaternionCLM.continuous.comp (continuous_snd.clm_apply continuous_const)
  · exact (continuous_fst.mul continuous_const).mul continuous_fst.star

/-- The real part of the quotient of two lifts is near one or minus one when the rotations are
near. -/
theorem one_sub_re_sq_le_of_lifts {q q' : ℍ[ℝ]} {h h' : End3} (hq : LiftsRotation q h)
    (hq' : LiftsRotation q' h') : 4 * (1 - (q' * star q).re ^ 2) ≤ 3 * ‖h' - h‖ := by
  obtain ⟨hs, hh⟩ := ParallelFrame.lifts_star hq
  have hu : star h ∈ unitary End3 :=
    Unitary.star_mem (Unitary.mem_iff.2 ⟨ParallelFrame.star_mul_self_of_lifts hq, hh⟩)
  have hp := congrArg QuaternionAlgebra.re (quaternionPart_eq (ParallelFrame.lifts_mul hq' hs))
  have hk : ∀ k : Fin 3,
      1 - ‖h' - h‖ ≤ (h' * star h) (EuclideanSpace.single k (1 : ℝ)) k := fun k => by
    have h1 : ‖((h' - h) * star h) (EuclideanSpace.single k (1 : ℝ)) k‖ ≤ ‖h' - h‖ := by
      refine (PiLp.norm_apply_le _ k).trans ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_)
      rw [CStarRing.norm_mul_mem_unitary _ hu, PiLp.norm_single, norm_one, mul_one]
    rw [sub_mul, hh, Real.norm_eq_abs, abs_le] at h1
    have e : (h' * star h - 1) (EuclideanSpace.single k (1 : ℝ)) k =
        (h' * star h) (EuclideanSpace.single k (1 : ℝ)) k - 1 := by simp
    rw [e] at h1
    linarith [h1.1]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  simp only [quaternionPart, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one,
    FlatModel.im_re, smul_eq_mul, mul_zero, mul_one, add_zero] at hp
  rw [sq]
  linarith

/-- Quaternions on one side over nearby rotations are near. -/
theorem norm_sub_sq_le_of_lifts {q q' : ℍ[ℝ]} {h h' : End3} (hq : LiftsRotation q h)
    (hq' : LiftsRotation q' h') (hre : 0 ≤ (q' * star q).re) :
    ‖q' - q‖ ^ 2 ≤ 2 * ‖h' - h‖ := by
  set p := q' * star q with hp
  have hn : ‖p‖ = 1 := by rw [hp, norm_mul, norm_star, hq'.1, hq.1, one_mul]
  have e : q' - q = (p - 1) * q := by
    rw [hp, sub_mul, mul_assoc, (ParallelFrame.unit_mul_star hq.1).2, mul_one, one_mul]
  have hsq : ‖p - 1‖ ^ 2 = 2 - 2 * p.re := by
    have hn' : Quaternion.normSq p = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    rw [Quaternion.normSq_def'] at hn'
    simp
    linarith
  have hle : p.re ≤ 1 := by nlinarith [norm_nonneg (p - 1)]
  rw [e, norm_mul, hq.1, mul_one, hsq]
  nlinarith [one_sub_re_sq_le_of_lifts hq hq', mul_nonneg hre (sub_nonneg.2 hle),
    norm_nonneg (h' - h)]

/-- **A continuous lift moves no faster than the square root of the rotation**, on a connected set
where the rotation stays within one of a value. -/
theorem norm_sub_sq_le_of_isPreconnected {X : Type*} [TopologicalSpace X] {N : Set X}
    (hN : IsPreconnected N) {g : X → ℍ[ℝ]} {f : X → End3} (hg : ContinuousOn g N)
    (hl : ∀ x ∈ N, LiftsRotation (g x) (f x)) {x₀ : X} (hx₀ : x₀ ∈ N)
    (hnear : ∀ x ∈ N, ‖f x - f x₀‖ ≤ 1) {x : X} (hx : x ∈ N) :
    ‖g x - g x₀‖ ^ 2 ≤ 2 * ‖f x - f x₀‖ := by
  refine norm_sub_sq_le_of_lifts (hl x₀ hx₀) (hl x hx) (le_of_not_gt fun hneg => ?_)
  have h1 : (g x₀ * star (g x₀)).re = 1 := by
    rw [(ParallelFrame.unit_mul_star (hl x₀ hx₀).1).1, Quaternion.re_one]
  obtain ⟨y, hy, hy0⟩ := hN.intermediate_value hx hx₀
    (Quaternion.continuous_re.comp_continuousOn (hg.mul continuousOn_const))
    (show (0 : ℝ) ∈ Icc (g x * star (g x₀)).re (g x₀ * star (g x₀)).re from
      ⟨hneg.le, h1.symm ▸ zero_le_one⟩)
  have h2 := one_sub_re_sq_le_of_lifts (hl x₀ hx₀) (hl y hy)
  rw [show (g y * star (g x₀)).re = 0 from hy0] at h2
  linarith [hnear y hy]

end GaugeAnalysis

end
