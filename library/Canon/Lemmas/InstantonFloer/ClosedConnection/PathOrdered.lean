/-
The holonomy of a connection in a frame as a path ordered exponential.
-/
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.InstantonFloer.ClosedConnection.Basic

/-!
# Holonomies as path ordered exponentials

A connection on the trivial `SU(2)` bundle over a 3-manifold, given by its components in a frame, is
a connection of `Gauge`.  Its holonomy around a curve, the parallel transport, is inverse to the
path ordered exponential of that connection along the curve.

## Main result

* `InstantonFloer.Closed.hasHolonomyAlong_gaugeConnection_iff`
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Set
open Quaternion (toMatrix toMatrixCLM)

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A : Form M}

/-- The value of the connection on a multiple of the velocity of a curve. -/
private theorem gaugeConnection_velocity (hA : IsConnection A) {c : ℝ → M} (r τ : ℝ) :
    gaugeConnection e hA (c τ) ![r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ)] =
      toMatrix (r • alongCurve e A c τ) := by
  refine (Manifold.ofFrame_apply e.isFrame _ _ _).trans ?_
  simp [alongCurve, Finset.smul_sum, smul_smul]

/-- **The holonomy around a curve** is inverse to the path ordered exponential of the connection
along the curve. -/
theorem hasHolonomyAlong_gaugeConnection_iff (hA : IsConnection A) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) {g : Matrix (Fin 2) (Fin 2) ℂ} :
    (gaugeConnection e hA).HasHolonomyAlong (fun t => c (2 * Real.pi * t)) g ↔
      g = toMatrix (holonomy e A c)⁻¹ := by
  have hA' (a : Fin 3) : Continuous (A a) := (hA a).1.continuous
  have hc' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c := hc.of_le (by simp)
  have hα := continuous_alongCurve e hA' hc'
  obtain ⟨u, hu0, hu⟩ := @LinearEquationLine.exists_solution ℍ[ℝ] _ _ _
    (fun τ => -(alongCurve e A c τ)) hα.neg
  have hol : holonomy e A c = u (2 * Real.pi) :=
    holonomy_eq_of_isTransport e hA' hc' ⟨hu0, fun τ _ => (hu τ).hasDerivWithinAt⟩
  have hs (τ : ℝ) : HasDerivAt (fun τ => star (u τ)) (star (u τ) * alongCurve e A c τ) τ := by
    refine (SingularInstanton.hasDerivAt_star (hu τ)).congr_deriv ?_
    have h1 : (alongCurve e A c τ).re = 0 := by simp [alongCurve, Fin.sum_univ_three, (hA _).2]
    rw [StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 h1, neg_neg]
  have h1 (τ : ℝ) : star (u τ) * u τ = 1 := by
    have h2 (τ : ℝ) : HasDerivAt (fun τ => star (u τ) * u τ) 0 τ :=
      ((hs τ).mul (hu τ)).congr_deriv (by noncomm_ring)
    simpa [hu0] using is_const_of_deriv_eq_zero (fun τ => (h2 τ).differentiableAt)
      (fun τ => (h2 τ).deriv) τ 0
  have hl (t : ℝ) : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : gaugeConnection e hA (c (2 * Real.pi * t))
      ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (2 * Real.pi * t)) (Icc 0 1) t (1 : ℝ)] =
        toMatrix ((2 * Real.pi) • alongCurve e A c (2 * Real.pi * t)) := by
    have h2 := uniqueDiffOn_Icc (one_pos (α := ℝ)) t ht
    have h3 := mfderiv_comp_mfderivWithin t ((hc (2 * Real.pi * t)).mdifferentiableAt (by simp))
      (hl t).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt h2.uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin, (hl t).hasFDerivAt.hasFDerivWithinAt.fderivWithin h2] at h3
    rw [← gaugeConnection_velocity hA]
    refine congrArg (fun v => gaugeConnection e hA (c (2 * Real.pi * t)) ![v])
      ((congrFun (congrArg DFunLike.coe h3) (1 : ℝ)).trans ?_)
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (2 * Real.pi * t)) (by simp :
      ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi) (1 : ℝ) = (2 * Real.pi) • (1 : ℝ))).trans
        (map_smul _ _ _)
  let k (t : ℝ) := toMatrix (star (u (2 * Real.pi * t)))
  have hk (t : ℝ) : HasDerivAt k
      (k t * toMatrix ((2 * Real.pi) • alongCurve e A c (2 * Real.pi * t))) t := by
    have h2 := toMatrixCLM.hasFDerivAt.comp_hasDerivAt t ((hs (2 * Real.pi * t)).scomp t (hl t))
    refine h2.congr_deriv ?_
    rw [← map_mul, mul_smul_comm]
    rfl
  have key : (gaugeConnection e hA).HasHolonomyAlong (fun t => c (2 * Real.pi * t)) (k 1) := by
    have h2 : Continuous fun t => alongCurve e A c (2 * Real.pi * t) := hα.comp (by fun_prop)
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      (toMatrixCLM.continuous.comp (h2.const_smul (2 * Real.pi))).continuousOn
    refine ⟨(hc.comp (contDiff_const.mul contDiff_id).contMDiff).contMDiffOn, k, by simp [k, hu0],
      fun t ht => ?_, fun k' h0 h' => ?_, rfl⟩
    · rw [hv ht]
      exact (hk t).hasDerivWithinAt
    · exact Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right hK
        (fun t ht => (hv ht ▸ h' t ht :)) (fun t _ => (hk t).hasDerivWithinAt)
          (by simp [k, hu0, h0])
  have h2 : k 1 = toMatrix (holonomy e A c)⁻¹ := by
    rw [hol, inv_eq_of_mul_eq_one_left (h1 _)]
    simp [k]
  exact ⟨fun h => (h.unique key).trans h2, fun h => h.trans h2.symm ▸ key⟩

end InstantonFloer.Closed
