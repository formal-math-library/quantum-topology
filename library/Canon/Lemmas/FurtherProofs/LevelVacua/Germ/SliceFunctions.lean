/-
Functions on slices with uniform bounds, and the curves of the connection over them.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SliceFunctions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Convergence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PuncturedDiscs
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing.MotionCurves

/-!
# Functions over a set of slices

Over a set of slices the functions of a parameter are those analytic on one disc in each slice and
bounded by one bound in all.  Series with coefficients growing at most geometrically, uniformly in
the slices, are such functions, so the operators of a series of motions with such coefficients,
plus such scalars, make a curve at each tensor; its pairing with a formal form is the convolution
of the orders.

## Main results

* `LevelVacua.exists_connectionCurve`: the curve of the connection.
-/

noncomputable section

open scoped TensorProduct Topology
open BordismB CFT LieAlgebra Filter Metric TopologicalRecursion FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FarTopology.ConformalBlocks.parameterCommRing

namespace LevelVacua

variable {X : Type*} {r : ℝ} (hr : 0 < r) {D : LevelData} {S : MarkedSurface} {m : ℕ}

/-- **The curve of the connection.**  Series of motions with poles of bounded order and of
scalars, growing geometrically uniformly in the slices, give at each tensor a curve with values
the operators of their sums, whose pairings are the convolutions of the orders. -/
theorem exists_connectionCurve {l : S.points → D.Label}
    {L : X → ℕ → PointIndex S m → LaurentSeries ℂ} {s : X → ℕ → ℂ} {n : ℕ} {M R : ℝ}
    (hR : 1 ≤ R) (hL : ∀ x k i, ∀ j < -(n : ℤ), (L x k i).coeff j = 0)
    (hLb : ∀ x k i (j : ℤ), ‖(L x k i).coeff j‖ ≤ M * R ^ (k + j.natAbs))
    (hs : ∀ x k, ‖s x k‖ ≤ M * R ^ k) (hrR : r * R < 1) (w : StateSpace D l m) :
    ∃ G : parameterCurves (sliceFunctions X r) (StateSpace D l m),
      (∀ x z, G.1 (x, z) = motionOperator D l (liftSum (L x) n z) w +
        (∑' k, s x k * z ^ k) • w) ∧
      ∀ (x : X) (φ : StateSpace D l m →ₗ[ℂ] PowerSeries ℂ) (d : ℕ),
        PowerSeries.coeff d (curvePairing (slicesHom hr x) φ G) =
          ∑ k ∈ Finset.range (d + 1),
            (PowerSeries.coeff (d - k) (φ (motionOperator D l (L x k) w)) +
              s x k * PowerSeries.coeff (d - k) (φ w)) := by
  obtain ⟨e', B, hB⟩ := exists_motionOperator_eq_sum w
  set T := (Finset.univ : Finset (PointIndex S m)) ×ˢ Finset.Icc (-(n : ℤ)) B
  set e := fun p : PointIndex S m × ℤ => e' p.1 p.2
  have hT : ∀ ℓ : PointIndex S m → LaurentSeries ℂ, (∀ i, ∀ j < -(n : ℤ), (ℓ i).coeff j = 0) →
      motionOperator D l ℓ w = ∑ p ∈ T, (ℓ p.1).coeff p.2 • e p := fun ℓ hℓ => by
    rw [hB _ B le_rfl ℓ hℓ, Finset.sum_product]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  choose F hF hFc using fun p : PointIndex S m × ℤ =>
    exists_sliceFunction hr (a := fun x k => (L x k p.1).coeff p.2) (A := M * R ^ p.2.natAbs) hR0
      (fun x k => (hLb x k p.1 p.2).trans_eq (by rw [pow_add]; ring)) hrR
  obtain ⟨g, hg, hgc⟩ := exists_sliceFunction hr (a := s) hR0 hs hrR
  refine ⟨(∑ p ∈ T, F p • constCurve _ (if p.2 < -(n : ℤ) then 0 else e p)) +
    g • constCurve _ w, fun x z => ?_, fun x φ d => ?_⟩
  · rw [hT (liftSum (L x) n z) fun i j hj => by rw [coeff_liftSum, if_pos hj]]
    simp only [Submodule.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      smul_curve_apply, constCurve_apply, hF, hg]
    refine congrArg (· + _) (Finset.sum_congr rfl fun p _ => ?_)
    rw [coeff_liftSum]
    split_ifs with hj
    · rw [smul_zero, zero_smul]
    · exact congrArg (· • _) (tsum_congr fun k => mul_comm _ _)
  · simp only [curvePairing_add, curvePairing_sum, curvePairing_smul, curvePairing_constCurve,
      map_add, map_sum, PowerSeries.coeff_mul, hFc, hgc, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT (L x k) fun i => hL x k i, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    split_ifs with hj
    · rw [hL x k p.1 p.2 hj]
      simp
    · rfl

end LevelVacua

end
