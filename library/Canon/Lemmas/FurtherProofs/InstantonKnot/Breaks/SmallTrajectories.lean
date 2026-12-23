/-
Trajectories of dimension zero and one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.OtherClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.TrajectoryLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.OfSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceGauge

/-!
# Trajectories of small dimension

Let the equation on the cylinder be regular.  The solutions of dimension zero are constant.  A
sequence of solutions of dimension one can only diverge by moving in time.  Then its slices are near
one class for a long time.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.forall_isNear_of_dimension_zero`: dimension zero.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_tendsto_of_not_isNear`: dimension one.
-/

open Set Module Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {s t : N.CriticalClass}

/-- **Solutions of dimension zero** on the cylinder are constant. -/
theorem forall_isNear_of_dimension_zero {d : ℤ} (hE : finrank ℝ E = 3) (hd : 0 ≤ d)
    (hN : N.cylinder.IsRegularUpTo N.perturbation d) (z : N.perturbation.problem.SolutionSpace
      (N.cylinder.ofDimension N.perturbation.problem (limits s t) (0 : ℕ))) :
    s = t ∧ ∀ r, N.IsNear 0 (timeSlice z.field r) s := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  obtain ⟨X, rfl⟩ := Quotient.exists_rep s
  have h1 := (equation_family_eq_zero_iff_isSolutionOn (C := fun _ _ => ()) (l := ())
    z.isSolution.isField.1).1 z.isSolution.equation_eq_zero
  obtain ⟨Y, a, rfl, ha, h2⟩ := exists_isTrajectory hE hM.isRegular h1 X z.mem.1
  have h3 := Problem.IsInvariant.mem_solutions (P := N.perturbation.problem)
    (K := N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) (0 : ℕ))
    ⟨z.isSolution, z.mem⟩ (isField_pathForm hE ha) h2
  obtain ⟨hF, -, h4⟩ :=
    isFredholm_operator (isField_pathForm hE ha) (hN.isRegularPoint hd ⟨_, h3⟩)
  -- the velocity is zero
  obtain ⟨K, hK, hK0⟩ := exists_isJet_velocity hE ha
  have := hF.finite_ker
  have h5 : K = 0 := by
    have h5 : K ∈ (N.operator (pathForm a)).ker := hK0
    rwa [Submodule.finrank_eq_zero.1 h4, Submodule.mem_bot] at h5
  have h6 := eq_of_jetValue_eq_zero ha hK (by rw [h5, map_zero])
  constructor
  · refine congrArg _ (Subtype.ext (funext fun y => ?_))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun r => (congrFun (h6 r) y).symm)
      (ha.tendsto_atTop y)
  · intro r
    obtain ⟨u, hu, hua⟩ := h2
    have hj := N.bundle.cylinder.toMetricBundle.isIdentification_refl
    have h7 (y : N.Slice) : (r, y) ∈ (OpenPartialHomeomorph.refl (ℝ × N.Slice)).source :=
      mem_univ _
    refine ⟨X, rfl, _, QuaternionBundle.mem_gaugeGroup_slice hj h7 hu, fun y => ?_⟩
    have h8 : N.bundle.gaugeTransform (fun y => u (r, y)) (timeSlice z.field r) = X.1 :=
      (QuaternionBundle.sliceForm_gaugeTransform hj h7 hu.1 z.field).symm.trans
        ((congrArg (timeSlice · r) hua).trans (h6 r))
    exact (congrArg norm (sub_eq_zero.2 (congrFun h8 y))).trans_le norm_zero.le

/-- **Solutions of dimension one** on the cylinder which are not near one class for a long time have
convergent subsequences. -/
theorem exists_tendsto_of_not_isNear (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation (1 : ℕ)) {η R : ℝ} (hη : 0 < η)
    {z : ℕ → Unit × (ℝ × N.Slice → FormSpace)} (hz : ∀ n, z n ∈ N.perturbation.problem.solutions
      (N.cylinder.ofDimension N.perturbation.problem (limits s t) (1 : ℕ)))
    (hzη : ∀ n v, ¬∀ r, |r| ≤ R → N.IsNear η (timeSlice (z n).2 r) v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' ∈ N.perturbation.problem.solutions
      (N.cylinder.ofDimension N.perturbation.problem (limits s t) (1 : ℕ)),
        ∀ δ > 0, ∀ᶠ n in atTop, ∃ g ∈ N.bundle.cylinder.gaugeGroup,
          N.frame.cylinder.IsClose ∅ (N.bundle.cylinder.gaugeTransform g (z (φ n)).2) z'.2 δ := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  obtain ⟨c₀, c, δ, hg, -, -⟩ := hN.exists_isDegree (by simp [hE]) hE (by positivity)
  obtain ⟨z', u, m, q, hl⟩ := hN.exists_isBrokenLimit N.exists_time_pos hg hz
  obtain ⟨d, e, hd, -, h0, he, hde⟩ :=
    hg.exists_eq_add isClosed_univ hl fun n => ⟨hz n, mem_univ _⟩
  have h0 : 0 ≤ d := h0 rfl
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at hde
  obtain rfl : m = 0 := by omega
  obtain ⟨T, hT, h1, h2⟩ := hl.exists_isLimitBefore
  have hz' : z' ∈ N.perturbation.problem.solutions
      (N.cylinder.ofDimension N.perturbation.problem u d) :=
    ⟨⟨h1.isField, h1.equation_eq_zero, rfl⟩, h1.mem_withLimits, hd⟩
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · -- the limit is constant
    have hu : u = limits (u (.inl 0)) (u (.inr 0)) := funext fun k => by
      rcases k with k | k <;> rw [Subsingleton.elim k 0] <;> rfl
    rw [hu] at hz'
    obtain ⟨-, h3⟩ := forall_isNear_of_dimension_zero hE (by positivity) hN ⟨z', hz'⟩
    have hj := N.bundle.cylinder.toMetricBundle.isIdentification_refl
    have h4 (r : ℝ) (y : N.Slice) : (r, y) ∈ (OpenPartialHomeomorph.refl (ℝ × N.Slice)).source :=
      mem_univ _
    obtain ⟨n, ⟨A, hA, hAz, g, hg, hgA⟩, hn⟩ := ((h1.exists_isClose rfl
      (ENNReal.ofReal_pos.2 hη)).and (hT.eventually_ge_atTop (max R 0))).exists
    refine (hzη n (u (.inl 0)) fun r hr => ?_).elim
    have h5 : timeSlice A r = timeSlice (z n).2 r := funext fun y => PiLp.ext fun i =>
      congrArg (fun v : FormSpace => v i.succ) (hAz (r, y) ((N.time_le_iff
        ((le_max_right _ _).trans hn) _).2 (by linarith [le_max_left R 0])))
    have h6 := QuaternionBundle.sliceForm_gaugeTransform hj (h4 r) hg.1 A
    have h7 := (h3 r).of_norm_sub_le (η := η)
      (B := timeSlice (N.bundle.cylinder.gaugeTransform g A) r) fun y => ?_
    · rw [add_zero] at h7
      rw [← h5]
      exact .of_gaugeTransform (QuaternionBundle.mem_gaugeGroup_slice hj (h4 r) hg) (h6 ▸ h7)
    · have h8 := hgA.enorm_le (r, y) (notMem_empty _)
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hη.le] at h8
      have h9 := norm_tailForm_le (N.bundle.cylinder.gaugeTransform g A (r, y) - z'.2 (r, y))
      rw [map_sub] at h9
      exact h9.trans h8
  · -- nothing is lost
    have h3 (k : Fin 1 ⊕ Fin 1) : e k = 0 := by
      rcases k with k | k <;> rw [Subsingleton.elim k 0] <;> omega
    have h4 (k : Fin 1 ⊕ Fin 1) := (h2 k).eventually_isNearAfter hT (hg.isGrading k)
      ((he k).trans (by rw [h3, Nat.cast_zero]))
    obtain rfl : u = limits s t := funext fun k => (h4 k).1
    obtain rfl : q = 0 := funext fun k => (h4 k).2.1
    obtain ⟨φ, hφ, hφl⟩ := hl.exists_strictMono
    exact ⟨φ, hφ, z', hz', hφl⟩

end FurtherProofs.InstantonKnot.SliceDatum
