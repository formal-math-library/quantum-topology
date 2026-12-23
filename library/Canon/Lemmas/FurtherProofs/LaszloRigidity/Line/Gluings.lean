/-
Modifications of flat bundles by words, and the loops of a line.
-/
import Canon.Lemmas.QuantisationTheory.ThetaGluing.Rotation
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Modification

/-!
# Modifications and words

A modification of a flat bundle by the loop of a word has matrices on the half-plane and on a disc.
The loops of the places on a line and at its end are polynomials divided by the coordinate.

## Main results

* `LaszloRigidity.IsModification.exists_isModificationData`: the matrices of a modification.
* `LaszloRigidity.loopMatrix_line`, `LaszloRigidity.loopMatrix_endWord`: the loops of a line.
-/

noncomputable section

open scoped MatrixGroups Topology
open Filter FlatConnection UpperHalfPlane QuantumRep.SUn LaszloRoute

namespace LaszloRigidity

variable {g N : ℕ} {X Y : ℂ → Matrix (Fin N) (Fin N) ℂ}

namespace IsRegular

/-- Regularity depends on the values off `0`. -/
theorem congr (h : IsRegular X) (he : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Y s = X s) : IsRegular Y := by
  obtain ⟨Z, hZ, h1⟩ := h
  exact ⟨Z, hZ, by filter_upwards [he, h1] with s hs hs' using hs.trans hs'⟩

/-- Products of regular matrix functions are regular. -/
theorem mul (hX : IsRegular X) (hY : IsRegular Y) : IsRegular fun s => X s * Y s := by
  obtain ⟨Z, hZ, h1⟩ := hX
  obtain ⟨W, hW, h2⟩ := hY
  refine ⟨fun s => Z s * W s, fun i j => ?_, by
    filter_upwards [h1, h2] with s hs hs' using congrArg₂ _ hs hs'⟩
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hZ i k).mul (hW k j)

/-- Sums of regular matrix functions are regular. -/
theorem add (hX : IsRegular X) (hY : IsRegular Y) : IsRegular fun s => X s + Y s := by
  obtain ⟨Z, hZ, h1⟩ := hX
  obtain ⟨W, hW, h2⟩ := hY
  exact ⟨fun s => Z s + W s, fun i j => (hZ i j).add (hW i j), by
    filter_upwards [h1, h2] with s hs hs' using congrArg₂ _ hs hs'⟩

/-- Adjugates of regular matrix functions are regular. -/
theorem adjugate (hX : IsRegular X) : IsRegular fun s => (X s).adjugate := by
  obtain ⟨Z, hZ, h1⟩ := hX
  refine ⟨fun s => (Z s).adjugate, fun i j => ?_, h1.mono fun s hs => congrArg _ hs⟩
  simp only [Matrix.adjugate_apply, Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun k _ => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hZ _ _

/-- The extension of a regular matrix function of determinant one. -/
theorem exists_det_eq_one (hX : IsRegular X) (hdet : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (X s).det = 1) :
    ∃ Z : ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ i j, AnalyticAt ℂ (fun s => Z s i j) 0) ∧
      (Z 0).det = 1 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), Z s = X s := by
  obtain ⟨Z, hZ, h1⟩ := hX
  refine ⟨Z, hZ, ?_, h1.mono fun s hs => hs.symm⟩
  have h2 : ContinuousAt Z 0 :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hZ i j).continuousAt
  have h3 : Tendsto (fun s => (Z s).det) (𝓝[≠] (0 : ℂ)) (𝓝 (Z 0).det) :=
    ((continuous_id.matrix_det.continuousAt).comp h2).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hdet, h1] with s hs hs'
  rw [← hs', hs]

end IsRegular

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R R' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ}
  {A B : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- The loop of a word times its adjugate. -/
theorem loopMatrix_mul_adjugate (v : List (RootFactor N)) (s : ℂ) :
    loopMatrix v s * (loopMatrix v s).adjugate = 1 := by
  rw [Matrix.mul_adjugate, LaszloLoops.det_loopMatrix, one_smul]

/-- **The matrices of a modification** on the half-plane and on a disc. -/
theorem IsModification.exists_isModificationData (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hA : IsModification (mirrorMarking h) R R' (loopMatrix w) A) :
    ∃ r > 0, ∃ B, IsModificationData (mirrorMarking h) R R' w r A B := by
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := LaszloLoops.exists_isUniformisation_mirrorMarking hg hh
  have hdet : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (A (Complex.I + s) * loopMatrix w s).det = 1 := by
    filter_upwards [hP.eventually_notMem_markedOrbit] with s hs
    rw [Matrix.det_mul, LaszloLoops.det_loopMatrix, mul_one]
    exact hA.det_eq_one ⟨_, hs.1⟩ hs.2
  obtain ⟨B, hB, hB0, hAB⟩ := hA.isRegular.exists_det_eq_one hdet
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_nhdsWithin_iff.1 (hAB.and hdet)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => (hB i j).eventually_analyticAt))
  refine ⟨r, hr, B, hA.isHolomorphicOffOrbit, hA.det_eq_one, hA.map_generator, fun i j s hs =>
    ((hball s hs).2 i j).differentiableAt.differentiableWithinAt, fun s hs => ?_, fun s hs hs0 =>
      ((hball s hs).1 hs0).1⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · exact hB0
  · obtain ⟨h1, h2⟩ := (hball s hs).1 hs0
    rw [h1, h2]

/-- The matrices on the half-plane are a modification. -/
theorem isModification_of_isModificationData (hr : 0 < r)
    (hAB : IsModificationData h R R' w r A B) : IsModification h R R' (loopMatrix w) A where
  isHolomorphicOffOrbit := hAB.isHolomorphicOffOrbit
  det_eq_one := hAB.det_eq_one
  map_generator := hAB.map_generator
  isRegular := by
    have h0 := Metric.ball_mem_nhds (0 : ℂ) hr
    refine ⟨B, fun i j => (hAB.differentiableOn_disc i j).analyticAt h0, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h0]
      with s hs hs' using (hAB.eq_mul s hs' hs).symm

/-! ### The loops of a line -/

/-- Matrix functions that are polynomials are regular. -/
theorem isRegular_of_analyticAt (hX : ∀ i j, AnalyticAt ℂ (fun s => X s i j) 0) : IsRegular X :=
  ⟨X, hX, .of_forall fun _ => rfl⟩

variable (p : {p : Fin N × Fin N // p.1 ≠ p.2})

/-- The loop of a place on the line. -/
theorem loopMatrix_line (b s : ℂ) :
    loopMatrix [(p, -1, b)] s = 1 + (b * s⁻¹) • Matrix.single p.1.1 p.1.2 1 := by
  rw [loopMatrix, loopMatrix, mul_one, Matrix.smul_single, smul_eq_mul, mul_one, zpow_neg_one]

/-- The bundle at zero on a line. -/
theorem isModificationData_line_zero (R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (r : ℝ) :
    IsModificationData h R R [(p, -1, 0)] r (fun _ => 1) fun _ => 1 where
  isHolomorphicOffOrbit _ _ := differentiableOn_const _
  det_eq_one _ _ := Matrix.det_one
  map_generator x _ _ := (one_mul _).trans (mul_one _).symm
  differentiableOn_disc _ _ := differentiableOn_const _
  det_disc _ _ := Matrix.det_one
  eq_mul s _ _ := by rw [loopMatrix_line, zero_mul, zero_smul, add_zero, one_mul]

/-- The loop of a place on the line has a simple pole. -/
theorem isRegular_smul_line (b : ℂ) : IsRegular fun s => s • loopMatrix [(p, -1, b)] s := by
  refine (isRegular_of_analyticAt (X := fun s => s • (1 : Matrix (Fin N) (Fin N) ℂ) +
    b • Matrix.single p.1.1 p.1.2 1) fun i j => ?_).congr ?_
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [loopMatrix_line, smul_add, smul_smul, mul_left_comm, mul_inv_cancel₀ hs, mul_one]

/-- The inverse of the loop of one factor. -/
theorem loopMatrix_mul_neg (m : ℤ) (b s : ℂ) :
    loopMatrix [(p, m, b)] s * loopMatrix [(p, m, -b)] s = 1 := by
  have h1 : Matrix.single p.1.1 p.1.2 (b * s ^ m) * Matrix.single p.1.1 p.1.2 (-b * s ^ m) = 0 :=
    Matrix.single_mul_single_of_ne (h := p.2.symm) ..
  simp only [loopMatrix, mul_one]
  rw [mul_add, mul_one, add_mul, one_mul, h1, add_zero, add_assoc, ← Matrix.single_add, neg_mul,
    add_neg_cancel, Matrix.single_zero, add_zero]

/-- The adjugate of the loop of a place on the line. -/
theorem adjugate_loopMatrix_line (b s : ℂ) :
    (loopMatrix [(p, -1, b)] s).adjugate = loopMatrix [(p, -1, -b)] s := by
  rw [← mul_one (Matrix.adjugate _), ← loopMatrix_mul_neg p (-1) b s, ← mul_assoc,
    Matrix.adjugate_mul, LaszloLoops.det_loopMatrix, one_smul, one_mul]

/-- The loop at infinity of the line. -/
theorem loopMatrix_endWord {s : ℂ} (hs : s ≠ 0) : loopMatrix (endWord p) s =
    1 + s⁻¹ • Matrix.single p.1.1 p.1.2 1 - s • Matrix.single p.1.2 p.1.1 1 -
      (Matrix.single p.1.1 p.1.1 1 + Matrix.single p.1.2 p.1.2 1) := by
  have h1 : Matrix.single p.1.1 p.1.2 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 = 0 :=
    Matrix.single_mul_single_of_ne (h := p.2.symm) ..
  have h2 : Matrix.single p.1.1 p.1.2 (1 : ℂ) * Matrix.single p.1.2 p.1.1 1 =
      Matrix.single p.1.1 p.1.1 1 := by simp
  have h3 : Matrix.single p.1.2 p.1.1 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 =
      Matrix.single p.1.2 p.1.2 1 := by simp
  have h4 : Matrix.single p.1.1 p.1.1 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 =
      Matrix.single p.1.1 p.1.2 1 := by simp
  have h5 : loopMatrix (endWord p) s =
      (1 + s⁻¹ • Matrix.single p.1.1 p.1.2 1) * (1 + (-s) • Matrix.single p.1.2 p.1.1 1) *
        (1 + s⁻¹ • Matrix.single p.1.1 p.1.2 1) := by
    simp only [endWord, loopMatrix, mul_one, mul_assoc, zpow_neg_one, zpow_one, Matrix.smul_single,
      smul_eq_mul, Prod.fst_swap, Prod.snd_swap, one_mul, neg_one_mul]
  rw [h5]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, h1, h2, h3, h4, smul_zero]
  match_scalars <;> field_simp
  ring

end LaszloRigidity

end
