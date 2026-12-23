/-
Half turns about two coordinate axes and the quaternions over them.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame

/-!
# Half turns and their lifts

The half turns about the first two axes commute and generate four rotations; the quaternions `i`
and `j` over them anticommute.  The twisted bundles of the tori have these as holonomies.

## Main results

* `GaugeAnalysis.Excision.TwistedTorus.liftsRotation_pow`: powers of the units lie over the turns.
* `GaugeAnalysis.Excision.TwistedTorus.powI_mul_powJ`: the sign of their commutation.
-/

noncomputable section

namespace GaugeAnalysis.Excision.TwistedTorus

open scoped Quaternion
open InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame (lifts_mul)

/-! ### The half turns -/

/-- The rotation whose diagonal has the parities of `b`, `a` and `a + b`: the product of `a` half
turns about the first axis and `b` about the second. -/
def turn (a b : ℤ) : End3 :=
  ofMatrix (Matrix.diagonal ![(-1 : ℝ) ^ b, (-1) ^ a, (-1) ^ (a + b)])

/-- Turns add. -/
theorem turn_mul (a b c d : ℤ) : turn a b * turn c d = turn (a + c) (b + d) := by
  have h : (-1 : ℝ) ≠ 0 := by norm_num
  rw [turn, turn, turn, ofMatrix, ofMatrix, ofMatrix, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext k
  fin_cases k <;> simp [zpow_add₀ h]
  ring

/-- No turn is the identity. -/
theorem turn_zero : turn 0 0 = 1 := by
  rw [turn, ofMatrix, show ![(-1 : ℝ) ^ (0 : ℤ), (-1) ^ (0 : ℤ), (-1) ^ ((0 : ℤ) + 0)] = fun _ => 1
    from funext fun k => by fin_cases k <;> simp, Matrix.diagonal_one, map_one]

/-- A turn is an involution. -/
theorem turn_mul_self (a b : ℤ) : turn a b * turn a b = 1 := by
  rw [turn_mul, ← turn_zero, turn, turn]
  congr 2
  funext k
  fin_cases k <;>
    simp [← two_mul, show 2 * a + 2 * b = 2 * (a + b) by ring, (even_two_mul _).neg_one_zpow]

/-- A turn is symmetric. -/
theorem star_turn (a b : ℤ) : star (turn a b) = turn a b := by
  rw [turn, ofMatrix, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 2

/-- A turn is a rotation. -/
theorem isRotation_turn (a b : ℤ) : IsRotation (turn a b) := by
  refine ⟨by rw [star_turn, turn_mul_self], ?_⟩
  have h : (-1 : ℝ) ≠ 0 := by norm_num
  rw [ContinuousLinearMap.det, turn, ofMatrix, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal,
    Fin.prod_univ_three]
  show (-1 : ℝ) ^ b * (-1) ^ a * (-1) ^ (a + b) = 1
  rw [← zpow_add₀ h, ← zpow_add₀ h, show b + a + (a + b) = 2 * (a + b) by ring]
  exact Even.neg_one_zpow ⟨a + b, by ring⟩

/-! ### Quaternions over the turns -/

/-- The second imaginary unit. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The components of the second unit. -/
theorem unitJ_components :
    unitJ.re = 0 ∧ unitJ.imI = 0 ∧ unitJ.imJ = 1 ∧ unitJ.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The inverse of a lift lies over the inverse. -/
theorem liftsRotation_inv {p : ℍ[ℝ]} {g g' : End3} (hp : LiftsRotation p g) (hg : g * g' = 1) :
    LiftsRotation p⁻¹ g' := by
  have hn : Quaternion.normSq p = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hp.1, one_mul]
  have hs : star p * p = 1 := by rw [Quaternion.star_mul_self, hn]; simp
  have hi : p⁻¹ = star p := inv_eq_of_mul_eq_one_left hs
  refine ⟨by rw [norm_inv, hp.1, inv_one], fun v => ?_⟩
  have h := congrArg (fun a => star p * a * p) (hp.2 (g' v))
  rw [show g (g' v) = v by rw [← mul_apply_eq_comp, hg]; rfl] at h
  simp only [mul_assoc, hs, mul_one] at h
  rw [← mul_assoc (star p) p, hs, one_mul] at h
  rw [hi, star_star, ← h, mul_assoc]

/-- The two units lie over the two half turns. -/
theorem liftsRotation_units :
    LiftsRotation unitI (turn 1 0) ∧ LiftsRotation unitJ (turn 0 1) := by
  have hn : ∀ q : ℍ[ℝ], q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 → ‖q‖ = 1 := fun q hq => by
    have h := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def', hq] at h
    nlinarith [norm_nonneg q]
  refine ⟨⟨hn _ (by simp [unitI]), fun v => ?_⟩, ⟨hn _ (by simp [unitJ]), fun v => ?_⟩⟩ <;>
    ext <;> simp [turn, ofMatrix_apply, Fin.sum_univ_three, im_re, im_imI, im_imJ, im_imK,
      unitI_re, unitI_imI, unitI_imJ, unitI_imK, unitJ_components,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The quaternion `iᵃ`. -/
def powI (a : ℤ) : ℍ[ℝ] := unitI ^ a

/-- The quaternion `jᵇ`. -/
def powJ (b : ℤ) : ℍ[ℝ] := unitJ ^ b

/-- The units are not zero. -/
theorem units_ne_zero : unitI ≠ 0 ∧ unitJ ≠ 0 :=
  ⟨fun h => by simpa [h] using liftsRotation_units.1.1,
    fun h => by simpa [h] using liftsRotation_units.2.1⟩

/-- Powers lie over turns. -/
theorem liftsRotation_pow (a : ℤ) :
    LiftsRotation (powI a) (turn a 0) ∧ LiftsRotation (powJ a) (turn 0 a) := by
  obtain ⟨hi, hj⟩ := units_ne_zero
  induction a using Int.induction_on with
  | zero => simp [powI, powJ, turn_zero, liftsRotation_one]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [powI, zpow_add_one₀ hi, show turn (n + 1) 0 = turn n 0 * turn 1 0 by simp [turn_mul]]
      exact lifts_mul ih.1 liftsRotation_units.1
    · rw [powJ, zpow_add_one₀ hj, show turn 0 (n + 1) = turn 0 n * turn 0 1 by simp [turn_mul]]
      exact lifts_mul ih.2 liftsRotation_units.2
  | pred n ih =>
    refine ⟨?_, ?_⟩
    · rw [powI, zpow_sub_one₀ hi, show turn (-n - 1) 0 = turn (-n) 0 * turn (-1) 0 by
        simp [turn_mul, sub_eq_add_neg]]
      exact lifts_mul ih.1 (liftsRotation_inv liftsRotation_units.1
        (by simp [turn_mul, turn_zero]))
    · rw [powJ, zpow_sub_one₀ hj, show turn 0 (-n - 1) = turn 0 (-n) * turn 0 (-1) by
        simp [turn_mul, sub_eq_add_neg]]
      exact lifts_mul ih.2 (liftsRotation_inv liftsRotation_units.2
        (by simp [turn_mul, turn_zero]))

/-- The sign by which the powers fail to commute. -/
theorem powI_mul_powJ (a b : ℤ) :
    powI a * powJ b = (if Odd a ∧ Odd b then -1 else 1) * (powJ b * powI a) := by
  obtain ⟨hi, hj⟩ := units_ne_zero
  have ei : unitI * unitI = -1 := by
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      unitI_re, unitI_imI, unitI_imJ, unitI_imK]
  have ej : unitJ * unitJ = -1 := by
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      unitJ_components]
  have eij : unitI * unitJ = -(unitJ * unitI) := by
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      unitI_re, unitI_imI, unitI_imJ, unitI_imK, unitJ_components]
  have cI : ∀ (m : ℤ) (q : ℍ[ℝ]), Commute (powI (2 * m)) q := fun m q => by
    rw [powI, zpow_mul, zpow_two, ei]
    exact (Commute.neg_one_left q).zpow_left₀ m
  have cJ : ∀ (m : ℤ) (q : ℍ[ℝ]), Commute (powJ (2 * m)) q := fun m q => by
    rw [powJ, zpow_mul, zpow_two, ej]
    exact (Commute.neg_one_left q).zpow_left₀ m
  rcases Int.even_or_odd' a with ⟨m, rfl | rfl⟩
  · rw [if_neg fun h => absurd h.1 (by simp), one_mul, (cI m _).eq]
  rcases Int.even_or_odd' b with ⟨l, rfl | rfl⟩
  · rw [if_neg fun h => absurd h.2 (by simp), one_mul, (cJ l _).eq]
  rw [if_pos ⟨by simp, by simp⟩,
    show powI (2 * m + 1) = powI (2 * m) * unitI by rw [powI, powI, zpow_add_one₀ hi],
    show powJ (2 * l + 1) = powJ (2 * l) * unitJ by rw [powJ, powJ, zpow_add_one₀ hj]]
  calc powI (2 * m) * unitI * (powJ (2 * l) * unitJ)
      = powI (2 * m) * powJ (2 * l) * (unitI * unitJ) := by
        rw [mul_assoc, ← mul_assoc unitI, ← (cJ l unitI).eq, mul_assoc, mul_assoc]
    _ = -(powJ (2 * l) * powI (2 * m) * (unitJ * unitI)) := by
        rw [eij, mul_neg, (cI m _).eq]
    _ = -1 * (powJ (2 * l) * unitJ * (powI (2 * m) * unitI)) := by
        rw [neg_one_mul, mul_assoc (powJ _) unitJ, ← mul_assoc unitJ, ← (cI m unitJ).eq,
          mul_assoc, mul_assoc]

end GaugeAnalysis.Excision.TwistedTorus

end
