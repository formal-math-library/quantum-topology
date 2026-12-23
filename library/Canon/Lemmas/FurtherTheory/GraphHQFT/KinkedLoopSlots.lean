/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkedLoopView
import Canon.Lemmas.FurtherTheory.SurgeryInvariant.SimplyConnected

/-!
# The slots of the loop with a kink

The viewer has a loop around each of the two slots.  It goes to the given loop in the target, up to
homotopy.

## Main results

* `FurtherTheory.GraphHQFT.kinkedLoop.exists_path_slotLoop`
-/

open Set Braid DefectTQFT FieldTheoryResults.SurgeryHQFT FieldTheoryResults.SurgeryHQFT.Exact
open FurtherTheory.XBraidSurgery (continuous_slotLoop slotLoop_mem)
open scoped Manifold ContDiff unitInterval Real

universe v' w'

noncomputable section

namespace FurtherTheory.GraphHQFT.kinkedLoop

variable (e : Bool)

/-- The way of the loop of a slot towards the strand, from `0` to `1 / 3` and back. -/
def slotWay (s : ℝ) : ℝ :=
  min (1 / 3) (min s (1 - s))

/-- The angle of the loop of a slot around the strand. -/
def slotTurn (s : ℝ) : ℝ :=
  2 * π * max 0 (min 1 (3 * s - 1))

/-- The distance of the loop of a slot to the strand, with a direction. -/
def slotStretch (a : ℕ) (s : ℝ) : ℂ :=
  ⟨1 - 9 / 4 * slotWay s, a * (1 - 3 * slotWay s)⟩

/-- The loop of a slot is on its way or around the strand. -/
theorem slot_cases (a : ℕ) (s : I) :
    (Complex.exp (slotTurn s * Complex.I) = 1 ∧ (0 ≤ slotWay s ∧ slotWay s ≤ 1 / 3) ∧
      slotLoop a s = -Complex.I + (3 * slotWay s : ℝ) * (a + 3 / 4 * Complex.I)) ∨
    (slotWay s = 1 / 3 ∧
      slotLoop a s = a - 1 / 4 * Complex.I * Complex.exp (-(slotTurn s * Complex.I))) := by
  obtain ⟨s, h₀, h₁⟩ := s
  simp only [slotLoop, slotWay, slotTurn]
  split_ifs with h h'
  · left
    rw [min_eq_right (by linarith : 3 * s - 1 ≤ 1), max_eq_left (by linarith),
      min_eq_left (by linarith : s ≤ 1 - s), min_eq_right h]
    exact ⟨by simp, ⟨h₀, h⟩, rfl⟩
  · right
    rw [min_eq_right (by linarith : 3 * s - 1 ≤ 1), max_eq_right (by linarith), min_eq_left]
    · exact ⟨rfl, rfl⟩
    · exact le_min (by linarith) (by linarith)
  · left
    rw [min_eq_left (by linarith : 1 ≤ 3 * s - 1), max_eq_right zero_le_one,
      min_eq_right (by linarith : 1 - s ≤ s), min_eq_right (by linarith)]
    refine ⟨by simp, ⟨by linarith, by linarith⟩, rfl⟩

theorem slotLoop_eq (a : ℕ) (s : I) : slotLoop a s = a -
    Complex.I * (starRingEnd ℂ) (slotStretch a s) * Complex.exp (-(slotTurn s * Complex.I)) := by
  rcases slot_cases a s with ⟨h, -, e⟩ | ⟨h, e⟩
  · rw [e, Complex.exp_neg, h, inv_one, slotStretch]
    apply Complex.ext <;> simp <;> ring
  · have h' : slotStretch a s = (1 / 4 : ℝ) := by
      rw [slotStretch, h]
      apply Complex.ext <;> norm_num
    rw [e, h', Complex.conj_ofReal]
    push_cast
    ring

/-- The angle at which the strand from the first slot passes the slot `a` between the coupon and the
crossing. -/
def slotAngle (a : ℕ) : ℝ :=
  π / 2 + (-a : ℤ) * (2 * π)

theorem drawnPoint_slotAngle (a : Fin 2) : drawnPoint (word e) 0 (slotAngle a) = (a : ℕ) := by
  have hπ := Real.pi_pos
  rw [slotAngle, drawnPoint_add_int_mul, drawnPoint_of_abs_le _ _ (abs_of_pos (by positivity)).le,
    strandPerm_word]
  fin_cases a
  · simp
  · simp

theorem exp_turn_slotAngle (a : Fin 2) :
    Complex.exp (turn e (slotAngle a) * Complex.I) = (-1) ^ (a : ℕ) := by
  have hπ := Real.pi_ne_zero
  fin_cases a
  · have h : slotAngle 0 / π = 1 / 2 := by
      simp [slotAngle]
      field_simp
    change Complex.exp (turn e (slotAngle 0) * Complex.I) = _
    rw [turn, h, turnAngle_of_nonpos e (by norm_num : (1 / 2 - 1 / 2 : ℝ) ≤ 0),
      turnAngle_of_one_le e (by norm_num : (1 : ℝ) ≤ 1 / 2 + 3 / 2)]
    simp
  · have h : slotAngle 1 / π = -(3 / 2) := by
      simp [slotAngle]
      field_simp
      norm_num
    change Complex.exp (turn e (slotAngle 1) * Complex.I) = _
    rw [turn, h, turnAngle_of_nonpos e (by norm_num : (-(3 / 2) - 1 / 2 : ℝ) ≤ 0),
      turnAngle_of_nonpos e (by norm_num : (-(3 / 2) + 3 / 2 : ℝ) ≤ 0), zero_add, zero_sub,
      Complex.ofReal_neg, neg_mul, exp_neg_turnAngle_one]
    simp

theorem beside_slotAngle (a : Fin 2) (s : I) :
    beside e (slotAngle a) (slotTurn s) (slotStretch a s) = slotLoop a s := by
  rw [beside, drawnPoint_slotAngle, slotLoop_eq]

theorem slot_conditions (a : Fin 2) (s : I) : slotStretch a s ∈ Complex.slitPlane ∧
    across e (slotAngle a) (slotTurn s) (slotStretch a s) ∈ Complex.slitPlane ∧
      ‖beside e (slotAngle a) (slotTurn s) (slotStretch a s) - 1 / 2‖ ^ 2 ≤ 5 / 4 := by
  rcases slot_cases a s with ⟨h, ⟨h₀, h₁⟩, e'⟩ | ⟨h, -⟩
  · refine ⟨.inl ?_, .inr ?_, ?_⟩
    · change 0 < 1 - 9 / 4 * slotWay s
      linarith
    · rw [across, add_mul, Complex.exp_add, h, exp_turn_slotAngle]
      fin_cases a <;> simp [slotStretch] <;> intro h' <;> linarith
    · rw [beside_slotAngle, e', Complex.sq_norm, Complex.normSq_apply]
      fin_cases a <;> norm_num <;> nlinarith
  · have h' : slotStretch a s = (1 / 4 : ℝ) := by
      rw [slotStretch, h]
      apply Complex.ext <;> norm_num
    rw [h']
    exact conditions_of_le e (by norm_num) le_rfl _ _

/-- The loop of a slot avoids the graph. -/
theorem slotLoop_notMem (a : Fin 2) (s : I) :
    spaceSphere (spacePoint 2 (slotLoop a s) (π / 2)) ∉ (graph e).support := by
  have hπ := Real.pi_pos
  have h := slotLoop_mem a s
  have ha : |π / 2| = π / 2 := abs_of_pos (by positivity)
  exact notMem_support e h.1 ha.le (by simpa using h.2 0) (by simpa using h.2 1)
    (.inr (by rw [ha]; linarith))

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x)

/-- **The loop of a slot**, seen by the viewer, is the given loop up to homotopy. -/
theorem exists_path_slotLoop (a : Fin 2) : ∃ q : Path x x, q.Homotopic p ∧
    ∀ s : I, q s = view e p ⟨_, slotLoop_notMem e a s⟩ := by
  have hπ := Real.pi_pos
  have h₀ : slotLoop a ((0 : I) : ℝ) = -Complex.I := by norm_num [slotLoop]
  have h₁ : slotLoop a ((1 : I) : ℝ) = -Complex.I := by norm_num [slotLoop]
  let γ : Path (⟨_, slotLoop_notMem e a 0⟩ : ↥(graph e).supportᶜ) ⟨_, slotLoop_notMem e a 0⟩ := {
    toFun := fun s => ⟨_, slotLoop_notMem e a s⟩
    continuous_toFun := by
      refine .subtype_mk (contMDiff_spaceSphere.continuous.comp ?_) _
      have h := continuous_slotLoop a
      unfold spacePoint ClosedBraid.cyl ClosedBraid.pagePos
      fun_prop
    source' := rfl
    target' := by simp only [h₀, h₁] }
  have hκ : Continuous fun s : I => slotStretch a s :=
    Complex.equivRealProdCLM.symm.continuous.comp (.prodMk (by unfold slotWay; fun_prop)
      (by unfold slotWay; fun_prop))
  have hγ : Rises (angle e) γ _ _ := rises_of_beside e (θ := fun _ => slotAngle a)
    (ψ := fun s => slotTurn s) (κ := fun s => slotStretch a s) continuous_const
    (by unfold slotTurn; fun_prop) hκ
    (fun s => by fin_cases a <;> simp [slotAngle] <;> constructor <;> linarith)
    (fun s => (slot_conditions e a s).1) (fun s => (slot_conditions e a s).2.1)
    (fun s => (slot_conditions e a s).2.2) fun s => by
      rw [beside_slotAngle, slotAngle, spacePoint_add_int_mul]
      rfl
  have e₀ : slotTurn ((0 : I) : ℝ) = 0 := by norm_num [slotTurn]
  have e₁ : slotTurn ((1 : I) : ℝ) = 0 + 2 * π := by norm_num [slotTurn]
  have e₂ : slotStretch a ((1 : I) : ℝ) = slotStretch a ((0 : I) : ℝ) := by
    simp [slotStretch, slotWay]
  rw [e₀, e₁, e₂, besideAngle_add_two_pi] at hγ
  have hx : 1 ≤ spacePoint 2 (slotLoop a ((0 : I) : ℝ)) (π / 2) 2 := by
    rw [spacePoint_apply_two, h₀]
    simp
  have hx' := view_of_high e p hx (slotLoop_notMem e a 0)
  exact ⟨(γ.map (view e p).continuous).cast hx'.symm hx'.symm,
    homotopic_of_rises p hγ (angle_of_high e hx _) fun _ => rfl, fun _ => rfl⟩

end FurtherTheory.GraphHQFT.kinkedLoop
