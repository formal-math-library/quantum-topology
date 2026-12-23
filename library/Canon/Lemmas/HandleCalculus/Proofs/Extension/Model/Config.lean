/-
The configuration of holes for one handle step.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Planar

/-!
# The configuration of a handle step

For `m + 1` holes the configuration has the hole `(1/2, 0)`, which is to be cut, for `m ≥ 1` its
mirror image `(-1/2, 0)`, and the others on the vertical axis at heights at most `1/10`, placed
symmetrically; all radii are `1 / (1000 (m + 1))`.  It is invariant under the reflections in the
two axes, but for `m = 0` only in the horizontal one.

## Main definitions

* `HandleCalculus.flipX`, `HandleCalculus.flipY`: the reflections of the plane.
* `HandleCalculus.stepCentre m`, `HandleCalculus.stepRadius m`, `HandleCalculus.stepFun m`.

## Main results

* `HandleCalculus.isRound_step`
* `HandleCalculus.stepFun_flipY`, `HandleCalculus.stepFun_flipX`
-/

open Set Manifold.SpunDomain
open scoped ContDiff

noncomputable section

namespace HandleCalculus

/-- The squared length of a vector of the plane. -/
theorem plane_norm_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The reflection of the plane in the vertical axis. -/
def flipX : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := !₂[-p 0, p 1]
  invFun p := !₂[-p 0, p 1]
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

/-- The reflection of the plane in the horizontal axis. -/
def flipY : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := !₂[p 0, -p 1]
  invFun p := !₂[p 0, -p 1]
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

/-- The values of the reflection in the vertical axis. -/
theorem flipX_apply (p : Plane) : flipX p = !₂[-p 0, p 1] := rfl

/-- The values of the reflection in the horizontal axis. -/
theorem flipY_apply (p : Plane) : flipY p = !₂[p 0, -p 1] := rfl

variable (m : ℕ)

/-- The centres of the holes. -/
def stepCentre (i : Fin (m + 1)) : Plane :=
  if (i : ℕ) = 0 then !₂[1 / 2, 0]
  else if (i : ℕ) = 1 then !₂[-(1 / 2), 0]
  else !₂[0, (2 * (i : ℝ) - (m + 2)) / (10 * (m + 1))]

/-- The radius of the holes. -/
def stepRadius : ℝ :=
  1 / (1000 * (m + 1))

/-- The function of the configuration. -/
def stepFun : Plane → ℝ :=
  roundFun (stepCentre m) (stepRadius m)

/-- The radius is positive. -/
theorem stepRadius_pos : 0 < stepRadius m := by
  unfold stepRadius
  positivity

/-- The radius is small. -/
theorem stepRadius_le : stepRadius m ≤ 1 / 1000 := by
  unfold stepRadius
  gcongr
  linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]

/-- The hole to be cut. -/
@[simp]
theorem stepCentre_zero : stepCentre m 0 = !₂[1 / 2, 0] := by
  simp [stepCentre]

variable {m}

/-- The other centres are on the left, low. -/
theorem stepCentre_bound {i : Fin (m + 1)} (hi : i ≠ 0) :
    stepCentre m i 0 ≤ 0 ∧ |stepCentre m i 1| ≤ 1 / 10 := by
  have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  simp only [stepCentre, if_neg hi']
  split_ifs with h1
  · norm_num
  · refine ⟨le_of_eq (by simp), ?_⟩
    have h2 : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ (i : ℕ) by omega)
    have h3 : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 * (m + 1)), div_le_iff₀ (by positivity)]
    rw [abs_le]
    constructor <;> linarith

variable (m)

/-- The configuration is a round one. -/
theorem isRound_step : IsRound (stepCentre m) (stepRadius m) := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  refine ⟨hr, fun i => ?_, ?_⟩
  · have hle : ‖stepCentre m i‖ ^ 2 ≤ (3 / 4) ^ 2 := by
      rw [plane_norm_sq]
      rcases eq_or_ne i 0 with rfl | hi
      · norm_num
      · obtain ⟨-, h1⟩ := stepCentre_bound hi
        have h0 : stepCentre m i 0 ^ 2 ≤ 1 / 4 := by
          simp only [stepCentre]
          split_ifs <;> norm_num
        nlinarith [abs_le.1 h1]
    linarith [le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hle]
  · have key : ∀ i j : Fin (m + 1), (i : ℕ) < j →
        2 * stepRadius m < ‖stepCentre m i - stepCentre m j‖ := fun i j hij => by
      have hsq : ∀ p : Plane, (2 * stepRadius m) ^ 2 < p 0 ^ 2 + p 1 ^ 2 →
          2 * stepRadius m < ‖p‖ := fun p hp =>
        lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hp.trans_eq (plane_norm_sq p).symm)
      refine hsq _ ?_
      have hr2 : (2 * stepRadius m) ^ 2 ≤ (1 / 500) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      simp only [stepCentre, show (j : ℕ) ≠ 0 by omega, if_false]
      split_ifs with h0 h1 h1 h2 h3
      · norm_num; linarith [abs_of_pos hr]
      · simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg ((2 * (j : ℝ) - (m + 2)) / (10 * (m + 1)))]
      · omega
      · simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg ((2 * (j : ℝ) - (m + 2)) / (10 * (m + 1)))]
      · omega
      · simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
        have hm : (0 : ℝ) < m + 1 := by positivity
        rw [← sub_div, stepRadius]
        field_simp
        nlinarith
    intro i j hij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact key i j h
    · rw [norm_sub_rev]
      exact key j i h

/-- The configuration defines a planar domain. -/
theorem isDefining_step : IsDefining (stepFun m) :=
  (isRound_step m).isDefining

/-- The permutation of the holes by the reflection in the horizontal axis. -/
def stepPermY : Equiv.Perm (Fin (m + 1)) :=
  Function.Involutive.toPerm
    (fun i => if h : (i : ℕ) < 2 then i else ⟨m + 2 - i, by omega⟩) fun i => by
      apply Fin.ext
      simp only
      split_ifs <;> (try dsimp only at *) <;> omega

/-- Only the hole to be cut goes to it. -/
theorem stepPermY_eq_zero (i : Fin (m + 1)) : stepPermY m i = 0 ↔ i = 0 := by
  have hi := i.2
  change (if h : (i : ℕ) < 2 then i else ⟨m + 2 - i, by omega⟩) = 0 ↔ i = 0
  split_ifs with h
  · exact Iff.rfl
  · simp only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod]
    omega

/-- The permutation follows the reflection. -/
theorem stepCentre_permY (i : Fin (m + 1)) :
    stepCentre m (stepPermY m i) = flipY (stepCentre m i) := by
  rw [flipY_apply]
  change stepCentre m (if h : (i : ℕ) < 2 then i else ⟨m + 2 - i, by omega⟩) = _
  have him := i.2
  ext k
  simp only [stepCentre]
  split_ifs <;> (try dsimp only at *) <;> first | omega | skip
  all_goals fin_cases k <;> simp
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

variable {m}

/-- The configuration is symmetric in the horizontal axis. -/
theorem stepFun_flipY (p : Plane) : stepFun m (flipY p) = stepFun m p :=
  roundFun_comp_isometry flipY (stepPermY m) (stepCentre_permY m) p

/-- With at least two holes it is symmetric in the vertical axis. -/
theorem stepFun_flipX (hm : 1 ≤ m) (p : Plane) : stepFun m (flipX p) = stepFun m p := by
  have h1 : (1 : ℕ) < m + 1 := by omega
  refine roundFun_comp_isometry flipX (Equiv.swap 0 ⟨1, h1⟩) (fun i => ?_) p
  rw [flipX_apply]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [Equiv.swap_apply_left]
    ext k; fin_cases k <;> simp [stepCentre]
  rcases eq_or_ne i ⟨1, h1⟩ with rfl | hi1
  · rw [Equiv.swap_apply_right]
    ext k; fin_cases k <;> simp [stepCentre]
  rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  have ha : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
  have hb : (i : ℕ) ≠ 1 := fun h => hi1 (Fin.ext h)
  ext k; fin_cases k <;> simp [stepCentre, ha, hb]

end HandleCalculus
