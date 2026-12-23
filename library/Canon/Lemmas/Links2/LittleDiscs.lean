/-
Little discs with frames.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Disk
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Little discs with frames

A little disc `v ↦ a v + b` in the unit disc of `E` together with an element `g` of a group that
acts on `E` by linear isometries gives the embedding `v ↦ a (g v) + b` of the unit disc in itself.
This file has the composition of such embeddings.
-/

namespace Published2.LittleDiscs

open Operad Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type*}

/-- The disc `v ↦ a v + φ b`: the little disc `v ↦ a v + b` with its centre moved by the linear
isometry `φ`. -/
def moveCentre (φ : E ≃ₗᵢ[ℝ] E) (d : LittleDisk E) : LittleDisk E where
  radius := d.radius
  centre := φ d.centre
  radius_pos := d.radius_pos
  radius_add_norm_le := by rw [φ.norm_map]; exact d.radius_add_norm_le
  radius_eq_one := d.radius_eq_one

theorem apart_moveCentre (φ : E ≃ₗᵢ[ℝ] E) {d e : LittleDisk E} (h : d.Apart e) :
    (moveCentre φ d).Apart (moveCentre φ e) := by
  rw [LittleDisk.apart_iff] at h ⊢
  simpa only [moveCentre, ← map_sub, φ.norm_map] using h

/-- The composite of two embeddings of the unit disc in itself, the embedding `v ↦ a (g v) + b`
followed by `v ↦ a' (g' v) + b'`. -/
def compDisc [Mul G] (ρ : G → (E ≃ₗᵢ[ℝ] E)) (d' d : LittleDisk E × G) : LittleDisk E × G :=
  (d'.1.comp (moveCentre (ρ d'.2) d.1), d'.2 * d.2)

theorem compDisc_assoc [Group G] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (d'' d' d : LittleDisk E × G) :
    compDisc ρ (compDisc ρ d'' d') d = compDisc ρ d'' (compDisc ρ d' d) := by
  simp [compDisc, moveCentre, LittleDisk.comp, mul_assoc, smul_smul, add_assoc]

theorem apart_compDisc [Mul G] (ρ : G → (E ≃ₗᵢ[ℝ] E)) (d' : LittleDisk E × G)
    {d e : LittleDisk E × G} (h : d.1.Apart e.1) :
    (compDisc ρ d' d).1.Apart (compDisc ρ d' e).1 := by
  rw [LittleDisk.apart_iff] at h ⊢
  simp only [compDisc, moveCentre, LittleDisk.comp, add_sub_add_right_eq_sub, ← smul_sub,
    ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, ← mul_add,
    Real.norm_of_nonneg d'.1.radius_pos.le]
  exact mul_le_mul_of_nonneg_left h d'.1.radius_pos.le

theorem ball_compDisc_subset [Mul G] (ρ : G → (E ≃ₗᵢ[ℝ] E)) (d' d : LittleDisk E × G) :
    ball (compDisc ρ d' d).1.centre (compDisc ρ d' d).1.radius ⊆ ball d'.1.centre d'.1.radius := by
  refine ball_subset_ball' ?_
  have h := (moveCentre (ρ d'.2) d.1).radius_add_norm_le
  simp only [compDisc, LittleDisk.comp, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg d'.1.radius_pos.le, ← mul_add]
  exact mul_le_of_le_one_right d'.1.radius_pos.le h

theorem apart_compDisc_compDisc [Mul G] (ρ : G → (E ≃ₗᵢ[ℝ] E)) {d' e' : LittleDisk E × G}
    (h : d'.1.Apart e'.1) (d e : LittleDisk E × G) :
    (compDisc ρ d' d).1.Apart (compDisc ρ e' e).1 :=
  h.mono (ball_compDisc_subset ρ d' d) (ball_compDisc_subset ρ e' e)

/-- The embedding `v ↦ a (g v) + b` sends the open unit disc into itself. -/
theorem discMap_mem_ball (φ : E ≃ₗᵢ[ℝ] E) (d : LittleDisk E) {v : E} (hv : v ∈ ball (0 : E) 1) :
    d.radius • φ v + d.centre ∈ ball (0 : E) 1 := by
  rw [mem_ball_zero_iff] at hv ⊢
  have h := norm_add_le (d.radius • φ v) d.centre
  rw [norm_smul, φ.norm_map, Real.norm_of_nonneg d.radius_pos.le] at h
  nlinarith [d.radius_add_norm_le, d.radius_pos]

end Published2.LittleDiscs
