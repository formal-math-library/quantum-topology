/-
Coordinates about the barycentre of a simplex.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Coordinates about the barycentre of a simplex

A cube about the origin of `ℝᵏ` is sent into the interior of the standard simplex of dimension `k`:
the barycentric coordinates other than the first one are increased by the coordinates in the cube.
Outside the cube the coordinates are cut off.

## Main definitions and results

* `FurtherTheorems.StableTheory.cubeRadius`: the radius of the cube.
* `FurtherTheorems.StableTheory.centred`: the map.
* `FurtherTheorems.StableTheory.centred_offset`: its inverse.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The radius of the cube about the barycentre. -/
def cubeRadius (k : ℕ) : ℝ := 1 / (k + 1) ^ 2

/-- The radius is positive. -/
theorem cubeRadius_pos (k : ℕ) : 0 < cubeRadius k := by
  unfold cubeRadius
  positivity

/-- A number cut off at the radius of the cube. -/
def cutOff (k : ℕ) (x : ℝ) : ℝ := max (-cubeRadius k) (min (cubeRadius k) x)

/-- A number cut off is at most the radius. -/
theorem abs_cutOff_le (k : ℕ) (x : ℝ) : |cutOff k x| ≤ cubeRadius k :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith [cubeRadius_pos k]) (min_le_left _ _)⟩

/-- Numbers up to the radius are not changed. -/
theorem cutOff_eq {k : ℕ} {x : ℝ} (h : |x| ≤ cubeRadius k) : cutOff k x = x := by
  rw [cutOff, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- The barycentric coordinates of the point of the cube. -/
def centredCoord (k : ℕ) (w : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 / (k + 1) - ∑ l, cutOff k (w l)) fun l => 1 / (k + 1) + cutOff k (w l)

/-- The barycentric coordinates are positive. -/
theorem centredCoord_pos (k : ℕ) (w : Fin k → ℝ) (i : Fin (k + 1)) : 0 < centredCoord k w i := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  refine Fin.cases ?_ (fun l => ?_) i
  · have h1 : ∑ l, cutOff k (w l) ≤ ∑ _ : Fin k, cubeRadius k :=
      Finset.sum_le_sum fun l _ => (le_abs_self _).trans (abs_cutOff_le k _)
    have h2 : (k : ℝ) * cubeRadius k < 1 / (k + 1) := by
      rw [cubeRadius, mul_one_div, div_lt_div_iff₀ (by positivity) hk]
      nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    show 0 < 1 / ((k : ℝ) + 1) - ∑ l, cutOff k (w l)
    linarith
  · have h1 := (abs_le.1 (abs_cutOff_le k (w l))).1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast l.pos
    have h2 : cubeRadius k < 1 / (k + 1) := by
      rw [cubeRadius, div_lt_div_iff₀ (by positivity) hk]
      nlinarith
    show 0 < 1 / ((k : ℝ) + 1) + cutOff k (w l)
    linarith

/-- The cube about the barycentre of a simplex. -/
def centred (k : ℕ) (w : Fin k → ℝ) : stdSimplex ℝ (Fin (k + 1)) :=
  ⟨centredCoord k w, fun i => (centredCoord_pos k w i).le, by
    rw [Fin.sum_univ_succ]
    simp only [centredCoord, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring⟩

/-- The points of the cube are inside the simplex. -/
theorem centred_ne_zero (k : ℕ) (w : Fin k → ℝ) (i : Fin (k + 1)) : centred k w i ≠ 0 :=
  (centredCoord_pos k w i).ne'

/-- The map of the cube is continuous. -/
theorem continuous_centred (k : ℕ) : Continuous (centred k) := by
  have h : ∀ l : Fin k, Continuous fun w : Fin k → ℝ => cutOff k (w l) := fun l =>
    continuous_const.max (continuous_const.min (continuous_apply l))
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Fin.cases ?_ (fun l => ?_) i
  · exact continuous_const.sub (continuous_finsetSum _ fun l _ => h l)
  · exact continuous_const.add (h l)

/-- The origin is sent to the barycentre. -/
theorem centred_zero (k : ℕ) : centred k 0 = stdSimplex.barycenter := by
  have h : cutOff k 0 = 0 := cutOff_eq (by simpa using (cubeRadius_pos k).le)
  ext i
  show centredCoord k 0 i = ((Fintype.card (Fin (k + 1)) : ℝ))⁻¹
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [centredCoord, h]

/-- The differences of the barycentric coordinates from those of the barycentre. -/
def offset (k : ℕ) (t : stdSimplex ℝ (Fin (k + 1))) (l : Fin k) : ℝ := t l.succ - 1 / (k + 1)

/-- The differences are continuous. -/
theorem continuous_offset (k : ℕ) : Continuous (offset k) :=
  continuous_pi fun l =>
    ((continuous_apply l.succ).comp continuous_subtype_val).sub continuous_const

/-- In the cube the map is inverse to the differences. -/
theorem offset_centred {k : ℕ} {w : Fin k → ℝ} (hw : ∀ l, |w l| ≤ cubeRadius k) :
    offset k (centred k w) = w := funext fun l => by
  show 1 / ((k : ℝ) + 1) + cutOff k (w l) - 1 / (k + 1) = w l
  rw [cutOff_eq (hw l)]
  ring

/-- Near the barycentre the map is inverse to the differences. -/
theorem centred_offset {k : ℕ} {t : stdSimplex ℝ (Fin (k + 1))}
    (ht : ∀ l, |offset k t l| ≤ cubeRadius k) : centred k (offset k t) = t := by
  have h1 := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_succ] at h1
  ext i
  refine Fin.cases ?_ (fun l => ?_) i
  · show 1 / ((k : ℝ) + 1) - ∑ l, cutOff k (offset k t l) = t 0
    have h2 : ∑ l, cutOff k (offset k t l) = ∑ l : Fin k, (t l.succ - 1 / ((k : ℝ) + 1)) :=
      Finset.sum_congr rfl fun l _ => cutOff_eq (ht l)
    have h3 : (k : ℝ) * (1 / (k + 1)) = 1 - 1 / (k + 1) := by
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h3]
    linarith
  · show 1 / ((k : ℝ) + 1) + cutOff k (offset k t l) = t l.succ
    rw [cutOff_eq (ht l), offset]
    ring

end FurtherTheorems.StableTheory
