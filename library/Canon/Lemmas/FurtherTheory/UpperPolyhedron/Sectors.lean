/-
A polygon cut into triangles round its centre.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Polygon
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Triangle

/-!
# The sectors of a polygon

A polygon with `n` corners, drawn as the unit disc, is cut into `n` sectors by the radii to its
corners.  Every sector is the image of a triangle, with the third corner of the triangle at the
centre.  Two points of the triangles go to the same point of the disc if both go to the centre or
they lie at the same place on the two sides of a radius.

## Main definitions

* `FurtherTheory.Polygon.sectorPoint`: the map from the triangles to the disc.

## Main results

* `FurtherTheory.Polygon.exists_sectorPoint_eq`: the sectors cover the disc.
* `FurtherTheory.Polygon.sectorPoint_eq_iff`: the points of the triangles that are glued.
-/

open FurtherTheory.MapSurface

namespace FurtherTheory.Polygon

variable {n : ℕ}

/-- The point of the disc that belongs to a point of the triangle of the sector `k`, given by its
barycentric coordinates: the first two corners of the triangle go to the corners `k` and `k + 1` of
the polygon and the third one goes to the centre. -/
noncomputable def sectorPoint (n : ℕ) (p : Fin n × stdSimplex ℝ (Fin 3)) : ℂ :=
  (1 - p.2 2) • turn n (p.1 + p.2 1 / (1 - p.2 2))

/-- The third barycentric coordinate gives the distance from the circle. -/
theorem norm_sectorPoint (p : Fin n × stdSimplex ℝ (Fin 3)) : ‖sectorPoint n p‖ = 1 - p.2 2 := by
  rw [sectorPoint, norm_smul, norm_turn, mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 (stdSimplex.le_one p.2 2))]

/-- The sectors lie in the disc. -/
theorem sectorPoint_mem (p : Fin n × stdSimplex ℝ (Fin 3)) :
    sectorPoint n p ∈ Metric.closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, norm_sectorPoint]
  linarith [stdSimplex.zero_le p.2 2]

/-- The third corner of every triangle goes to the centre. -/
theorem sectorPoint_eq_zero_iff {p : Fin n × stdSimplex ℝ (Fin 3)} :
    sectorPoint n p = 0 ↔ p.2 2 = 1 := by
  rw [← norm_eq_zero, norm_sectorPoint, sub_eq_zero, eq_comm]

/-- The map to the disc is continuous. -/
theorem continuous_sectorPoint : Continuous (sectorPoint n) := by
  have h (i : Fin 3) : Continuous fun p : Fin n × stdSimplex ℝ (Fin 3) => p.2 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have h' : Continuous fun p : Fin n × stdSimplex ℝ (Fin 3) => (p.1 : ℝ) :=
    (continuous_of_discreteTopology (f := fun k : Fin n => (k : ℝ))).comp continuous_fst
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 2 = 1
  · rw [ContinuousAt, sectorPoint_eq_zero_iff.2 hp]
    exact squeeze_zero_norm (fun q => (norm_sectorPoint q).le)
      ((continuous_const.sub (h 2)).tendsto' p 0 (sub_eq_zero_of_eq hp.symm))
  · have h2 : ContinuousAt (fun p : Fin n × stdSimplex ℝ (Fin 3) => 1 - p.2 2) p :=
      (continuous_const.sub (h 2)).continuousAt
    exact h2.smul ((continuous_turn n).continuousAt.comp
      (h'.continuousAt.add ((h 1).continuousAt.div h2 (sub_ne_zero.2 (Ne.symm hp)))))

/-- **The sectors cover the disc.** -/
theorem exists_sectorPoint_eq [NeZero n] {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ p, sectorPoint n p = z := by
  rcases eq_or_ne z 0 with rfl | h0
  · exact ⟨(0, stdSimplex.vertex 2), sectorPoint_eq_zero_iff.2 (by simp)⟩
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  obtain ⟨t, ht0, htn, ht⟩ := exists_turn (NeZero.pos n) (z := (‖z‖⁻¹ : ℝ) • z)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0])
  have h1 : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.2 (Nat.floor_le ht0)
  have h2 : 0 ≤ 1 - (t - ⌊t⌋₊) := by linarith [Nat.lt_floor_add_one t]
  refine ⟨(⟨⌊t⌋₊, (Nat.floor_lt ht0).2 htn⟩, ⟨![‖z‖ * (1 - (t - ⌊t⌋₊)), ‖z‖ * (t - ⌊t⌋₊), 1 - ‖z‖],
    fun i => ?_, ?_⟩), ?_⟩
  · fin_cases i
    exacts [mul_nonneg (norm_nonneg z) h2, mul_nonneg (norm_nonneg z) h1, sub_nonneg.2 hz]
  · rw [Fin.sum_univ_three]
    change ‖z‖ * (1 - (t - ⌊t⌋₊)) + ‖z‖ * (t - ⌊t⌋₊) + (1 - ‖z‖) = 1
    ring
  · change (1 - (1 - ‖z‖)) • turn n (⌊t⌋₊ + ‖z‖ * (t - ⌊t⌋₊) / (1 - (1 - ‖z‖))) = z
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hz0, add_sub_cancel, ← ht, smul_smul,
      mul_inv_cancel₀ hz0, one_smul]

/-- Congruent numbers differ by a multiple of the modulus. -/
theorem modEq_iff_exists {i j : ℕ} : i ≡ j [MOD n] ↔ ∃ m : ℤ, (i : ℤ) = j + m * n := by
  rw [Nat.ModEq.comm, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  exact exists_congr fun m => by rw [sub_eq_iff_eq_add', mul_comm]

/-- The corners of a polygon have numbers up to full turns. -/
theorem turn_natCast_eq_turn_iff (hn : 0 < n) {i j : ℕ} :
    turn n i = turn n j ↔ i ≡ j [MOD n] := by
  rw [turn_eq_turn_iff hn, modEq_iff_exists]
  exact_mod_cast Iff.rfl

/-- The points `p` and `q` lie at the same place on the two sides of a radius. -/
def AreOpposite (p q : Fin n × stdSimplex ℝ (Fin 3)) : Prop :=
  p.2 0 = 0 ∧ q.2 1 = 0 ∧ p.2 2 = q.2 2 ∧ p.1 + 1 ≡ q.1 [MOD n]

/-- Such points go to the same point of the disc. -/
theorem AreOpposite.sectorPoint_eq {p q : Fin n × stdSimplex ℝ (Fin 3)} (h : AreOpposite p q) :
    sectorPoint n p = sectorPoint n q := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  by_cases hp : p.2 2 = 1
  · rw [sectorPoint_eq_zero_iff.2 hp, sectorPoint_eq_zero_iff.2 (h2 ▸ hp)]
  have h4 : p.2 1 = 1 - p.2 2 := by linarith [sum_coord p.2]
  rw [sectorPoint, sectorPoint, h4, div_self (sub_ne_zero.2 (Ne.symm hp)), h2, h1, zero_div,
    add_zero, ← Nat.cast_add_one, (turn_natCast_eq_turn_iff (Nat.zero_lt_of_lt p.1.2)).2 h3]

/-- **Two points of the triangles go to the same point of the disc** if both go to the centre, they
are equal or they lie at the same place on the two sides of a radius. -/
theorem sectorPoint_eq_iff {p q : Fin n × stdSimplex ℝ (Fin 3)} :
    sectorPoint n p = sectorPoint n q ↔
      p.2 2 = 1 ∧ q.2 2 = 1 ∨ p = q ∨ AreOpposite p q ∨ AreOpposite q p := by
  constructor
  · intro h
    have h2 : p.2 2 = q.2 2 := by
      have := congrArg norm h
      rw [norm_sectorPoint, norm_sectorPoint] at this
      linarith
    by_cases hp : p.2 2 = 1
    · exact .inl ⟨hp, h2 ▸ hp⟩
    right
    have hp' : 0 < 1 - p.2 2 := sub_pos.2 (lt_of_le_of_ne (stdSimplex.le_one p.2 2) hp)
    have hn := Nat.zero_lt_of_lt p.1.2
    rw [sectorPoint, sectorPoint, ← h2] at h
    obtain ⟨m, hm⟩ := (turn_eq_turn_iff hn).1 (smul_right_injective ℂ hp'.ne' h)
    have hx := sum_coord p.2
    have hy := sum_coord q.2
    have hx0 := stdSimplex.zero_le p.2
    have hy0 := stdSimplex.zero_le q.2
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = q.1 - p.1 + m * n := ⟨_, rfl⟩
    have hj' : p.2 1 = q.2 1 + j * (1 - p.2 2) := by
      rw [hj]
      push_cast
      field_simp at hm
      linear_combination hm
    have hj1 : j ≤ 1 := by
      by_contra! h1
      have : (2 : ℝ) ≤ j := by exact_mod_cast h1
      nlinarith [hx0 0, hy0 1]
    have hj2 : -1 ≤ j := by
      by_contra! h1
      have : (j : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt h1
      nlinarith [hx0 1, hy0 0]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = -1 := by omega
    · have h1 : p.2 1 = q.2 1 := by simpa using hj'
      have h3 : p.1 ≡ q.1 [MOD n] := modEq_iff_exists.2 ⟨m, by omega⟩
      exact .inl (Prod.ext (Fin.ext (h3.eq_of_lt_of_lt p.1.2 q.1.2))
        (simplex_ext (by linarith) h1))
    · have h1 : p.2 1 = q.2 1 + (1 - p.2 2) := by simpa using hj'
      exact .inr (.inl ⟨by linarith [hx0 0, hy0 1], by linarith [hx0 0, hy0 1], h2,
        modEq_iff_exists.2 ⟨m, by push_cast; omega⟩⟩)
    · have h1 : p.2 1 = q.2 1 - (1 - p.2 2) := by
        rw [hj']
        push_cast
        ring
      exact .inr (.inr ⟨by linarith [hx0 1, hy0 0], by linarith [hx0 1, hy0 0], h2.symm,
        modEq_iff_exists.2 ⟨-m, by push_cast; linarith⟩⟩)
  · rintro (⟨h, h'⟩ | rfl | h | h)
    · rw [sectorPoint_eq_zero_iff.2 h, sectorPoint_eq_zero_iff.2 h']
    · rfl
    · exact h.sectorPoint_eq
    · exact h.sectorPoint_eq.symm

end FurtherTheory.Polygon
