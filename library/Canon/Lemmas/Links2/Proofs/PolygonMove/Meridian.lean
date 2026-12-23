/-
Meridian circles of polygonal knots.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.MeridianTurn
import Canon.Published2.PolygonMeridian

/-!
# Meridian circles of polygonal knots

The proof on tower maps takes a small circle about the middle of the first edge of a closed polygon,
by turning a unit vector across the edge.  These curves are the official meridian circles at this
edge.

## Main results

* `Published2.Links.PolygonMove.isMeridian_iff`
-/

open LowDimensionalTopology.Tower Reidemeister
open Knot (cross)
open scoped RealInnerProductSpace

namespace Published2.Links.PolygonMove

/-- The triple cross product of a vector with the one across it and another. -/
theorem cross_cross_left (x y : EuclideanSpace ℝ (Fin 3)) :
    cross x (cross y x) = ⟪x, x⟫ • y - ⟪x, y⟫ • x := by
  rw [Knot.inner_eq_three, Knot.inner_eq_three]
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The same product with the other brackets. -/
theorem cross_cross_right (x y : EuclideanSpace ℝ (Fin 3)) :
    cross (cross x y) x = ⟪x, x⟫ • y - ⟪x, y⟫ • x := by
  rw [Knot.inner_eq_three, Knot.inner_eq_three]
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The cross product of two orthogonal unit vectors is a unit vector. -/
theorem norm_cross {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫ = 0) : ‖cross x y‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    Knot.inner_cross_cross, hxy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy]
  norm_num

/-- **Meridian circles.**  The official meridian circles of radius `r` at the first edge of a closed
polygon are the circles of the proof, for all unit vectors across the edge. -/
theorem isMeridian_iff {k m : ℕ} [NeZero m] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {i : Fin k} (h : v (i, 0) ≠ v (i, 1)) {r : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)} :
    PolygonMeridian.IsMeridian ⟨fun j => v (i, ZMod.finEquiv m j)⟩ 0 r c ↔
      ∃ b : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3),
        ‖b (i, 0)‖ = 1 ∧ ⟪v (i, 1) - v (i, 0), b (i, 0)⟫ = 0 ∧ c = meridian v b i r := by
  have h1 : ZMod.finEquiv m (finRotate m 0) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    rw [finRotate_apply, zero_add, map_one]
  have hpos : 0 < ‖v (i, 1) - v (i, 0)‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  have hc (b : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : meridian v b i r t =
      midpoint ℝ (v (i, 0)) (v (i, 1)) + r • Tube.turn
        (‖v (i, 1) - v (i, 0)‖⁻¹ • (v (i, 1) - v (i, 0))) (b (i, 0)) t := by
    have h2 := polyCurve_intCast_add v i 0 (s := 1 / 2) (by norm_num)
    rw [edgePoint_eq_add, Int.cast_zero, zero_add, Int.cast_zero, cyclicNext, zero_add] at h2
    rw [meridian, edgeVec, cyclicNext, zero_add, h2, midpoint_eq_smul_add, invOf_eq_inv]
    congr 1
    module
  simp only [PolygonMeridian.IsMeridian, h1, map_zero, ← Knot.cross_eq_crossProduct]
  constructor
  · rintro ⟨u, w, huw, ⟨l, hl, he⟩, hcu⟩
    have hu : ‖u‖ = 1 := huw.1 0
    have hw : ‖w‖ = 1 := huw.1 1
    have huw : ⟪u, w⟫ = 0 := huw.2 Fin.zero_ne_one
    refine ⟨fun _ => u, hu, ?_, funext fun t => ?_⟩
    · rw [he, real_inner_smul_left, Knot.inner_cross_left, mul_zero]
    · rw [hcu, hc, he, norm_smul, norm_cross hu hw huw, mul_one, Real.norm_of_nonneg hl.le,
        inv_smul_smul₀ hl.ne', Tube.turn, cross_cross_right, huw, real_inner_self_eq_norm_sq, hu]
      simp
  · rintro ⟨b, hb, hvb, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = ‖v (i, 1) - v (i, 0)‖⁻¹ • (v (i, 1) - v (i, 0)) := ⟨_, rfl⟩
    have hdn : ‖d‖ = 1 := by rw [hd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hdb : ⟪d, b (i, 0)⟫ = 0 := by rw [hd, real_inner_smul_left, hvb, mul_zero]
    refine ⟨b (i, 0), cross d (b (i, 0)), ?_, ⟨_, hpos, ?_⟩, fun t => ?_⟩
    · refine ⟨fun j => ?_, fun j l hjl => ?_⟩
      · fin_cases j
        exacts [hb, norm_cross hdn hb hdb]
      · fin_cases j <;> fin_cases l
        exacts [(hjl rfl).elim, Tube.inner_cross_right d _, Knot.inner_cross_right d _,
          (hjl rfl).elim]
    · rw [cross_cross_left, real_inner_comm d, hdb, real_inner_self_eq_norm_sq, hb, hd]
      simp [hpos.ne']
    · rw [hc, ← hd]
      rfl

end Published2.Links.PolygonMove
