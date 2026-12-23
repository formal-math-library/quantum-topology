/-
Edges of polygons near the ends of arcs, and estimates where a polygon crosses a circle.
-/
import Canon.Lemmas.FloerLinks.MoveStep.NodalArcs
import Canon.Lemmas.FloerLinks.Picture.Drawable

/-!
# Edges at the rim

If the ends of the arcs are nodes, each edge of a polygon lies along an arc or meets the open arcs
nowhere.  Near an end at which a curve crosses the circle transversally, any point with the first
order behaviour of the curve is on the side of the curve, at a distance from the circle comparable
with the elapsed time.

## Main results

* `FloerLinks.MoveStep.edge_subset_arc`: an edge with a point in an open arc lies on the arc.
* `FloerLinks.MoveStep.rim_estimate`: the distance from the circle near an end.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

open Diagram (polygonAngle polygonLoop)
open Diagram.PlaneDiagram (OnArc InArc)

namespace FloerLinks.MoveStep

variable {n N : ℕ}

/-- A node moved by periods is the node moved by whole turns. -/
theorem polygonAngle_add_turns (N : ℕ) (z w : ℤ) :
    polygonAngle N (z : ℝ) + w * (2 * Real.pi) =
      polygonAngle N ((z + w * ((N : ℤ) + 1) : ℤ) : ℝ) := by
  push_cast
  rw [Diagram.polygonAngle_add_int_mul]

/-- If both ends of an arc are nodes, an edge with a point in the open arc lies on the closed arc,
its inner points in the open one. -/
theorem edge_subset_arc {i j : Fin n} {α β : ℝ} {zα zβ : ℤ} (hα : polygonAngle N zα = α)
    (hβ : polygonAngle N zβ = β) {z : ℤ} {θ : ℝ}
    (hθ : θ ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ))) (h : InArc i α β j θ) :
    (∀ x ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)), OnArc i α β j x) ∧
      ∀ x ∈ Ioo (polygonAngle N z) (polygonAngle N (z + 1 : ℤ)), InArc i α β j x := by
  obtain ⟨hj, w, hw1, hw2⟩ := h
  have hm := (Diagram.polygonAngle_strictMono N)
  set z' := z + w * ((N : ℤ) + 1)
  have e0 : polygonAngle N z + w * (2 * Real.pi) = polygonAngle N z' := polygonAngle_add_turns N z w
  have e1 : polygonAngle N (z + 1 : ℤ) + w * (2 * Real.pi) = polygonAngle N (z' + 1 : ℤ) := by
    rw [polygonAngle_add_turns]
    congr 2
    ring
  have l1 : zα ≤ z' := by
    have : (zα : ℝ) < ((z' + 1 : ℤ) : ℝ) := hm.lt_iff_lt.1 (by rw [← e1, hα]; linarith [hθ.2])
    exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
  have l2 : z' + 1 ≤ zβ := by
    have : (z' : ℝ) < (zβ : ℝ) := hm.lt_iff_lt.1 (by rw [← e0, hβ]; linarith [hθ.1])
    exact Int.add_one_le_iff.2 (by exact_mod_cast this)
  have b1 : α ≤ polygonAngle N z + w * (2 * Real.pi) := by
    rw [e0, ← hα]
    exact hm.monotone (by exact_mod_cast l1)
  have b2 : polygonAngle N (z + 1 : ℤ) + w * (2 * Real.pi) ≤ β := by
    rw [e1, ← hβ]
    exact hm.monotone (by exact_mod_cast l2)
  exact ⟨fun x hx => ⟨hj, w, by linarith [hx.1], by linarith [hx.2]⟩,
    fun x hx => ⟨hj, w, by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- The shadow of a polygon is affine along its edges. -/
theorem polygonShadows_edge (v : Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) (i : Fin n)
    (z : ℤ) {θ : ℝ} (hθ : θ ∈ Icc (polygonAngle N z) (polygonAngle N (z + 1 : ℤ))) :
    Picture.polygonShadows v i θ =
      AffineMap.lineMap (Picture.polygonShadows v i (polygonAngle N z))
        (Picture.polygonShadows v i (polygonAngle N (z + 1 : ℤ)))
        (θ * ((N : ℝ) + 1) / (2 * Real.pi) - z) := by
  have hx : (z : ℝ) ≤ θ * ((N : ℝ) + 1) / (2 * Real.pi) ∧
      θ * ((N : ℝ) + 1) / (2 * Real.pi) ≤ (z : ℝ) + 1 := by
    constructor
    · rw [← (Diagram.polygonAngle_strictMono N).le_iff_le, Diagram.polygonAngle_mul_div]
      exact hθ.1
    · rw [← (Diagram.polygonAngle_strictMono N).le_iff_le, Diagram.polygonAngle_mul_div]
      simpa using hθ.2
  have h0 : polygonLoop (v i) (polygonAngle N z) = v i (Diagram.polygonEdgeAt N z) := by
    rw [Diagram.polygonLoop_polygonAngle,
      Diagram.polygonRun_of_floor_le _ (z : ℝ) (by simp) (by simp), Int.floor_intCast, sub_self,
      AffineMap.lineMap_apply_zero]
  have h1 : polygonLoop (v i) (polygonAngle N (z + 1 : ℤ)) =
      v i (Diagram.polygonEdgeAt N z + 1) := by
    push_cast
    rw [Diagram.polygonLoop_polygonAngle,
      Diagram.polygonRun_of_floor_le _ (z : ℝ) (by simp) (by simp), Int.floor_intCast,
      add_sub_cancel_left, AffineMap.lineMap_apply_one]
  have hθ' : polygonLoop (v i) θ = AffineMap.lineMap (v i (Diagram.polygonEdgeAt N z))
      (v i (Diagram.polygonEdgeAt N z + 1)) (θ * ((N : ℝ) + 1) / (2 * Real.pi) - z) := by
    rw [polygonLoop, Diagram.polygonRun_of_floor_le _ (z : ℝ) (by simpa using hx.1)
      (by simpa using hx.2), Int.floor_intCast]
  simp only [Picture.polygonShadows, Picture.shadowCurves, h0, h1, hθ', ← Diagram.vertProjL_apply,
    AffineMap.lineMap_apply_module, map_add, map_smul]

/-- Near a transversal meeting with the circle, a point with the first order behaviour of a curve
is off the circle by a multiple of the elapsed time, on the side given by the velocity. -/
theorem rim_estimate {X P c w : EuclideanSpace ℝ (Fin 2)} {r a₀ ε W t : ℝ} (hr : 0 < r)
    (ha : 0 < a₀) (hon : dist X c = r) (hW : ‖w‖ ≤ W)
    (hw : a₀ * r ≤ |⟪X - c, w⟫|) (hP : ‖P - X - t • w‖ ≤ ε * |t|) (hεa : ε ≤ a₀ / 4)
    (ht : (W + ε) ^ 2 * |t| ≤ r * a₀ / 2) (ht' : a₀ * |t| ≤ 2 * r) :
    (0 < t * ⟪X - c, w⟫ → r + a₀ / 2 * |t| ≤ dist P c) ∧
      (t * ⟪X - c, w⟫ < 0 → dist P c ≤ r - a₀ / 2 * |t|) := by
  set v := P - X
  rw [dist_eq_norm] at hon
  have hexp : ‖P - c‖ ^ 2 = r ^ 2 + 2 * ⟪X - c, v⟫ + ‖v‖ ^ 2 := by
    rw [show P - c = X - c + v by simp [v], norm_add_sq_real, hon]
  have hlin : |⟪X - c, v⟫ - t * ⟪X - c, w⟫| ≤ r * (ε * |t|) := by
    rw [← real_inner_smul_right, ← inner_sub_right, ← hon]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
  have habs : a₀ * r * |t| ≤ |t * ⟪X - c, w⟫| := by
    rw [abs_mul, mul_comm |t|]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg t)
  have hv : ‖v‖ ≤ (W + ε) * |t| := by
    have h1 := norm_le_insert' v (t • w)
    rw [norm_smul, Real.norm_eq_abs] at h1
    nlinarith [mul_le_mul_of_nonneg_left hW (abs_nonneg t)]
  have hv2 : ‖v‖ ^ 2 ≤ r * a₀ / 2 * |t| := by
    refine (pow_le_pow_left₀ (norm_nonneg v) hv 2).trans ?_
    calc ((W + ε) * |t|) ^ 2 = ((W + ε) ^ 2 * |t|) * |t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  have hεt : r * (ε * |t|) ≤ r * (a₀ / 4 * |t|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hεa (abs_nonneg t)) hr.le
  constructor
  · intro hs
    rw [abs_of_pos hs] at habs
    rw [dist_eq_norm]
    by_contra hlt
    have h1 := pow_lt_pow_left₀ (not_le.1 hlt) (norm_nonneg _) two_ne_zero
    have h2 : (a₀ / 2 * |t|) ^ 2 ≤ r * (a₀ / 2 * |t|) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [(abs_le.1 hlin).1, sq_nonneg ‖v‖, mul_nonneg (mul_nonneg hr.le ha.le) (abs_nonneg t)]
  · intro hs
    rw [abs_of_neg hs] at habs
    rw [dist_eq_norm]
    by_contra hlt
    have h0 : 0 ≤ r - a₀ / 2 * |t| := by linarith
    have h1 := pow_lt_pow_left₀ (not_le.1 hlt) h0 two_ne_zero
    nlinarith [(abs_le.1 hlin).2, sq_nonneg (a₀ / 2 * |t|)]

end FloerLinks.MoveStep

end
