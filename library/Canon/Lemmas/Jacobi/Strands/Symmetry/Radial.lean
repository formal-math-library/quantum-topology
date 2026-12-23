/-
The holonomy of feet that move away from a point.
-/
import Canon.Lemmas.Jacobi.Strands.GroupLike
import Canon.Lemmas.Jacobi.Strands.Symmetry.Affine

/-!
# Radial motions

When the feet move by a homothety, and possibly all along with one more motion, every configuration
lies on a line of configurations with the same slopes, so every weight vanishes and the holonomy is
one.  In particular two lines only feel the angle at which one is seen from the other.

## Main results

* `Jacobi.Strands.holonomy_eq_one_of_radial`
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} {p v : Feet n} {col : Fin s → Fin n} {root : Fin s}
  {D : Diagram (Fin t) (Fin s)} {μ : ℝ} (hv : ∀ i j, v i j = μ * p i j)

/-- The homothety as a motion of a configuration. -/
def radialMotion (root : Fin s) (μ : ℝ) (x : Coord t s) : Coord t s :=
  μ • x + Pi.single (Sum.inr root) 1

include hv in
theorem linear_pointMap_radialMotion (x : Coord t s) (a : Fin t ⊕ Fin s) (i : Fin 3) :
    (pointMap p v col root a i).linear (radialMotion root μ x) =
      μ * pointMap p v col root a i x := by
  rcases a with a | l
  · simp [pointMap, coordinate, radialMotion]
  · rcases eq_or_ne l root with rfl | hl
    · fin_cases i <;> simp [pointMap, coordinate, height, radialMotion, hv] <;> ring
    · fin_cases i <;> simp [pointMap, coordinate, height, radialMotion, hl, hv] <;> ring

include hv in
theorem linear_edgeMap_radialMotion (x : Coord t s) (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    (edgeMap p v col root D h i).linear (radialMotion root μ x) =
      μ * edgeMap p v col root D h i x := by
  simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply, AffineMap.sub_linear,
    LinearMap.sub_apply, linear_pointMap_radialMotion hv, mul_sub]

include hv in
/-- The system of a radial motion is singular at the slopes of every regular configuration. -/
theorem det_matrix_radial {x : Coord t s} (hx : (system p v col root D).Regular x) :
    ((system p v col root D).matrix ((system p v col root D).slope x)).det = 0 := by
  set S := system p v col root D
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨radialMotion root μ x, fun h0 => ?_, funext fun i => ?_⟩
  · have hden := linear_edgeMap_radialMotion hv (D := D) (col := col) (root := root) x
      (tailOf D (Sum.inr root)) 2
    rw [h0, map_zero] at hden
    have hroot := congrFun h0 (Sum.inr root)
    simp only [radialMotion, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      Pi.zero_apply] at hroot
    have hμ : μ ≠ 0 := fun e => by simp [e] at hroot
    exact hx (Sum.inr root) ((mul_eq_zero.1 hden.symm).resolve_left hμ)
  · rw [S.matrix_mulVec, SlopeSystem.slope]
    change (edgeMap p v col root D (tailOf D i) _).linear (radialMotion root μ x) -
      _ * (edgeMap p v col root D (tailOf D i) 2).linear (radialMotion root μ x) = 0
    rw [linear_edgeMap_radialMotion hv, linear_edgeMap_radialMotion hv]
    change μ * S.num i x - S.num i x / S.den i x * (μ * S.den i x) = 0
    field_simp [hx i]
    ring

include hv in
theorem admissibleSlopes_radial : admissibleSlopes p v col root D univ = ∅ :=
  eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨hdet, hx, -⟩ := hu
    refine hdet ?_
    rw [← (system p v col root D).slope_solve hdet hx]
    exact det_matrix_radial hv hx

omit hv in
/-- **A homothety with a common motion has trivial holonomy.** -/
theorem holonomy_eq_one_of_radial {w : Fin 2 → ℝ} (hw : ∀ i j, v i j = μ * p i j + w j) (a b : ℝ) :
    holonomy p v a b = 1 := by
  set v' : Feet n := fun i j => μ * p i j
  have hm : IsAffineMove p v p v' 1 1 0 0 (-w) := by
    constructor <;> simp [v', hw]
  have e := hm.holonomy_eq a b
  simp only [zero_add, one_mul] at e
  rw [e]
  refine GradedCompletion.ext fun d => ?_
  rw [component_holonomy]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [holonomyTerm_zero, GradedCompletion.component_zero_one]
  rw [GradedCompletion.component_one, if_neg hd.ne', holonomyTerm]
  refine Finset.sum_eq_zero fun L hL => ?_
  rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hL
  match L with
  | [] => simp at hL; omega
  | P :: M =>
    rw [iterated, show pieceDensity p v' P = 0 by
      rw [pieceDensity, admissibleSlopes_radial (μ := μ) fun i j => rfl, indicator_empty]; rfl]
    simp

end Jacobi.Strands

end
