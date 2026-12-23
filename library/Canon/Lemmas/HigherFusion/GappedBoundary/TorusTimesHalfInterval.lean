import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.Lemmas.CobordismProgram.Fold.Frame
import Canon.Lemmas.CobordismProgram.Fold.Graph
import Canon.Lemmas.HigherFusion.GappedBoundary.LevelBordism
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.FreeBoundary

/-!
# A closed surface and its product with a half-interval

The product of two circles of radius `1/8`, the first in the plane of the height `x_0` and the
direction `t_0`, the second in that of `x_1` and `t_1`, is a closed surface strictly between the
intervals `[0, 1/4] ≤ [3/4, 1]` of the two directions.  The unit tangents of the circles, up to
length, frame it.  Its product with a half-interval in a third direction is the part
`x_0 = t_2 - 1/2 ≥ 0` over it, the new vector last.

## Main results

* `HigherFusion.TorusTimesHalfInterval.torus`, `HigherFusion.TorusTimesHalfInterval.halfTorus`:
  the two bordisms.
* `HigherFusion.TorusTimesHalfInterval.isClosedCell_torus`: the torus is a closed surface.
* `HigherFusion.TorusTimesHalfInterval.isTimesHalfInterval_halfTorus`: the product with a
  half-interval.
-/

namespace HigherFusion.TorusTimesHalfInterval

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram CobordismProgram.Fold
open scoped ContDiff

noncomputable section

/-- The multi-index `(1, 1)` of a closed surface. -/
abbrev torusLevel : Fin 2 → SimplexCategory := loopIndex 2 (zeroIndex 0)

/-- The multi-index `(1, 1, 1)` of its product with a half-interval. -/
abbrev halfTorusLevel : Fin 3 → SimplexCategory := loopIndex 3 (zeroIndex 0)

/-- The intervals of the torus. -/
def torusIntervals : ∀ i : Fin 2, IntSimplex (torusLevel i).len 0
  | ⟨0, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨1, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-- The intervals of the product with a half-interval. -/
def halfTorusIntervals : ∀ i : Fin 3, IntSimplex (halfTorusLevel i).len 0
  | ⟨0, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨1, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨2, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-- The left side of the equation of a circle of radius `1/8` about `(0, 1/2)`. -/
def circleEquation (x t : ℝ) : ℝ := x ^ 2 + (t - 1 / 2) ^ 2 - 1 / 64

/-- The two equations of the torus. -/
def torusEquation (u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![circleEquation (u.1 0) (u.2 0), circleEquation (u.1 1) (u.2 1)]

/-- The three equations of the product with a line, the height `x_0` that of `t_2` less `1/2`. -/
def halfTorusEquation (u : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  ![circleEquation (u.1 1) (u.2 0), circleEquation (u.1 2) (u.2 1), u.1 0 - (u.2 2 - 1 / 2)]

/-- The derivative of the equation of a circle along a line. -/
theorem hasDerivAt_circleEquation (x t a b : ℝ) :
    HasDerivAt (fun s : ℝ => circleEquation (x + s * a) (t + s * b))
      (2 * x * a + 2 * (t - 1 / 2) * b) 0 := by
  have hx : HasDerivAt (fun s : ℝ => x + s * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x
  have ht : HasDerivAt (fun s : ℝ => t + s * b - 1 / 2) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add t).sub_const (1 / 2)
  exact (((hx.pow 2).add (ht.pow 2)).sub_const (1 / 64)).congr_deriv (by norm_num)

/-- The equations of the torus are smooth. -/
theorem contDiff_torusEquation : ContDiff ℝ ∞ torusEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [torusEquation, circleEquation] <;> fun_prop

/-- The equations of the product are smooth. -/
theorem contDiff_halfTorusEquation : ContDiff ℝ ∞ halfTorusEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [halfTorusEquation, circleEquation] <;> fun_prop

/-- The derivative of the equations of the torus. -/
theorem fderiv_torusEquation (x u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ torusEquation x u = ![2 * x.1 0 * u.1 0 + 2 * (x.2 0 - 1 / 2) * u.2 0,
      2 * x.1 1 * u.1 1 + 2 * (x.2 1 - 1 / 2) * u.2 1] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_torusEquation.differentiable (by simp) x) fun i => ?_
  fin_cases i
  · exact hasDerivAt_circleEquation _ _ _ _
  · exact hasDerivAt_circleEquation _ _ _ _

/-- The derivative of the equations of the product. -/
theorem fderiv_halfTorusEquation (x u : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ halfTorusEquation x u = ![2 * x.1 1 * u.1 1 + 2 * (x.2 0 - 1 / 2) * u.2 0,
      2 * x.1 2 * u.1 2 + 2 * (x.2 1 - 1 / 2) * u.2 1, u.1 0 - u.2 2] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_halfTorusEquation.differentiable (by simp) x) fun i => ?_
  fin_cases i
  · exact hasDerivAt_circleEquation _ _ _ _
  · exact hasDerivAt_circleEquation _ _ _ _
  · show HasDerivAt (fun s : ℝ => x.1 0 + s * u.1 0 - (x.2 2 + s * u.2 2 - 1 / 2))
      (u.1 0 - u.2 2) 0
    have h : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    exact (h _ _).sub ((h _ _).sub_const (1 / 2))

/-- A point of a circle lies between `3/8` and `5/8` in the direction and has height at most
`1/8`. -/
theorem bounds_of_circleEquation {x t : ℝ} (h : circleEquation x t = 0) :
    |x| ≤ 1 / 8 ∧ 1 / 4 < t ∧ t < 3 / 4 := by
  have h' : x ^ 2 + (t - 1 / 2) ^ 2 - 1 / 64 = 0 := h
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg (t - 1 / 2)]

/-- The box of the torus. -/
theorem mem_box_torus {q : (Fin 2 → ℝ) × ExtSimplex 0} :
    q ∈ boxFamily torusIntervals ↔ (0 < q.1 0 ∧ q.1 0 < 1) ∧ 0 < q.1 1 ∧ q.1 1 < 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun h i => by
    fin_cases i
    exacts [h.1, h.2]⟩

/-- The box of the product. -/
theorem mem_box_halfTorus {q : (Fin 3 → ℝ) × ExtSimplex 0} :
    q ∈ boxFamily halfTorusIntervals ↔
      (0 < q.1 0 ∧ q.1 0 < 1) ∧ (0 < q.1 1 ∧ q.1 1 < 1) ∧ 0 < q.1 2 ∧ q.1 2 < 1 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]⟩

/-- The torus meets no interval. -/
theorem bounds_of_mem_torus {x : Total 2 2 0}
    (hx : x ∈ LevelBordism.carrier torusIntervals torusEquation) :
    (|x.1 0| ≤ 1 / 8 ∧ 1 / 4 < x.2.1 0 ∧ x.2.1 0 < 3 / 4) ∧
      |x.1 1| ≤ 1 / 8 ∧ 1 / 4 < x.2.1 1 ∧ x.2.1 1 < 3 / 4 :=
  ⟨bounds_of_circleEquation (congrFun hx.1 0), bounds_of_circleEquation (congrFun hx.1 1)⟩

/-- The product meets no interval of the first two directions. -/
theorem bounds_of_mem_halfTorus {x : Total 3 3 0}
    (hx : x ∈ LevelBordism.carrier halfTorusIntervals halfTorusEquation) :
    (|x.1 1| ≤ 1 / 8 ∧ 1 / 4 < x.2.1 0 ∧ x.2.1 0 < 3 / 4) ∧
      (|x.1 2| ≤ 1 / 8 ∧ 1 / 4 < x.2.1 1 ∧ x.2.1 1 < 3 / 4) ∧
        x.1 0 = x.2.1 2 - 1 / 2 :=
  ⟨bounds_of_circleEquation (congrFun hx.1 0), bounds_of_circleEquation (congrFun hx.1 1),
    sub_eq_zero.1 (congrFun hx.1 2)⟩

/-- A point of a circle takes every value under the derivative of the equation. -/
theorem exists_circle_preimage {x t : ℝ} (h : circleEquation x t = 0) (y : ℝ) :
    2 * x * (32 * y * x) + 2 * (t - 1 / 2) * (32 * y * (t - 1 / 2)) = y := by
  have h' : x ^ 2 + (t - 1 / 2) ^ 2 - 1 / 64 = 0 := h
  linear_combination 64 * y * h'

/-- The torus is a bordism. -/
theorem isCut_torus : LevelBordism.IsCut torusIntervals torusEquation where
  contDiff := contDiff_torusEquation
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
    rintro v ⟨x, hx, rfl⟩
    obtain ⟨⟨h0, -⟩, h1, -⟩ := bounds_of_mem_torus hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    exacts [h0.trans (by norm_num), h1.trans (by norm_num)]
  regular x hx y := by
    refine ⟨(![32 * y 0 * x.1 0, 32 * y 1 * x.1 1],
      ![32 * y 0 * (x.2.1 0 - 1 / 2), 32 * y 1 * (x.2.1 1 - 1 / 2)]), ?_⟩
    rw [fderiv_torusEquation]
    funext i
    fin_cases i
    exacts [exists_circle_preimage (congrFun hx.1 0) _, exists_circle_preimage (congrFun hx.1 1) _]
  cut i j x hx h1 h2 := by
    obtain ⟨⟨-, a0, b0⟩, -, a1, b1⟩ := bounds_of_mem_torus hx
    exfalso
    fin_cases i
    · fin_cases j
      · exact absurd (show x.2.1 0 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ x.2.1 0 from h1) (by linarith)
    · fin_cases j
      · exact absurd (show x.2.1 1 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ x.2.1 1 from h1) (by linarith)

/-- The product of the torus with a line is a bordism. -/
theorem isCut_halfTorus : LevelBordism.IsCut halfTorusIntervals halfTorusEquation where
  contDiff := contDiff_halfTorusEquation
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset ?_
    rintro v ⟨x, hx, rfl⟩
    obtain ⟨⟨h0, -⟩, ⟨h1, -⟩, h2⟩ := bounds_of_mem_halfTorus hx
    obtain ⟨-, -, ha, hb⟩ := mem_box_halfTorus.1 hx.2
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · show |x.1 0| ≤ 1
      rw [h2, abs_le]
      constructor <;> linarith
    · exact h0.trans (by norm_num)
    · exact h1.trans (by norm_num)
  regular x hx y := by
    refine ⟨(![y 2, 32 * y 0 * x.1 1, 32 * y 1 * x.1 2],
      ![32 * y 0 * (x.2.1 0 - 1 / 2), 32 * y 1 * (x.2.1 1 - 1 / 2), 0]), ?_⟩
    rw [fderiv_halfTorusEquation]
    funext i
    fin_cases i
    · exact exists_circle_preimage (congrFun hx.1 0) _
    · exact exists_circle_preimage (congrFun hx.1 1) _
    · simp
  cut i j x hx h1 h2 w := by
    obtain ⟨⟨-, a0, b0⟩, ⟨-, a1, b1⟩, -⟩ := bounds_of_mem_halfTorus hx
    fin_cases i
    · exfalso
      fin_cases j
      · exact absurd (show x.2.1 0 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ x.2.1 0 from h1) (by linarith)
    · exfalso
      fin_cases j
      · exact absurd (show x.2.1 1 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ x.2.1 1 from h1) (by linarith)
    · refine ⟨(![w 2, 0, 0], ![0, 0, w 2]), ?_, fun m hm => ?_⟩
      · rw [fderiv_halfTorusEquation]
        funext a
        fin_cases a <;> simp
      · fin_cases m
        · exact absurd hm (by decide)
        · exact absurd hm (by decide)
        · rfl

/-- The frame of the torus: the tangents of the two circles. -/
def torusFrame (x : Total 2 2 0) : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  ![(![1 / 2 - x.2.1 0, 0], ![x.1 0, 0]), (![0, 1 / 2 - x.2.1 1], ![0, x.1 1])]

/-- The frame of the product: that of the torus, then the new direction. -/
def halfTorusFrame (x : Total 3 3 0) : Fin 3 → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  ![(![0, 1 / 2 - x.2.1 0, 0], ![x.1 1, 0, 0]), (![0, 0, 1 / 2 - x.2.1 1], ![0, x.1 2, 0]),
    (![1, 0, 0], ![0, 0, 1])]

/-- The combinations of the frame of the torus. -/
theorem sum_torusFrame (x : Total 2 2 0) (a : Fin 2 → ℝ) :
    ∑ i, a i • torusFrame x i =
      (![a 0 * (1 / 2 - x.2.1 0), a 1 * (1 / 2 - x.2.1 1)], ![a 0 * x.1 0, a 1 * x.1 1]) := by
  rw [Fin.sum_univ_two]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    fin_cases i <;> simp [torusFrame]

/-- The combinations of the frame of the product. -/
theorem sum_halfTorusFrame (x : Total 3 3 0) (a : Fin 3 → ℝ) :
    ∑ i, a i • halfTorusFrame x i =
      (![a 2, a 0 * (1 / 2 - x.2.1 0), a 1 * (1 / 2 - x.2.1 1)],
        ![a 0 * x.1 1, a 1 * x.1 2, a 2]) := by
  rw [Fin.sum_univ_three]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    fin_cases i <;> simp [halfTorusFrame]

/-- A multiple of the tangent of a circle vanishes only for the factor zero. -/
theorem eq_zero_of_tangent {x t a : ℝ} (h : circleEquation x t = 0) (h1 : a * (1 / 2 - t) = 0)
    (h2 : a * x = 0) : a = 0 := by
  have h' : x ^ 2 + (t - 1 / 2) ^ 2 - 1 / 64 = 0 := h
  linear_combination (-64 * a) * h' + 64 * x * h2 + 64 * (1 / 2 - t) * h1

/-- The torus with its frame, and its graph. -/
theorem exists_strSimplex_torus :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
        2 2 2 (fun i => (torusLevel i).len) 0,
      σ.I = torusIntervals ∧ ∀ z, z ∈ σ.graphInf ↔
        ∃ x ∈ LevelBordism.carrier torusIntervals torusEquation, z.1.1 = x.toInf ∧
          z.1.2 = extendZeroProd 2 2
            (∑ i, (show EuclideanSpace ℝ (Fin 2) from z.2.2) i • torusFrame x i) := by
  have hL : Continuous fun x : (LevelBordism.simplex (n := 2) torusIntervals torusEquation
      isCut_torus rfl).M => torusFrame x.1 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;>
      refine Continuous.prodMk (continuous_pi fun m => ?_) (continuous_pi fun m => ?_) <;>
        fin_cases m <;> simp <;> unfold HigherBord.Total at * <;> fun_prop
  have hmem : ∀ (x : LevelBordism.carrier torusIntervals torusEquation) (i : Fin 2),
      torusFrame x.1 i ∈ verticalSpace (LevelBordism.carrier torusIntervals torusEquation) x.1 :=
      fun x i => by
    refine (LevelBordism.mem_verticalSpace isCut_torus x.2 _).2 ?_
    rw [fderiv_torusEquation]
    funext m
    fin_cases i <;> fin_cases m <;> simp [torusFrame] <;> ring
  have hli : ∀ x : LevelBordism.carrier torusIntervals torusEquation,
      LinearIndependent ℝ (torusFrame x.1) :=
      fun x => by
    refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    rw [sum_torusFrame] at ha
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    intro i
    fin_cases i
    exacts [eq_zero_of_tangent (congrFun x.2.1 0) (congrFun h1 0) (congrFun h2 0),
      eq_zero_of_tangent (congrFun x.2.1 1) (congrFun h1 1) (congrFun h2 1)]
  obtain ⟨σ, hσ, hG⟩ := exists_strSimplex_frame _ _ hL hmem hli
  refine ⟨σ, by rw [hσ]; rfl, fun z => ?_⟩
  rw [hG]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x.1, x.2, h1, h2⟩, fun ⟨x, hx, h1, h2⟩ => ⟨⟨x, hx⟩, h1, h2⟩⟩

/-- The product with a line with its frame, and its graph. -/
theorem exists_strSimplex_halfTorus :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
        3 3 3 (fun i => (halfTorusLevel i).len) 0,
      σ.I = halfTorusIntervals ∧ ∀ z, z ∈ σ.graphInf ↔
        ∃ x ∈ LevelBordism.carrier halfTorusIntervals halfTorusEquation, z.1.1 = x.toInf ∧
          z.1.2 = extendZeroProd 3 3
            (∑ i, (show EuclideanSpace ℝ (Fin 3) from z.2.2) i • halfTorusFrame x i) := by
  have hL : Continuous fun x : (LevelBordism.simplex (n := 3) halfTorusIntervals halfTorusEquation
      isCut_halfTorus rfl).M => halfTorusFrame x.1 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;>
      refine Continuous.prodMk (continuous_pi fun m => ?_) (continuous_pi fun m => ?_) <;>
        fin_cases m <;> simp <;> unfold HigherBord.Total at * <;> fun_prop
  have hmem : ∀ (x : LevelBordism.carrier halfTorusIntervals halfTorusEquation) (i : Fin 3),
      halfTorusFrame x.1 i ∈ verticalSpace (LevelBordism.carrier halfTorusIntervals halfTorusEquation) x.1 :=
      fun x i => by
    refine (LevelBordism.mem_verticalSpace isCut_halfTorus x.2 _).2 ?_
    rw [fderiv_halfTorusEquation]
    funext m
    fin_cases i <;> fin_cases m <;> simp [halfTorusFrame] <;> ring
  have hli : ∀ x : LevelBordism.carrier halfTorusIntervals halfTorusEquation,
      LinearIndependent ℝ (halfTorusFrame x.1) :=
      fun x => by
    refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    rw [sum_halfTorusFrame] at ha
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    intro i
    fin_cases i
    exacts [eq_zero_of_tangent (congrFun x.2.1 0) (congrFun h1 1) (congrFun h2 0),
      eq_zero_of_tangent (congrFun x.2.1 1) (congrFun h1 2) (congrFun h2 1), congrFun h1 0]
  obtain ⟨σ, hσ, hG⟩ := exists_strSimplex_frame _ _ hL hmem hli
  refine ⟨σ, by rw [hσ]; rfl, fun z => ?_⟩
  rw [hG]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x.1, x.2, h1, h2⟩, fun ⟨x, hx, h1, h2⟩ => ⟨⟨x, hx⟩, h1, h2⟩⟩

/-- The graph of the torus. -/
def torusGraph : Set (GraphInf (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0) :=
  {z | ∃ x ∈ LevelBordism.carrier torusIntervals torusEquation, z.1.1 = x.toInf ∧
    z.1.2 = extendZeroProd 2 2
      (∑ i, (show EuclideanSpace ℝ (Fin 2) from z.2.2) i • torusFrame x i)}

/-- The graph of the product with a line. -/
def halfTorusGraph : Set (FrGraph 2 (2 + 1) 0) :=
  {z | ∃ x ∈ LevelBordism.carrier halfTorusIntervals halfTorusEquation, z.1.1 = x.toInf ∧
    z.1.2 = extendZeroProd 3 3
      (∑ i, (show EuclideanSpace ℝ (Fin 3) from z.2.2) i • halfTorusFrame x i)}

/-- The torus, a vertex of the level `(1, 1)` of the framed bordisms of dimension two. -/
def torus : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op torusLevel)) _⦋0⦌ :=
  ⟨(torusIntervals, fun _ => torusGraph),
    ⟨2, fun _ => by
      obtain ⟨σ, hI, hG⟩ := exists_strSimplex_torus
      exact ⟨σ, hI, Set.ext hG⟩⟩,
    Subsingleton.pairwise⟩

/-- The product meets the hyperplane only in the middle of the new direction. -/
theorem eq_half_of_wall {z : FrGraph 2 (2 + 1) 0} (hz : z ∈ halfTorusGraph)
    (h0 : z.1.1.1 0 = 0) :
    (1 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 3 / 4) ∧ (1 / 4 < z.1.1.2.1 1 ∧ z.1.1.2.1 1 < 3 / 4) ∧
      z.1.1.2.1 2 = 1 / 2 := by
  obtain ⟨x, hx, hp, -⟩ := hz
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, h3⟩ := bounds_of_mem_halfTorus hx
  have e0 : z.1.1.1 0 = x.1 0 :=
    (congrArg (fun y : TotalInf 3 0 => y.1 0) hp).trans (by simp [Total.toInf, extendZero])
  have et : z.1.1.2.1 = x.2.1 := congrArg (fun y : TotalInf 3 0 => y.2.1) hp
  rw [et]
  refine ⟨h1, h2, ?_⟩
  linarith [e0.symm.trans h0]

/-- The product crosses the hyperplane transversally, also inside the cuts, with the new vector
pointing inward. -/
theorem isTransverse_halfTorusGraph :
    GraphInf.IsTransverse halfTorusIntervals halfTorusGraph ∧
      GraphInf.IsInwardFramed halfTorusGraph := by
  refine ⟨⟨fun z hz _ => ?_, fun i j z hz h0 h1 h2 => ?_⟩, fun z hz h0 => ?_⟩
  · obtain ⟨x, hx, hp, -⟩ := hz
    refine ⟨((z.1.1, extendZeroProd 3 3 (![1, 0, 0], ![0, 0, 1])),
      ⟨PUnit.unit, EuclideanSpace.single 2 1⟩), ⟨x, hx, hp, ?_⟩, rfl, ?_⟩
    · show extendZeroProd 3 3 _ = extendZeroProd 3 3 _
      refine congrArg (extendZeroProd 3 3) ?_
      rw [sum_halfTorusFrame]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp
    · simp [extendZeroProd, extendZero]
  · exfalso
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, e2⟩ := eq_half_of_wall hz h0
    fin_cases i
    · fin_cases j
      · exact absurd (show z.1.1.2.1 0 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ z.1.1.2.1 0 from h1) (by linarith)
    · fin_cases j
      · exact absurd (show z.1.1.2.1 1 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ z.1.1.2.1 1 from h1) (by linarith)
    · fin_cases j
      · exact absurd (show z.1.1.2.1 2 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ z.1.1.2.1 2 from h1) (by linarith)
  · obtain ⟨x, -, -, hv⟩ := hz
    rw [sum_halfTorusFrame] at hv
    refine congrArg _ ?_
    rw [congrArg Prod.fst hv]
    simp [extendZeroProd, extendZero, GraphInf.lastCoord]

/-- The product of the torus with a half-interval, a vertex of the level `(1, 1, 1)` of the
framed bordisms with free boundary of dimension three. -/
def halfTorus : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op halfTorusLevel)) _⦋0⦌ :=
  ⟨⟨(halfTorusIntervals, fun _ => halfTorusGraph ∩ GraphInf.halfSpace _ _ (2 + 1) 0),
    ⟨⟨(halfTorusIntervals, fun _ => halfTorusGraph),
      ⟨3, fun _ => by
        obtain ⟨σ, hI, hG⟩ := exists_strSimplex_halfTorus
        exact ⟨σ, hI, Set.ext hG⟩⟩, Subsingleton.pairwise⟩, rfl,
      fun _ => isTransverse_halfTorusGraph.1, fun _ => rfl⟩⟩,
    fun _ z hz h0 => isTransverse_halfTorusGraph.2 z hz.1 h0⟩

/-- The torus is a nonempty closed surface. -/
theorem isClosedCell_torus : IsClosedCell 2 torus := by
  refine ⟨le_rfl, fun i => by fin_cases i <;> rfl, ?_, fun z hz i _ => ?_⟩
  · let x : Total 2 2 0 := (![1 / 8, 1 / 8], ![1 / 2, 1 / 2], ExtSimplex.vertex 0)
    refine ⟨((x.toInf, extendZeroProd 2 2 0), ⟨PUnit.unit, 0⟩), x, ⟨?_, ?_⟩, rfl, ?_⟩
    · funext i
      fin_cases i <;> norm_num [torusEquation, circleEquation, x]
    · exact mem_box_torus.2 (by norm_num [x])
    · refine congrArg (extendZeroProd 2 2) ?_
      rw [sum_torusFrame]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp
  · obtain ⟨x, hx, hp, -⟩ := hz
    obtain ⟨⟨-, h0⟩, -, h1⟩ := bounds_of_mem_torus hx
    have et : z.1.1.2.1 = x.2.1 := congrArg (fun y : TotalInf 2 0 => y.2.1) hp
    rw [et]
    fin_cases i
    exacts [h0, h1]

/-- A sequence is the extension by zero of a triple when its first entry and the rest are. -/
theorem extendZero_triple_iff (x : ℕ → ℝ) (a b c : ℝ) :
    x = extendZero 3 ![a, b, c] ↔ x 0 = a ∧ (fun i => x (i + 1)) = extendZero 2 ![b, c] := by
  have key : ∀ i, extendZero 3 ![a, b, c] (i + 1) = extendZero 2 ![b, c] i := by
    rintro (_ | _ | i) <;> simp [extendZero]
  constructor
  · rintro rfl
    exact ⟨by simp [extendZero], funext key⟩
  · rintro ⟨h0, h⟩
    funext i
    cases i with
    | zero => simpa [extendZero] using h0
    | succ i => exact (congrFun h i).trans (key i).symm

/-- A triple is given by its last entry and the first two. -/
theorem triple_iff (x : Fin 3 → ℝ) (a b c : ℝ) :
    x = ![a, b, c] ↔ x 2 = c ∧ (2 : Fin 3).removeNth x = ![a, b] := by
  constructor
  · rintro rfl
    exact ⟨rfl, funext fun i => by fin_cases i <;> rfl⟩
  · rintro ⟨h2, h⟩
    funext i
    fin_cases i
    exacts [congrFun h 0, congrFun h 1, h2]

/-- The product is the product of the torus with a half-interval in the third direction. -/
theorem isTimesHalfInterval_halfTorus :
    IsTimesHalfInterval 2 (Fin.last 2) torus halfTorus.1.1.1 (halfTorus.1.1.2 0) := by
  refine FurtherNotions.HalfInterval.toColoured_iff.2 ⟨fun i => by fin_cases i <;> rfl, rfl,
    fun i j j' hj => ?_, 1 / 2, show (1 / 4 : ℝ) < 1 / 2 by norm_num,
    show (1 / 2 : ℝ) < 3 / 4 by norm_num, fun z => ?_⟩
  · revert j j'
    fin_cases i
    all_goals
      intro j j' hj
      fin_cases j <;> fin_cases j' <;>
        first
        | exact ⟨rfl, rfl⟩
        | exact absurd hj (by decide)
  constructor
  · rintro ⟨⟨x, hx, hp, hv⟩, hhalf⟩
    have hxv : z.1.1.1 = extendZero 3 ![x.1 0, x.1 1, x.1 2] :=
      (congrArg Prod.fst hp).trans
        (congrArg (extendZero 3) (funext fun i => by fin_cases i <;> rfl))
    have ht : z.1.1.2.1 = ![x.2.1 0, x.2.1 1, x.2.1 2] :=
      (congrArg (fun y : TotalInf 3 0 => y.2.1) hp).trans
        (funext fun i => by fin_cases i <;> rfl)
    rw [sum_halfTorusFrame] at hv
    have hv1 := congrArg Prod.fst hv
    have hv2 := congrArg Prod.snd hv
    dsimp only [extendZeroProd, LinearMap.coe_mk, AddHom.coe_mk] at hv1 hv2
    obtain ⟨hx0, hx'⟩ := (extendZero_triple_iff _ _ _ _).1 hxv
    obtain ⟨ht2, ht'⟩ := (triple_iff _ _ _ _).1 ht
    obtain ⟨hu0, hu'⟩ := (extendZero_triple_iff _ _ _ _).1 hv1
    obtain ⟨hw2, hw'⟩ := (triple_iff _ _ _ _).1 hv2
    refine ⟨hhalf, ?_, ?_, hu0.trans hw2.symm, hw2.symm,
      (![x.1 1, x.1 2], ![x.2.1 0, x.2.1 1], z.1.1.2.2), ⟨?_, ?_⟩, ?_, ?_⟩
    · have e : z.1.1.2 = x.2 := congrArg Prod.snd hp
      rw [e]
      exact hx.2
    · rw [hx0, ht2]
      exact (bounds_of_mem_halfTorus hx).2.2
    · funext i
      fin_cases i
      exacts [congrFun hx.1 0, congrFun hx.1 1]
    · exact mem_box_torus.2 ⟨(mem_box_halfTorus.1 hx.2).1, (mem_box_halfTorus.1 hx.2).2.1⟩
    · exact Prod.ext hx' (Prod.ext ht' rfl)
    · rw [sum_torusFrame]
      exact Prod.ext hu' hw'
  · rintro ⟨h0, hbox, hx0, hv0, hlast, x, hx, hp, hv⟩
    have hx' : (fun i => z.1.1.1 (i + 1)) = extendZero 2 ![x.1 0, x.1 1] :=
      (congrArg Prod.fst hp).trans
        (congrArg (extendZero 2) (funext fun i => by fin_cases i <;> rfl))
    have ht' : (2 : Fin 3).removeNth z.1.1.2.1 = ![x.2.1 0, x.2.1 1] :=
      (congrArg (fun y : TotalInf 2 0 => y.2.1) hp).trans
        (funext fun i => by fin_cases i <;> rfl)
    rw [sum_torusFrame] at hv
    have hv1 := congrArg Prod.fst hv
    have hv2 := congrArg Prod.snd hv
    dsimp only [extendZeroProd, LinearMap.coe_mk, AddHom.coe_mk] at hv1 hv2
    have hb := mem_box_halfTorus.1 hbox
    refine ⟨⟨(![z.1.1.1 0, x.1 0, x.1 1], ![x.2.1 0, x.2.1 1, z.1.1.2.1 2], z.1.1.2.2),
      ⟨?_, mem_box_halfTorus.2 ⟨(mem_box_torus.1 hx.2).1, (mem_box_torus.1 hx.2).2, hb.2.2⟩⟩,
      ?_, ?_⟩, h0⟩
    · funext i
      fin_cases i
      exacts [congrFun hx.1 0, congrFun hx.1 1, sub_eq_zero.2 hx0]
    · exact Prod.ext ((extendZero_triple_iff _ _ _ _).2 ⟨rfl, hx'⟩)
        (Prod.ext ((triple_iff _ _ _ _).2 ⟨rfl, ht'⟩) rfl)
    · rw [sum_halfTorusFrame]
      exact Prod.ext ((extendZero_triple_iff _ _ _ _).2 ⟨hv0.trans hlast.symm, hv1⟩)
        ((triple_iff _ _ _ _).2 ⟨hlast.symm, hv2⟩)

end

end HigherFusion.TorusTimesHalfInterval
