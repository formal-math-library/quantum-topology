import Canon.CobordismProgram.FreeBoundary
import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.HigherFusion.GappedBoundary.HalfSpaceChart

/-!
# A closed curve and its product with a half-interval

The paraboloid `t₁ = 64 (x² + (t₀ - 1/2)²) - 1/2` over `0 < t₁ < 1` is a circle thickened by the
direction `t₁`: as a graph over the plane `(x, t₀)` it is a framed 2-dimensional bordism from
nothing to nothing, placed at the height `x + 5`.  Its product with a half-interval in a new
direction, inserted between the two, is the graph `t₂ = 64 (x² + (t₀ - 1/2)²) - 1/2` in the
half-space, at the height `t₁ - 1/2` over the hyperplane.

## Main results

* `HigherFusion.CurveTimesHalfInterval.curve`, `HigherFusion.CurveTimesHalfInterval.halfCurve`:
  the two bordisms.
* `HigherFusion.CurveTimesHalfInterval.mem_halfCurve_iff`: the triples of the product.
-/

namespace HigherFusion.CurveTimesHalfInterval

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram CobordismProgram.Fold
open scoped ContDiff

noncomputable section

/-- The multi-index `(1, 0)` of a closed curve among the framed bordisms of dimension two. -/
abbrev curveLevel : Fin 2 → SimplexCategory := loopIndex 1 (zeroIndex 1)

/-- The multi-index `(1, 1, 0)` of its product with a half-interval. -/
abbrev halfCurveLevel : Fin 3 → SimplexCategory := loopIndex 2 (zeroIndex 1)

/-- The intervals of the curve. -/
def curveIntervals : ∀ i : Fin 2, IntSimplex (curveLevel i).len 0
  | ⟨0, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨1, _⟩ => IntSimplex.unitFamily 0 0

/-- The intervals of the product with a half-interval. -/
def halfCurveIntervals : ∀ i : Fin 3, IntSimplex (halfCurveLevel i).len 0
  | ⟨0, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨1, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨2, _⟩ => IntSimplex.unitFamily 0 0

/-- The paraboloid over the plane `(x, t₀)`, with the frame of the plane. -/
def curveChart : BdryChart 1 0 where
  pos q := (fun _ => q.2 0 + 5, ![q.2 1, circleHeight (q.2 0, q.2 1)])
  coord q := ![q.2.1 0 - 5, q.2.2 0]
  basis _ := fun i => Pi.single i 1
  contDiff_pos := by
    refine (contDiff_pi.2 fun _ => by fun_prop).prodMk (contDiff_pi.2 fun i => ?_)
    fin_cases i
    · show ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) => q.2 1
      fun_prop
    · exact contDiff_circleHeight.comp (by fun_prop)
  contDiff_coord := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  coord_pos q := by
    funext i
    fin_cases i <;> simp
  continuous_basis := continuous_const
  linearIndependent_basis _ := by
    have h := (Pi.basisFun ℝ (Fin 2)).linearIndependent
    simpa [funext (Pi.basisFun_apply ℝ (Fin 2))] using h

/-- The paraboloid times a half-line, the height over the hyperplane being that of the new
direction less `1/2`, with the frame of the plane followed by the new direction. -/
def halfCurveChart : BdryChart 2 1 where
  pos q := (![q.2 2 - 1 / 2, q.2 0 + 5], ![q.2 1, q.2 2, circleHeight (q.2 0, q.2 1)])
  coord q := ![q.2.1 1 - 5, q.2.2 0, q.2.2 1]
  basis _ := fun i => Pi.single i 1
  contDiff_pos := by
    refine (contDiff_pi.2 fun i => ?_).prodMk (contDiff_pi.2 fun i => ?_)
    · fin_cases i <;> simp <;> fun_prop
    · fin_cases i
      · show ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 1
        fun_prop
      · show ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 2
        fun_prop
      · exact contDiff_circleHeight.comp (by fun_prop)
  contDiff_coord := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  coord_pos q := by
    funext i
    fin_cases i <;> simp
  continuous_basis := continuous_const
  linearIndependent_basis _ := by
    have h := (Pi.basisFun ℝ (Fin 3)).linearIndependent
    simpa [funext (Pi.basisFun_apply ℝ (Fin 3))] using h

/-- The derivative of the chart of the curve. -/
theorem deriv_curveChart (q : ℝ × (Fin 2 → ℝ)) (v : Fin 2 → ℝ) :
    curveChart.deriv q v =
      (fun _ => v 0, ![v 1, fderiv ℝ circleHeight (q.2 0, q.2 1) (v 0, v 1)]) := by
  refine (fderiv_apply_eq_of_hasDerivAt_line
    (curveChart.contDiff_pos.differentiable (by simp) _) ?_ : fderiv ℝ curveChart.pos q (0, v) = _)
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => ?_) (hasDerivAt_pi.2 fun i => ?_)
  · simpa [curveChart] using (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add
      (q.2 0)).add_const 5
  · fin_cases i
    · simpa [curveChart] using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (q.2 1)
    · simpa [curveChart, HasLineDerivAt] using (contDiff_circleHeight.differentiable (by simp)
        (q.2 0, q.2 1)).hasFDerivAt.hasLineDerivAt (v 0, v 1)

/-- The derivative of the chart of the product. -/
theorem deriv_halfCurveChart (q : ℝ × (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    halfCurveChart.deriv q v =
      (![v 2, v 0], ![v 1, v 2, fderiv ℝ circleHeight (q.2 0, q.2 1) (v 0, v 1)]) := by
  refine (fderiv_apply_eq_of_hasDerivAt_line
    (halfCurveChart.contDiff_pos.differentiable (by simp) _) ?_ :
      fderiv ℝ halfCurveChart.pos q (0, v) = _)
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_pi.2 fun i => ?_)
  · fin_cases i
    · simpa [halfCurveChart] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (q.2 2)).sub_const (1 / 2)
    · simpa [halfCurveChart] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (q.2 0)).add_const 5
  · fin_cases i
    · simpa [halfCurveChart] using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (q.2 1)
    · simpa [halfCurveChart] using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (q.2 2)
    · simpa [halfCurveChart, HasLineDerivAt] using (contDiff_circleHeight.differentiable (by simp)
        (q.2 0, q.2 1)).hasFDerivAt.hasLineDerivAt (v 0, v 1)

/-- The box of the curve. -/
theorem mem_box_curveIntervals {τ : ℝ} {t : Fin 2 → ℝ}
    (h : t ∈ BdryChart.box curveIntervals curveIntervals τ) :
    (0 < t 0 ∧ t 0 < 1) ∧ 0 < t 1 ∧ t 1 < 1 := by
  have h' := fun i => h i
  simp only [BdryChart.intA_self, BdryChart.intB_self] at h'
  exact ⟨h' 0, h' 1⟩

/-- The box of the product. -/
theorem mem_box_halfCurveIntervals {τ : ℝ} {t : Fin 3 → ℝ}
    (h : t ∈ BdryChart.box halfCurveIntervals halfCurveIntervals τ) :
    (0 < t 0 ∧ t 0 < 1) ∧ (0 < t 1 ∧ t 1 < 1) ∧ 0 < t 2 ∧ t 2 < 1 := by
  have h' := fun i => h i
  simp only [BdryChart.intA_self, BdryChart.intB_self] at h'
  exact ⟨h' 0, h' 1, h' 2⟩

/-- The curve is a cell. -/
theorem isCell_curve : curveChart.IsCell curveIntervals curveIntervals := by
  have hb : ∀ (τ : ℝ) p, (curveChart.pos (τ, p)).2 ∈ BdryChart.box curveIntervals curveIntervals τ →
      (|p 0| < 1 / 4 ∧ 1 / 4 < p 1 ∧ p 1 < 3 / 4) ∧ 0 < circleHeight (p 0, p 1) := fun τ p h =>
    ⟨abs_lt_of_circleHeight_lt_one (mem_box_curveIntervals h).2.2, (mem_box_curveIntervals h).2.1⟩
  have hne : ∀ (τ : ℝ) p, (curveChart.pos (τ, p)).2 ∈ BdryChart.box curveIntervals
      curveIntervals τ →
      (curveChart.pos (τ, p)).1 0 ≠ 0 := fun τ p h h0 => by
    obtain ⟨⟨h1, -⟩, -⟩ := hb τ p h
    have h2 : p 0 + 5 = 0 := h0
    linarith [abs_lt.1 h1]
  refine ⟨⟨⟨6, fun τ _ p h => ?_⟩, fun i j τ _ p h h1 h2 t => ?_⟩,
    fun τ _ p h h0 => absurd h0 (hne τ p h),
    fun i j τ _ p h h0 => absurd h0 (hne τ p h), fun τ _ p h h0 => absurd h0 (hne τ p h)⟩
  · obtain ⟨⟨h1, -⟩, -⟩ := hb τ p h
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    show |p 0 + 5| ≤ 6
    rw [abs_le]
    constructor <;> linarith [abs_lt.1 h1]
  · obtain ⟨⟨-, ha, hb'⟩, hh⟩ := hb τ p h
    simp only [BdryChart.intA_self, BdryChart.intB_self] at h1 h2
    fin_cases i
    · exfalso
      fin_cases j
      · exact absurd (show p 1 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ p 1 from h1) (by linarith)
    · obtain ⟨u, hu⟩ := exists_fderiv_circleHeight_ne_zero (q := (p 0, p 1)) (by linarith)
      refine ⟨![t 1 / fderiv ℝ circleHeight (p 0, p 1) u * u.1,
        t 1 / fderiv ℝ circleHeight (p 0, p 1) u * u.2], fun m hm => ?_⟩
      rw [deriv_curveChart]
      fin_cases m
      · exact absurd hm (by decide)
      · show fderiv ℝ circleHeight (p 0, p 1) ((t 1 / fderiv ℝ circleHeight (p 0, p 1) u) • u) = t 1
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]

/-- The product of the curve with a half-interval is a cell. -/
theorem isCell_halfCurve : halfCurveChart.IsCell halfCurveIntervals halfCurveIntervals := by
  have hb : ∀ (τ : ℝ) p, (halfCurveChart.pos (τ, p)).2 ∈ BdryChart.box halfCurveIntervals
      halfCurveIntervals τ →
      (|p 0| < 1 / 4 ∧ 1 / 4 < p 1 ∧ p 1 < 3 / 4) ∧ (0 < p 2 ∧ p 2 < 1) ∧
        0 < circleHeight (p 0, p 1) := fun τ p h =>
    ⟨abs_lt_of_circleHeight_lt_one (mem_box_halfCurveIntervals h).2.2.2,
      (mem_box_halfCurveIntervals h).2.1, (mem_box_halfCurveIntervals h).2.2.1⟩
  refine ⟨⟨⟨6, fun τ _ p h => ?_⟩, fun i j τ _ p h h1 h2 t => ?_⟩, fun τ _ p h h0 => ?_,
    fun i j τ _ p h h0 h1 h2 => ?_, fun τ _ p h h0 a => ?_⟩
  · obtain ⟨⟨h1, -⟩, ⟨h2, h3⟩, -⟩ := hb τ p h
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    fin_cases i
    · show |p 2 - 1 / 2| ≤ 6
      rw [abs_le]
      constructor <;> linarith
    · show |p 0 + 5| ≤ 6
      rw [abs_le]
      constructor <;> linarith [abs_lt.1 h1]
  · obtain ⟨⟨-, ha, hb'⟩, -, hh⟩ := hb τ p h
    simp only [BdryChart.intA_self, BdryChart.intB_self] at h1 h2
    obtain ⟨u, hu⟩ := exists_fderiv_circleHeight_ne_zero (q := (p 0, p 1)) (by linarith)
    refine ⟨![t 2 / fderiv ℝ circleHeight (p 0, p 1) u * u.1,
      t 2 / fderiv ℝ circleHeight (p 0, p 1) u * u.2, t 1], fun m hm => ?_⟩
    rw [deriv_halfCurveChart]
    fin_cases i
    · exfalso
      fin_cases j
      · exact absurd (show p 1 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ p 1 from h1) (by linarith)
    all_goals
      fin_cases m
      · exact absurd hm (by decide)
      · rfl
      · show fderiv ℝ circleHeight (p 0, p 1) ((t 2 / fderiv ℝ circleHeight (p 0, p 1) u) • u) = t 2
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
  · refine ⟨![0, 0, 1], ?_⟩
    rw [deriv_halfCurveChart]
    simp
  · obtain ⟨⟨-, ha, hb'⟩, -, -⟩ := hb τ p h
    simp only [BdryChart.intA_self, BdryChart.intB_self] at h1 h2
    have hp2 : p 2 - 1 / 2 = 0 := h0
    refine ⟨![0, 0, 1], by rw [deriv_halfCurveChart]; simp, fun m hm => ?_⟩
    rw [deriv_halfCurveChart]
    fin_cases i
    · exfalso
      fin_cases j
      · exact absurd (show p 1 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ p 1 from h1) (by linarith)
    · exfalso
      fin_cases j
      · exact absurd (show p 2 ≤ 1 / 4 from h2) (by linarith)
      · exact absurd (show 3 / 4 ≤ p 2 from h1) (by linarith)
    · fin_cases m
      · exact absurd hm (by decide)
      · exact absurd hm (by decide)
      · show fderiv ℝ circleHeight (p 0, p 1) ((0 : ℝ), (0 : ℝ)) = 0
        exact map_zero _
  · refine congrArg SignType.sign ?_
    have hf : ∀ i, halfCurveChart.frame (τ, p) i = halfCurveChart.deriv (τ, p) (Pi.single i 1) :=
      fun _ => rfl
    simp [Fin.sum_univ_three, hf, deriv_halfCurveChart, Fin.last]

/-- The closed curve, a vertex of the level `(1, 0)` of the framed bordisms of dimension two. -/
def curve : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op curveLevel)) _⦋0⦌ :=
  ⟨(BdryChart.moving curveIntervals curveIntervals fun _ => 0,
      fun _ => curveChart.graph (fun _ => 0) curveIntervals curveIntervals),
    ⟨1, fun _ => BdryChart.exists_strSimplex isCell_curve.toIsBordism fun _ => 0⟩,
    Subsingleton.pairwise⟩

/-- Its product with a half-interval, a vertex of the level `(1, 1, 0)` of the framed bordisms
with free boundary of dimension three. -/
def halfCurve : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op halfCurveLevel)) _⦋0⦌ :=
  BdryChart.cell isCell_halfCurve fun _ => 0

/-- The intervals of the curve. -/
theorem curve_intervals : curve.1.1 = curveIntervals :=
  BdryChart.moving_zero _ _

/-- The intervals of its product with a half-interval. -/
theorem halfCurve_intervals : halfCurve.1.1.1 = halfCurveIntervals :=
  BdryChart.moving_zero _ _

/-- The combinations of the frame of the curve. -/
theorem sum_frame_curve (q : ℝ × (Fin 2 → ℝ)) (a : Fin 2 → ℝ) :
    ∑ i, a i • curveChart.frame q i =
      (fun _ => a 0, ![a 1, fderiv ℝ circleHeight (q.2 0, q.2 1) (a 0, a 1)]) := by
  have h : ∑ i, a i • curveChart.frame q i = curveChart.deriv q a := by
    conv_rhs => rw [pi_eq_sum_univ' a, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  rw [h, deriv_curveChart]

/-- The combinations of the frame of the product. -/
theorem sum_frame_halfCurve (q : ℝ × (Fin 3 → ℝ)) (a : Fin 3 → ℝ) :
    ∑ i, a i • halfCurveChart.frame q i =
      (![a 2, a 0], ![a 1, a 2, fderiv ℝ circleHeight (q.2 0, q.2 1) (a 0, a 1)]) := by
  have h : ∑ i, a i • halfCurveChart.frame q i = halfCurveChart.deriv q a := by
    conv_rhs => rw [pi_eq_sum_univ' a, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  rw [h, deriv_halfCurveChart]

/-- Without the first coordinate an extension by zero of a pair is that of its second entry. -/
theorem extendZero_pair_succ (a b : ℝ) (i : ℕ) :
    extendZero 2 ![a, b] (i + 1) = extendZero 1 (fun _ => b) i := by
  cases i with
  | zero => simp [extendZero]
  | succ i => simp [extendZero]

/-- A sequence is the extension by zero of a pair when its first entry and the rest are. -/
theorem eq_extendZero_pair {x : ℕ → ℝ} {a b : ℝ} (h0 : x 0 = a)
    (h : (fun i => x (i + 1)) = extendZero 1 fun _ => b) : x = extendZero 2 ![a, b] := by
  funext i
  cases i with
  | zero => simpa [extendZero] using h0
  | succ i => exact (congrFun h i).trans (extendZero_pair_succ a b i).symm

/-- A triple without its middle entry. -/
theorem removeNth_one (a b c : ℝ) : (1 : Fin 3).removeNth ![a, b, c] = ![a, c] := by
  funext i
  fin_cases i <;> rfl

/-- A triple is given by its middle entry and the other two. -/
theorem eq_triple {x : Fin 3 → ℝ} {a b c : ℝ} (h1 : x 1 = b)
    (h : (1 : Fin 3).removeNth x = ![a, c]) : x = ![a, b, c] := by
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact h1
  · exact congrFun h 1

/-- The curve is not empty. -/
theorem nonempty_curve : (curve.1.2 0).Nonempty := by
  refine ⟨(((extendZero 1 fun _ => 1 / 8 + 5, ![1 / 2, circleHeight (1 / 8, 1 / 2)],
    ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩), fun i => ?_, ![1 / 8, 1 / 2], rfl, ?_⟩
  · simp only [BdryChart.intA_self, BdryChart.intB_self]
    fin_cases i
    · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    · exact ⟨show (0 : ℝ) < circleHeight (1 / 8, 1 / 2) by norm_num [circleHeight],
        show circleHeight (1 / 8, 1 / 2) < 1 by norm_num [circleHeight]⟩
  · exact Eq.symm ((congrArg _ (Finset.sum_eq_zero fun i _ => zero_smul ℝ _)).trans (map_zero _))

/-- The curve lies strictly between the two intervals of its first direction. -/
theorem lt_of_mem_curve {z} (hz : z ∈ curve.1.2 0) :
    1 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 3 / 4 := by
  obtain ⟨hbox, p, hp, -⟩ := hz
  have ht : z.1.1.2.1 = ![p 1, circleHeight (p 0, p 1)] := congrArg Prod.snd hp
  rw [ht] at hbox ⊢
  exact (abs_lt_of_circleHeight_lt_one (q := (p 0, p 1)) (mem_box_curveIntervals hbox).2.2).2

/-- The triples of the product: those over the box whose height over the hyperplane is that of
the new direction less `1/2`, with the last coordinate of the frame along it, and whose other
components form a triple of the curve. -/
theorem mem_halfCurve_iff (z : FrGraph 2 (2 + 1) 0) :
    z ∈ halfCurve.1.1.2 0 ↔
      0 ≤ z.1.1.1 0 ∧ z.1.1.2 ∈ boxFamily halfCurve.1.1.1 ∧ z.1.1.1 0 = z.1.1.2.1 1 - 1 / 2 ∧
        z.1.2.1 0 = z.1.2.2 1 ∧ GraphInf.lastCoord z = z.1.2.2 1 ∧
          ((((fun i => z.1.1.1 (i + 1), (1 : Fin 3).removeNth z.1.1.2.1, z.1.1.2.2),
              (fun i => z.1.2.1 (i + 1), (1 : Fin 3).removeNth z.1.2.2)),
            ⟨PUnit.unit, WithLp.toLp 2 fun i : Fin 2 =>
              (show EuclideanSpace ℝ (Fin 3) from z.2.snd) i.castSucc⟩) :
            GraphInf (EuclideanSpace ℝ (Fin 2))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0) ∈ curve.1.2 0 := by
  constructor
  · rintro ⟨⟨hbox, p, hp, hv⟩, hhalf⟩
    have hx : z.1.1.1 = extendZero 2 ![p 2 - 1 / 2, p 0 + 5] := congrArg Prod.fst hp
    have ht : z.1.1.2.1 = ![p 1, p 2, circleHeight (p 0, p 1)] := congrArg Prod.snd hp
    rw [sum_frame_halfCurve] at hv
    have hv1 := congrArg Prod.fst hv
    have hv2 := congrArg Prod.snd hv
    dsimp only [extendZeroProd, LinearMap.coe_mk, AddHom.coe_mk] at hv1 hv2
    refine ⟨hhalf, BdryChart.mem_boxFamily_moving.2 hbox, ?_, ?_, ?_, ?_, ![p 0, p 1], ?_, ?_⟩
    · rw [hx, ht]
      simp [extendZero]
    · rw [hv1, hv2]
      simp [extendZero]
    · rw [hv2]
      rfl
    · intro i
      have := hbox ((1 : Fin 3).succAbove i)
      fin_cases i <;> exact this
    · exact Prod.ext ((funext fun i => (congrFun hx (i + 1)).trans (extendZero_pair_succ _ _ i)) :)
        ((congrArg _ ht).trans (removeNth_one _ _ _) :)
    · rw [sum_frame_curve]
      exact Prod.ext ((funext fun i => (congrFun hv1 (i + 1)).trans (extendZero_pair_succ _ _ i)) :)
        ((congrArg _ hv2).trans (removeNth_one _ _ _) :)
  · rintro ⟨hhalf, hbox, hx0, hv0, hlast, -, p, hp, hv⟩
    have hx : (fun i => z.1.1.1 (i + 1)) = extendZero 1 fun _ => p 0 + 5 := congrArg Prod.fst hp
    have ht : (1 : Fin 3).removeNth z.1.1.2.1 = ![p 1, circleHeight (p 0, p 1)] :=
      congrArg Prod.snd hp
    rw [sum_frame_curve] at hv
    have hv1 := congrArg Prod.fst hv
    have hv2 := congrArg Prod.snd hv
    dsimp only [extendZeroProd, LinearMap.coe_mk, AddHom.coe_mk] at hv1 hv2
    refine ⟨⟨BdryChart.mem_boxFamily_moving.1 hbox, ![p 0, p 1, z.1.1.2.1 1], ?_, ?_⟩, hhalf⟩
    · exact Prod.ext (eq_extendZero_pair hx0 hx :) (eq_triple rfl ht :)
    · rw [sum_frame_halfCurve]
      exact Prod.ext (eq_extendZero_pair (hv0.trans hlast.symm) hv1 :) (eq_triple hlast.symm hv2 :)

end

end HigherFusion.CurveTimesHalfInterval
