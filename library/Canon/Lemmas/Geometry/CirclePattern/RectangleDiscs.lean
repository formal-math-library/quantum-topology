/-
The discs of a rectangle layout.
-/
import Canon.Lemmas.Geometry.CirclePattern.Rectangle

/-!
# Discs in the rectangle between four lines

Every generic point of the rectangle lies in exactly one triangle of discs. Consequently all
centres lie in the rectangle, those on a side are exactly the neighbours of that line, the other
discs do not cross it, two discs without a common edge have disjoint interiors, and the closed
triangles fill the closed rectangle.

## Main results

* `RectangleLayout.level_add_pos`, `RectangleLayout.coord_le`: centres and levels.
* `RectangleLayout.coord_eq_iff`, `RectangleLayout.coord_add_radius_le`: discs and lines.
* `RectangleLayout.radius_add_le_dist`: discs without a common edge.
* `RectangleLayout.exists_discFace_of_mem`: the triangles fill the rectangle.
-/

noncomputable section

open Real Set Complex
open scoped Real

namespace CirclePattern

/-- In a triangle of centres, a point closer to a corner than its radius and on the inner side
of both sides there is strictly inside the opposite side. -/
theorem cross_opposite_pos {v q t z : ℂ} {x y w a b c : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hy : 0 ≤ y) (hw : 0 ≤ w) (hq : normSq (q - v) = x ^ 2 + y ^ 2 + 2 * c * x * y)
    (ht : normSq (t - v) = x ^ 2 + w ^ 2 + 2 * b * x * w)
    (hqt : normSq (t - q) = y ^ 2 + w ^ 2 + 2 * a * y * w)
    (hpos : 0 < cross (q - v) (t - v)) (hA : 0 ≤ cross (q - v) (z - v))
    (hC : 0 ≤ cross (v - t) (z - t)) (hd : dist z v < x) : 0 < cross (t - q) (z - q) := by
  by_contra hB
  rw [not_lt] at hB
  have hx : 0 ≤ x := dist_nonneg.trans hd.le
  have hsum := cross_add_cross_add_cross v q t z
  have hone : 1 ≤ cross (v - t) (z - t) / cross (q - v) (t - v) +
      cross (q - v) (z - v) / cross (q - v) (t - v) := by
    rw [← add_div, le_div_iff₀ hpos]; linarith
  have h := sq_le_normSq_of_one_le (u := q - v) (v := t - v) ha hb hc hx hy hw hq ht
    (by rwa [sub_sub_sub_cancel_right]) (div_nonneg hC hpos.le) (div_nonneg hA hpos.le) hone
  have e : ((cross (v - t) (z - t) / cross (q - v) (t - v) : ℝ) : ℂ) * (q - v) +
      ((cross (q - v) (z - v) / cross (q - v) (t - v) : ℝ) : ℂ) * (t - v) = z - v := by
    have hne := hpos.ne'
    apply Complex.ext <;>
    · simp only [cross, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im] at hne ⊢
      field_simp
      ring
  rw [e, normSq_eq_norm_sq, ← dist_eq_norm] at h
  nlinarith [dist_nonneg (x := z) (y := v)]

/-- A point with non-negative areas at the three sides is a convex combination of the corners. -/
theorem exists_weights {v q t z : ℂ} (hpos : 0 < cross (q - v) (t - v))
    (hA : 0 ≤ cross (q - v) (z - v)) (hB : 0 ≤ cross (t - q) (z - q))
    (hC : 0 ≤ cross (v - t) (z - t)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ z = a * v + b * q + c * t ∧
      (0 < cross (q - v) (z - v) → 0 < c) := by
  refine ⟨cross (t - q) (z - q) / cross (q - v) (t - v), cross (v - t) (z - t) /
    cross (q - v) (t - v), cross (q - v) (z - v) / cross (q - v) (t - v), div_nonneg hB hpos.le,
    div_nonneg hC hpos.le, div_nonneg hA hpos.le, ?_, ?_, fun h => div_pos h hpos⟩
  · rw [← add_div, ← add_div, div_eq_one_iff_eq hpos.ne']
    linarith [cross_add_cross_add_cross v q t z]
  · have hne := hpos.ne'
    apply Complex.ext <;>
    · simp only [cross, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im] at hne ⊢
      field_simp
      ring

/-- The coordinate of a convex combination. -/
theorem axisCoord_combination (j : Fin 4) (v q t : ℂ) (a b c : ℝ) :
    axisCoord j (a * v + b * q + c * t) =
      a * axisCoord j v + b * axisCoord j q + c * axisCoord j t := by
  simp only [axisCoord_add, axisCoord_ofReal_mul]

/-- Opposite coordinates cancel. -/
theorem axisCoord_add_two (j : Fin 4) (z : ℂ) : axisCoord (j + 2) z = -axisCoord j z := by
  fin_cases j <;> simp [axisCoord]

/-- Coordinates are continuous. -/
theorem continuous_axisCoord (j : Fin 4) : Continuous (axisCoord j) := by
  fin_cases j <;> (unfold axisCoord; fun_prop)

namespace Sphere

namespace IdealQuad

variable {V F : Type*} [Fintype V] [Fintype F]
  {S : Sphere V F} {Q : S.IdealQuad} {θ : V → V → ℝ} {r : V → ℝ}

namespace RectangleLayout

variable (hQ : Q.IsRectangleRadii θ r) (P : Q.RectangleLayout θ r)

/-- Being inside a face, seen from one of its darts. -/
theorem inFace_iff (d : F × Fin 3) (z : ℂ) :
    P.InFace d.1 z ↔ 0 < P.area z d ∧ 0 < P.area z (next d) ∧ 0 < P.area z (next (next d)) := by
  obtain ⟨f, j⟩ := d
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h0, h1, h2⟩ i => ?_⟩
  have h3 : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 1 + 1 := by decide
  obtain rfl | rfl | rfl := h3 i j
  exacts [h0, h1, h2]

/-- The open triangles are open. -/
theorem isOpen_inFace (f : F) : IsOpen {z | P.InFace f z} := by
  simp only [InFace, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
  unfold area cross
  fun_prop

/-- The open rectangle is open. -/
theorem isOpen_inRect : IsOpen {z | P.InRect z} := by
  simp only [InRect, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_axisCoord j) continuous_const

/-- The three areas at the corners of a triangle of discs. -/
theorem weights_of_area {d : F × Fin 3} (hQ : Q.IsRectangleRadii θ r) (h : Q.IsDiscFace d)
    {z : ℂ} (hA : 0 ≤ P.area z d) (hB : 0 ≤ P.area z (next d))
    (hC : 0 ≤ P.area z (next (next d))) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      z = a * P.pos (S.tail d) + b * P.pos (S.head d) + c * P.pos (S.third d) ∧
      (0 < P.area z d → 0 < c) := by
  simp only [area, show S.tail (next d) = S.head d from rfl,
    show S.head (next d) = S.third d from rfl, show S.tail (next (next d)) = S.third d from rfl,
    head_next_next] at hA hB hC
  exact exists_weights (P.cross_pos hQ h) hA hB hC

include hQ

/-- Every non-empty open set has a generic point. -/
theorem exists_isGeneric {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, P.IsGeneric z := by
  classical
  let D := Finset.univ.filter fun d => Q.IsDisc (S.tail d) ∧ Q.IsDisc (S.head d)
  obtain ⟨z, hzU, hz⟩ := exists_generic
    (((D.disjSum D).disjSum (Finset.univ : Finset (Fin 4))))
    (u := Sum.elim (Sum.elim (fun d => P.pos (S.head d) - P.pos (S.tail d)) fun _ => 1)
      ![I, 1, I, 1])
    (a := Sum.elim (Sum.elim (fun d => P.pos (S.tail d)) fun d => P.pos (S.tail d))
      ![(P.level 0 : ℂ), (P.level 1 : ℂ) * I, ((-P.level 2 : ℝ) : ℂ), ((-P.level 3 : ℝ) : ℂ) * I])
    (fun i hi => by
      rcases i with (d | d) | j
      · simp only [Finset.inl_mem_disjSum, D, Finset.mem_filter] at hi
        simp only [Sum.elim_inl, P.pos_sub d hi.2.1 hi.2.2]
        exact mul_ne_zero (ofReal_ne_zero.2 (sideLen_pos hQ d).ne') (Circle.coe_ne_zero _)
      · simp
      · fin_cases j <;> simp [I_ne_zero]) hU hne
  refine ⟨z, hzU, fun d h1 h2 => ⟨fun h => ?_, ?_⟩, fun j hj => ?_⟩
  · exact hz (Sum.inl (Sum.inr d)) (by simp [D, h1, h2]) (by simp [cross, h])
  · exact hz (Sum.inl (Sum.inl d)) (by simp [D, h1, h2])
  · refine hz (Sum.inr j) (by simp) ?_
    fin_cases j <;> simp [axisCoord] at hj <;> simp [cross] <;> linarith

/-- Near every corner of a triangle of discs there are interior points. -/
theorem exists_inFace_near {d : F × Fin 3} (h : Q.IsDiscFace d) {U : Set ℂ} (hU : IsOpen U)
    (hd : P.pos (S.tail d) ∈ U) : ∃ z ∈ U, P.InFace d.1 z := by
  have hpos := P.cross_pos hQ h
  set p := P.pos (S.tail d)
  set q := P.pos (S.head d)
  set t := P.pos (S.third d)
  have hc : Continuous fun ε : ℝ => p + ε * (q - p + (t - p)) := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 (by simpa using hd)
  set ε := min (δ / 2) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  refine ⟨_, hball (show ε ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
    linarith [min_le_left (δ / 2) (1 / 4)]), (P.inFace_iff d _).2 ?_⟩
  simp only [area, show S.tail (next d) = S.head d from rfl,
    show S.head (next d) = S.third d from rfl, show S.tail (next (next d)) = S.third d from rfl,
    head_next_next]
  refine ⟨?_, ?_, ?_⟩
  · have : cross (q - p) (p + ε * (q - p + (t - p)) - p) = ε * cross (q - p) (t - p) := by
      simp only [cross, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
    rw [this]; positivity
  · have : cross (t - q) (p + ε * (q - p + (t - p)) - q) =
        (1 - 2 * ε) * cross (q - p) (t - p) := by
      simp only [cross, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
    rw [this]
    exact mul_pos (by linarith [min_le_right (δ / 2) (1 / 4)]) hpos
  · have : cross (p - t) (p + ε * (q - p + (t - p)) - t) = ε * cross (q - p) (t - p) := by
      simp only [cross, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
    rw [this]; positivity

omit hQ in
/-- There is a side between a triangle of discs and one reaching a line. -/
theorem exists_boundary (hQ : Q.IsRectangleRadii θ r) :
    ∃ d, Q.IsDiscFace d ∧ ¬Q.IsDiscFace (S.mate d) := by
  by_contra hno
  push Not at hno
  have key : ∀ d, (Q.IsDiscFace (((S.mate d).1, 0) : F × Fin 3)) = Q.IsDiscFace (d.1, 0) :=
    fun d => propext
      ⟨fun h => (isDiscFace_iff d).1 (S.mate_mate d ▸ hno _ ((isDiscFace_iff (S.mate d)).2 h)),
        fun h => (isDiscFace_iff (S.mate d)).1 (hno _ ((isDiscFace_iff d).2 h))⟩
  obtain ⟨s, hs1, hs2⟩ := Q.exists_side 0
  obtain ⟨d, -, hd⟩ := hQ.exists_discFace _ (Q.third_ascending hs1 hs2)
  have := (S.eq_of_forall_mate (fun f => Q.IsDiscFace (f, 0)) key s.1 d.1) ▸ (isDiscFace_iff d).1 hd
  exact ((isDiscFace_iff s).2 this).1 0 hs1.symm

/-- Opposite levels are apart. -/
theorem level_add_pos (j : Fin 4) : 0 < P.level j + P.level (j + 2) := by
  obtain ⟨d, hd, hm⟩ := exists_boundary hQ
  have hd' := (Q.isDiscFace_next d).2 hd
  have h1 : Q.IsDisc (S.tail (S.mate d)) := (S.tail_mate d).symm ▸ hd.2.1
  have h2 : Q.IsDisc (S.head (S.mate d)) := (S.head_mate d).symm ▸ hd.1
  obtain ⟨i, hi, hdir⟩ := P.boundary h1 h2 hm
  obtain ⟨e1, e2⟩ := P.coord_eq_of_boundary h1 h2 hi
  rw [S.tail_mate] at e1
  rw [S.head_mate] at e2
  have e3 : axisCoord i (P.pos (S.third d)) < P.level i := by
    have hsub := P.pos_sub (next d) hd'.1 hd'.2.1
    simp only [show S.head (next d) = S.third d from rfl,
      show S.tail (next d) = S.head d from rfl] at hsub
    have hd0 : P.dir d = axisDir i + ((π / 2 : ℝ) : Real.Angle) := by
      have := P.dir_mate (S.mate d)
      rw [S.mate_mate, hdir, add_assoc, ← Real.Angle.coe_add] at this
      rw [this]; congr 2; ring
    have h := congrArg (axisCoord i) hsub
    rw [axisCoord_sub, axisCoord_ofReal_mul, axisCoord_unitVec, P.dir_next d hd.2.1, hd0,
      add_assoc, add_sub_cancel_left, ← Real.Angle.coe_add, Real.Angle.cos_coe, e1,
      show π / 2 + (π - P.angle (next d)) = π / 2 - P.angle (next d) + π by ring,
      Real.cos_add_pi, Real.cos_pi_div_two_sub] at h
    have hlen := mul_pos (sideLen_pos hQ (next d))
      (Real.sin_pos_of_mem_Ioo (P.angle_discFace _ hd'))
    simp only [show S.head (next d) = S.third d from rfl,
      show S.tail (next d) = S.head d from rfl] at hlen
    linarith
  obtain ⟨z₀, -, hz₀⟩ := P.exists_inFace_near hQ hd isOpen_univ (mem_univ _)
  obtain ⟨z, hzin, hgen⟩ := P.exists_isGeneric hQ (P.isOpen_inFace d.1) ⟨z₀, hz₀⟩
  obtain ⟨hA, hB, hC⟩ := (P.inFace_iff d z).1 hzin
  obtain ⟨a, b, c, -, -, -, hsum, hz, hc⟩ := P.weights_of_area hQ hd hA.le hB.le hC.le
  have hzi : axisCoord i z < P.level i := by
    rw [hz, axisCoord_combination, e1, e2]
    have e : (a + b + c) * P.level i = P.level i := by rw [hsum, one_mul]
    linarith [mul_pos (hc hA) (sub_pos.2 e3)]
  classical
  have hone : (1 : ℤ) ≤ ((Finset.univ.filter fun f => Q.IsDiscFace (f, 0) ∧ P.InFace f z).card : ℤ) := by
    rw [Nat.one_le_cast]
    exact Finset.card_pos.2
      ⟨d.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (isDiscFace_iff d).1 hd, hzin⟩⟩
  rw [P.card_inFace_eq hQ hgen] at hone
  fin_cases i <;> fin_cases j <;> simp [axisCoord] at hzi <;> simp <;>
    split_ifs at hone <;> norm_num at hone <;> linarith

/-- The count in the open rectangle is one and outside it zero. -/
theorem existsUnique_inFace {z : ℂ} (hz : P.IsGeneric z) :
    (P.InRect z → ∃! f, Q.IsDiscFace (f, 0) ∧ P.InFace f z) ∧
      ∀ f, Q.IsDiscFace (f, 0) → P.InFace f z → P.InRect z := by
  classical
  have h := P.card_inFace_eq hQ hz
  have h0 := P.level_add_pos hQ 0
  have h1 := P.level_add_pos hQ 1
  simp only [show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl] at h0 h1
  refine ⟨fun hin => ?_, fun f hf hfz => ?_⟩
  · obtain ⟨a0, a1, a2, a3⟩ : z.re < P.level 0 ∧ z.im < P.level 1 ∧ -z.re < P.level 2 ∧
        -z.im < P.level 3 := ⟨hin 0, hin 1, hin 2, hin 3⟩
    rw [if_pos a0, if_neg (by linarith : ¬z.re < -P.level 2), if_pos (by linarith : -P.level 3 < z.im),
      if_neg (by linarith : ¬P.level 1 < z.im)] at h
    norm_num at h
    obtain ⟨g, hg⟩ := Finset.card_eq_one.1 h
    simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hg
    exact ⟨g, (hg g).2 rfl, fun y hy => (hg y).1 hy⟩
  · have hone : (1 : ℤ) ≤ ((Finset.univ.filter fun f => Q.IsDiscFace (f, 0) ∧ P.InFace f z).card : ℤ) := by
      rw [Nat.one_le_cast]
      exact Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, hfz⟩⟩
    rw [h] at hone
    have n1 : z.im ≠ P.level 1 := hz.2 1
    have n2 : -z.re ≠ P.level 2 := hz.2 2
    intro j
    fin_cases j <;> simp [axisCoord] <;> split_ifs at hone <;> norm_num at hone <;>
      grind

/-- The centres lie in the rectangle. -/
theorem coord_le {v : V} (hv : Q.IsDisc v) (j : Fin 4) :
    axisCoord j (P.pos v) ≤ P.level j := by
  by_contra hlt
  obtain ⟨d, rfl, hd⟩ := hQ.exists_discFace v hv
  have hU : IsOpen {z | P.level j < axisCoord j z} :=
    isOpen_lt continuous_const (continuous_axisCoord j)
  obtain ⟨z₀, hz₀U, hz₀⟩ := P.exists_inFace_near hQ hd hU (not_le.1 hlt)
  obtain ⟨z, ⟨hzU, hzin⟩, hgen⟩ :=
    P.exists_isGeneric hQ (hU.inter (P.isOpen_inFace d.1)) ⟨z₀, hz₀U, hz₀⟩
  exact lt_asymm hzU ((P.existsUnique_inFace hQ hgen).2 _ ((isDiscFace_iff d).1 hd) hzin j)

omit hQ in
/-- The angles at a disc lie strictly between zero and a straight angle. -/
theorem angle_mem (d : F × Fin 3) : P.angle d ∈ Ioo (0 : ℝ) π := by
  by_cases h : Q.IsDiscFace d
  · exact P.angle_discFace d h
  · rw [P.angle_lineFace d h]
    constructor <;> linarith [pi_pos]

omit hQ in
/-- Every direction at a disc lies in the sector of one of its darts. -/
theorem exists_sector {v : V} (hv : Q.IsDisc v) (τ : Real.Angle) :
    ∃ d, S.tail d = v ∧ ∃ s ∈ Icc 0 (P.angle d), τ = P.dir d + (s : Real.Angle) := by
  classical
  obtain ⟨d₀, hd₀⟩ := S.exists_corner v
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun d => S.tail d = v)
    (fun d => angleRep (τ - P.dir d)) ⟨d₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd₀⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hmin
  set s := angleRep (τ - P.dir d) with hs
  have hτ : τ = P.dir d + (s : Real.Angle) := by rw [hs, coe_angleRep, add_sub_cancel]
  refine ⟨d, hd, s, ⟨(angleRep_mem _).1, not_lt.1 fun hlt => ?_⟩, hτ⟩
  have htail : S.tail (S.mate (next (next d))) = v := by rw [S.tail_mate, head_next_next, hd]
  have := hmin _ htail
  rw [P.dir_mate_next_next (hd ▸ hv), hτ, add_sub_add_left_eq_sub, ← Real.Angle.coe_sub,
    angleRep_coe ⟨by linarith, by linarith [(angleRep_mem (τ - P.dir d)).2, (P.angle_mem d).1]⟩]
    at this
  linarith [(P.angle_mem d).1]

omit hQ in
/-- A sector at a disc in a triangle reaching a line points out of the rectangle. -/
theorem exists_coord_nonneg {d : F × Fin 3} (h1 : Q.IsDisc (S.tail d)) (hnf : ¬Q.IsDiscFace d)
    {s : ℝ} (hs : s ∈ Icc 0 (P.angle d)) :
    ∃ j, axisCoord j (P.pos (S.tail d)) = P.level j ∧
      0 ≤ axisCoord j (unitVec (P.dir d + (s : Real.Angle))) := by
  rw [P.angle_lineFace d hnf] at hs
  by_cases h2 : Q.IsDisc (S.head d)
  · obtain ⟨j, hj, hdir⟩ := P.boundary h1 h2 hnf
    refine ⟨j, (P.coord_eq_of_boundary h1 h2 hj).1, ?_⟩
    rw [axisCoord_unitVec, hdir, add_assoc, add_sub_cancel_left, ← Real.Angle.coe_add,
      Real.Angle.cos_coe]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2, pi_pos]⟩
  · obtain ⟨j, hj⟩ := (Q.isDisc_or_line _).resolve_left h2
    refine ⟨j, P.coord_eq d j h1 hj.symm, ?_⟩
    rw [axisCoord_unitVec, P.dir_line d fun h => h2 h.2, ← hj, Q.lineDir_disc_line h1,
      add_sub_cancel_left, Real.Angle.cos_coe]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, pi_pos], hs.2⟩

/-- **The centres on a side are the neighbours of that line.** -/
theorem coord_eq_iff {v : V} (hv : Q.IsDisc v) (j : Fin 4) :
    axisCoord j (P.pos v) = P.level j ↔ ∃ d, S.tail d = v ∧ S.head d = Q.line j := by
  refine ⟨fun h => ?_, fun ⟨d, h1, h2⟩ => h1 ▸ P.coord_eq d j (h1 ▸ hv) h2⟩
  by_contra hno
  have key : ∀ e, S.tail e = v → axisCoord j (unitVec (P.dir e)) ≤ 0 := by
    intro e he
    by_cases h2 : Q.IsDisc (S.head e)
    · have hsub := congrArg (axisCoord j) (P.pos_sub e (he ▸ hv) h2)
      rw [axisCoord_sub, axisCoord_ofReal_mul, he, h] at hsub
      have hpos := sideLen_pos hQ e
      rw [he] at hpos
      by_contra hgt
      linarith [P.coord_le hQ h2 j, mul_pos hpos (not_le.1 hgt)]
    · obtain ⟨i, hi⟩ := (Q.isDisc_or_line _).resolve_left h2
      rw [P.dir_line e fun h => h2 h.2, ← hi, Q.lineDir_disc_line (he ▸ hv), axisCoord_axisDir]
      have hij : i - j ≠ 0 := fun e0 => hno ⟨e, he, by rw [← hi, sub_eq_zero.1 e0]⟩
      generalize i - j = k at hij
      fin_cases k <;> simp at hij ⊢
  obtain ⟨d, hd, s, ⟨hs0, hs1⟩, hτ⟩ := P.exists_sector hv (axisDir j)
  obtain ⟨ha0, haπ⟩ := P.angle_mem d
  have h' := congrArg (axisCoord j) (unitVec_sector (P.dir d) s (P.angle d))
  rw [← hτ, axisCoord_add, axisCoord_ofReal_mul, axisCoord_ofReal_mul, axisCoord_ofReal_mul,
    axisCoord_axisDir, sub_self, ← P.dir_mate_next_next (hd ▸ hv)] at h'
  simp only [Matrix.cons_val_zero, mul_one] at h'
  have k1 := key d hd
  have k2 := key (S.mate (next (next d))) (by rw [S.tail_mate, head_next_next, hd])
  have s1 : 0 ≤ Real.sin (P.angle d - s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith)
  linarith [Real.sin_pos_of_mem_Ioo ⟨ha0, haπ⟩, mul_nonpos_of_nonneg_of_nonpos s1 k1,
    mul_nonpos_of_nonneg_of_nonpos s2 k2]

/-- A generic point of the rectangle in a disc lies in a triangle at its centre. -/
theorem exists_face_of_mem_disc {z : ℂ} (hz : P.IsGeneric z) (hin : P.InRect z) {v : V}
    (hv : Q.IsDisc v) (hd : dist z (P.pos v) < r v) :
    ∃ d, Q.IsDiscFace d ∧ S.tail d = v ∧ P.InFace d.1 z := by
  obtain ⟨d, hdv, s, ⟨hs0, hsα⟩, hτ⟩ :=
    P.exists_sector hv ((Complex.arg (z - P.pos v) : ℝ) : Real.Angle)
  subst hdv
  set ρ := ‖z - P.pos (S.tail d)‖ with hρ
  have hzd : z - P.pos (S.tail d) = ρ * unitVec (P.dir d + (s : Real.Angle)) := by
    rw [← hτ, unitVec_coe, hρ]
    push_cast
    rw [Complex.norm_mul_cos_add_sin_mul_I]
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hf : Q.IsDiscFace d := by
    by_contra hnf
    obtain ⟨j, hj, hpos⟩ := P.exists_coord_nonneg hv hnf ⟨hs0, hsα⟩
    have h := congrArg (axisCoord j) hzd
    rw [axisCoord_sub, axisCoord_ofReal_mul, hj] at h
    linarith [hin j, mul_nonneg hρ0 hpos]
  refine ⟨d, hf, rfl, (P.inFace_iff d z).2 ?_⟩
  have hn := (Q.isDiscFace_next d).2 hf
  have hnn := (Q.isDiscFace_next (next d)).2 hn
  obtain ⟨hα0, hαπ⟩ := P.angle_mem d
  have hA : 0 < P.area z d := by
    refine lt_of_le_of_ne ?_ (hz.1 d hf.1 hf.2.1).2.symm
    rw [area, hzd, P.pos_sub d hf.1 hf.2.1, cross_unitVec, add_sub_cancel_left,
      Real.Angle.sin_coe]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hρ0)
      (Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith))
  have hC : 0 < P.area z (next (next d)) := by
    refine lt_of_le_of_ne ?_ (hz.1 _ hnn.1 hnn.2.1).2.symm
    have e : P.area z (next (next d)) = cross
        (P.pos (S.head (next (next d))) - P.pos (S.tail (next (next d))))
        (z - P.pos (S.tail d)) := by
      rw [area, head_next_next]; simp only [cross, sub_re, sub_im]; ring
    have hdir := P.dir_next (next (next d)) hnn.2.1
    rw [next_next_next] at hdir
    rw [e, hzd, P.pos_sub _ hnn.1 hnn.2.1, cross_unitVec, hdir, add_assoc, add_sub_cancel_left,
      ← Real.Angle.coe_add, Real.Angle.sin_coe,
      show π - P.angle d + s = π - (P.angle d - s) by ring, Real.sin_pi_sub]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hρ0)
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hsα) (by linarith))
  refine ⟨hA, ?_, hC⟩
  have e0 := P.normSq_side hQ hf.1 hf.2.1
  have e1 := P.normSq_side hQ hn.1 hn.2.1
  have e2 := P.normSq_side hQ hnn.1 hnn.2.1
  simp only [area, show S.tail (next d) = S.head d from rfl,
    show S.head (next d) = S.third d from rfl, show S.tail (next (next d)) = S.third d from rfl,
    head_next_next] at hA hC e0 e1 e2 ⊢
  exact cross_opposite_pos (cos_mem_Icc (hQ.mem_Icc _ _)).2 (cos_mem_Icc (hQ.mem_Icc _ _)).1
    (cos_mem_Icc (hQ.mem_Icc _ _)).1 (hQ.pos _).le (hQ.pos _).le e0
    (by rw [← normSq_neg, neg_sub, e2, sideSq]; ring) e1 (P.cross_pos hQ hf) hA.le hC.le hd

/-- Every neighbourhood of a point of the closed rectangle meets the open one. -/
theorem exists_inRect {z : ℂ} (hz : ∀ j, axisCoord j z ≤ P.level j) {U : Set ℂ} (hU : IsOpen U)
    (hzU : z ∈ U) : (U ∩ {w | P.InRect w}).Nonempty := by
  let m : ℂ := ⟨(P.level 0 - P.level 2) / 2, (P.level 1 - P.level 3) / 2⟩
  have hm : ∀ j, axisCoord j m < P.level j := fun j => by
    have h0 := P.level_add_pos hQ 0
    have h1 := P.level_add_pos hQ 1
    simp only [show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl] at h0 h1
    fin_cases j <;> simp [axisCoord, m] <;> linarith
  have hc : Continuous fun ε : ℝ => z + ε * (m - z) := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 (by simpa using hzU)
  set ε := min (δ / 2) 1
  have hε0 : 0 < ε := lt_min (half_pos hδ) one_pos
  refine ⟨_, hball (show ε ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
    linarith [min_le_left (δ / 2) 1]), fun j => ?_⟩
  rw [axisCoord_add, axisCoord_ofReal_mul, axisCoord_sub]
  nlinarith [hz j, hm j, mul_pos hε0 (sub_pos.2 (hm j)),
    mul_nonneg (sub_nonneg.2 (min_le_right (δ / 2) 1)) (sub_nonneg.2 (hz j))]

omit hQ in
/-- The closed triangles of the faces in a set form a closed set. -/
theorem isClosed_faces (p : F → Prop) :
    IsClosed {z | ∃ f, p f ∧ ∀ i, 0 ≤ P.area z (f, i)} := by
  have : {z | ∃ f, p f ∧ ∀ i, 0 ≤ P.area z (f, i)} =
      ⋃ f ∈ {f | p f}, ⋂ i, {z | 0 ≤ P.area z (f, i)} := by
    ext; simp
  rw [this]
  refine (Set.toFinite _).isClosed_biUnion fun f _ => isClosed_iInter fun i =>
    isClosed_le continuous_const ?_
  unfold area cross
  fun_prop

/-- A closed set containing the triangles that meet generic points near `z` contains `z`. -/
theorem mem_of_generic {z : ℂ} (hz : ∀ j, axisCoord j z ≤ P.level j) {K U : Set ℂ}
    (hK : IsClosed K) (hU : IsOpen U) (hzU : z ∈ U)
    (h : ∀ w ∈ U, P.InRect w → P.IsGeneric w → w ∈ K) : z ∈ K := by
  by_contra hzK
  obtain ⟨w, ⟨⟨hwK, hwU⟩, hwR⟩⟩ :=
    P.exists_inRect hQ hz (hK.isOpen_compl.inter hU) ⟨hzK, hzU⟩
  obtain ⟨w', ⟨⟨hwK', hwU'⟩, hwR'⟩, hgen⟩ := P.exists_isGeneric hQ
    ((hK.isOpen_compl.inter hU).inter P.isOpen_inRect) ⟨w, ⟨hwK, hwU⟩, hwR⟩
  exact hwK' (h w' hwU' hwR' hgen)

/-- **The triangles fill the rectangle.** -/
theorem exists_discFace_of_mem {z : ℂ} (hz : ∀ j, axisCoord j z ≤ P.level j) :
    ∃ d, Q.IsDiscFace d ∧ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      z = a * P.pos (S.tail d) + b * P.pos (S.head d) + c * P.pos (S.third d) := by
  obtain ⟨f, hf, hfz⟩ := P.mem_of_generic hQ hz (P.isClosed_faces fun f => Q.IsDiscFace (f, 0))
    isOpen_univ (mem_univ z) fun w _ hw hgen => by
      obtain ⟨f, ⟨hf, hfw⟩, -⟩ := (P.existsUnique_inFace hQ hgen).1 hw
      exact ⟨f, hf, fun i => (hfw i).le⟩
  obtain ⟨a, b, c, ha, hb, hc, h1, h2, -⟩ :=
    P.weights_of_area hQ hf (hfz 0) (hfz 1) (hfz 2)
  exact ⟨(f, 0), hf, a, b, c, ha, hb, hc, h1, h2⟩

/-- **A disc away from a line does not cross it.** -/
theorem coord_add_radius_le {v : V} (hv : Q.IsDisc v) {j : Fin 4}
    (hno : ¬∃ d, S.tail d = v ∧ S.head d = Q.line j) :
    axisCoord j (P.pos v) + r v ≤ P.level j := by
  by_contra hlt
  have hcv : axisCoord j (P.pos v) < P.level j :=
    lt_of_le_of_ne (P.coord_le hQ hv j) fun h => hno ((P.coord_eq_iff hQ hv j).1 h)
  set t := P.level j - axisCoord j (P.pos v) with ht
  set q := P.pos v + t * unitVec (axisDir j) with hq
  have ht0 : 0 < t := sub_pos.2 hcv
  have hqd : dist q (P.pos v) < r v := by
    rw [hq, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg ht0.le, unitVec,
      Circle.norm_coe, mul_one]
    linarith [not_le.1 hlt]
  have hqc : ∀ k, axisCoord k q = axisCoord k (P.pos v) + t * ![1, 0, -1, 0] (j - k) := fun k => by
    rw [hq, axisCoord_add, axisCoord_ofReal_mul, axisCoord_axisDir]
  have hqj : axisCoord j q = P.level j := by
    rw [hqc, sub_self]; simp [ht]
  have hqR : ∀ k, axisCoord k q ≤ P.level k := fun k => by
    obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, (add_sub_cancel k j).symm⟩
    fin_cases i
    · simp at hqj; exact hqj.le
    · rw [hqc]; simpa using P.coord_le hQ hv k
    · rw [hqc, add_sub_cancel_left]
      have := P.coord_le hQ hv k
      simp
      linarith
    · rw [hqc]; simpa using P.coord_le hQ hv k
  let K := {z | ∃ f, (∃ i, Q.IsDiscFace (f, i) ∧ S.tail (f, i) = v) ∧
    ∀ i, 0 ≤ P.area z (f, i)}
  obtain ⟨f, ⟨i, hf, rfl⟩, hfq⟩ : q ∈ K := P.mem_of_generic hQ hqR
    (P.isClosed_faces fun f => ∃ i, Q.IsDiscFace (f, i) ∧ S.tail (f, i) = v) Metric.isOpen_ball
    (Metric.mem_ball.2 hqd) fun w hw hwR hgen => by
      obtain ⟨d, hd, hdv, hdw⟩ := P.exists_face_of_mem_disc hQ hgen hwR hv (Metric.mem_ball.1 hw)
      exact ⟨d.1, ⟨d.2, hd, hdv⟩, fun i => (hdw i).le⟩
  obtain ⟨a, b, c, ha, hb, hc, hsum, hqw, -⟩ :=
    P.weights_of_area hQ hf (hfq i) (hfq (next (f, i)).2) (hfq (next (next (f, i))).2)
  rw [hqw, axisCoord_combination] at hqj
  have ha0 : a = 0 := by
    by_contra hne
    have := mul_pos (lt_of_le_of_ne ha (Ne.symm hne)) ht0
    rw [ht] at this
    have e : (a + b + c) * P.level j = P.level j := by rw [hsum, one_mul]
    linarith [mul_nonneg hb (sub_nonneg.2 (P.coord_le hQ hf.2.1 j)),
      mul_nonneg hc (sub_nonneg.2 (P.coord_le hQ hf.2.2 j))]
  have hn := (Q.isDiscFace_next (f, i)).2 hf
  have hnn := (Q.isDiscFace_next (next (f, i))).2 hn
  have e0 := P.normSq_side hQ hf.1 hf.2.1
  have e1 := P.normSq_side hQ hn.1 hn.2.1
  have e2 := P.normSq_side hQ hnn.1 hnn.2.1
  simp only [show S.tail (next (f, i)) = S.head (f, i) from rfl,
    show S.head (next (f, i)) = S.third (f, i) from rfl,
    show S.tail (next (next (f, i))) = S.third (f, i) from rfl, head_next_next] at e0 e1 e2
  have hge := sq_le_normSq_of_one_le (cos_mem_Icc (hQ.mem_Icc _ _)).2
    (cos_mem_Icc (hQ.mem_Icc _ _)).1 (cos_mem_Icc (hQ.mem_Icc _ _)).1 (hQ.pos _).le (hQ.pos _).le
    (hQ.pos _).le e0
    (v := P.pos (S.third (f, i)) - P.pos (S.tail (f, i)))
    (by rw [← normSq_neg, neg_sub, e2, sideSq]; ring)
    (by rw [sub_sub_sub_cancel_right, e1, sideSq]) hb hc (by linarith)
  have he : (b : ℂ) * (P.pos (S.head (f, i)) - P.pos (S.tail (f, i))) +
      (c : ℂ) * (P.pos (S.third (f, i)) - P.pos (S.tail (f, i))) = q - P.pos (S.tail (f, i)) := by
    have hbc : (b : ℂ) + c = 1 := by exact_mod_cast (by linarith : b + c = 1)
    rw [hqw, ha0, ofReal_zero]
    linear_combination (-P.pos (S.tail (f, i))) * hbc
  rw [he, normSq_eq_norm_sq, ← dist_eq_norm] at hge
  nlinarith [dist_nonneg (x := q) (y := P.pos (S.tail (f, i)))]

/-- **Two discs without a common edge have disjoint interiors.** -/
theorem radius_add_le_dist {u v : V} (hu : Q.IsDisc u) (hv : Q.IsDisc v) (huv : u ≠ v)
    (hno : ∀ d, ¬(S.tail d = u ∧ S.head d = v)) :
    r u + r v ≤ dist (P.pos u) (P.pos v) := by
  by_contra hlt
  obtain ⟨w, hwu, hwv⟩ : ∃ w, w ∈ Metric.ball (P.pos u) (r u) ∧ w ∈ Metric.ball (P.pos v) (r v) :=
    Set.not_disjoint_iff.1 fun hd => hlt ((disjoint_ball_ball_iff (hQ.pos u) (hQ.pos v)).1 hd)
  let clamp : ℂ := ⟨max (-P.level 2) (min (P.level 0) w.re),
    max (-P.level 3) (min (P.level 1) w.im)⟩
  have h0 := P.level_add_pos hQ 0
  have h1 := P.level_add_pos hQ 1
  simp only [show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl] at h0 h1
  have hclamp : ∀ {x : V}, Q.IsDisc x → dist clamp (P.pos x) ≤ dist w (P.pos x) := fun {x} hx => by
    have a0 : (P.pos x).re ≤ P.level 0 := P.coord_le hQ hx 0
    have a1 : (P.pos x).im ≤ P.level 1 := P.coord_le hQ hx 1
    have a2 : -(P.pos x).re ≤ P.level 2 := P.coord_le hQ hx 2
    have a3 : -(P.pos x).im ≤ P.level 3 := P.coord_le hQ hx 3
    simp only [Complex.dist_eq_re_im]
    refine Real.sqrt_le_sqrt (add_le_add (sq_le_sq.2 ?_) (sq_le_sq.2 ?_)) <;>
    · simp only [clamp]
      rw [abs_le]
      constructor <;> grind
  have hR : ∀ j, axisCoord j clamp ≤ P.level j := fun j => by
    fin_cases j <;> simp [axisCoord, clamp] <;> grind
  have hcU : clamp ∈ Metric.ball (P.pos u) (r u) ∩ Metric.ball (P.pos v) (r v) :=
    ⟨(hclamp hu).trans_lt hwu, (hclamp hv).trans_lt hwv⟩
  obtain ⟨z, ⟨⟨hzu, hzv⟩, hzR⟩, hgen⟩ := P.exists_isGeneric hQ
    ((Metric.isOpen_ball.inter Metric.isOpen_ball).inter P.isOpen_inRect)
    (P.exists_inRect hQ hR (Metric.isOpen_ball.inter Metric.isOpen_ball) hcU)
  obtain ⟨d, hd, hdu, hdz⟩ := P.exists_face_of_mem_disc hQ hgen hzR hu hzu
  obtain ⟨e, he, hev, hez⟩ := P.exists_face_of_mem_disc hQ hgen hzR hv hzv
  obtain ⟨g, -, hg⟩ := (P.existsUnique_inFace hQ hgen).1 hzR
  have hfe : d.1 = e.1 := (hg _ ⟨(isDiscFace_iff d).1 hd, hdz⟩).trans
    (hg _ ⟨(isDiscFace_iff e).1 he, hez⟩).symm
  obtain ⟨f, i⟩ := d
  obtain ⟨f', j⟩ := e
  obtain rfl : f = f' := hfe
  have hij : i ≠ j := fun h => huv (by rw [← hdu, ← hev, h])
  obtain rfl | rfl : j = i + 1 ∨ i = j + 1 := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact hno (f, i) ⟨hdu, hev⟩
  · exact hno (S.mate (f, j)) ⟨(S.tail_mate _).trans hdu, (S.head_mate _).trans hev⟩

end RectangleLayout

end IdealQuad

end Sphere

end CirclePattern
