import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.EdgeTurns
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.SpliceTurns
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCorners
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscs
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSubsequence

/-!
# Turns along spliced rectangles

The turns of maps to the circle between the vertices of a rectangle are recorded by the values of
their angles there, up to a common constant, as the boundary condition of a rectangle in the line
without edges.  Splicing a disc at a vertex moves the value at that vertex by the turn of the disc
and keeps the other three.

## Main definitions

* `FloerAnalysis.HasRectangleTurns`: the values of the angles at the vertices along a class.

## Main results

* `FloerAnalysis.HasRectangleTurns.spliceFirst`, `…spliceSecond`, `…spliceThird`, `…spliceLast`.
-/

open Complex Set Metric HeegaardFloer
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The boundary condition, in a type without edges, of the values `P` at the four vertices. -/
@[reducible] def vertexValues {Y : Type*} (l m : ℝ) (P : Fin 4 → Y) : closedBall (0 :
    ℂ) 1 → Set Y :=
  rectangleBoundary l m univ univ univ univ (P 0) (P 1) (P 2) (P 3)

/-- The values of a rectangle at the points of the times of the vertices. -/
theorem apply_rectangleTimes {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X}
    {l m : ℝ} (h : -1 < l ∧ l < m ∧ m < 1) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u) (k : Fin 5)
    {ζ : closedBall (0 : ℂ) 1}
    (hζ : (ζ : ℂ) = Complex.exp (Polygon.rectangleTimes l m k * Complex.I)) :
    u ζ = ![x, v, z, y, x] k := by
  have hn : ‖(ζ : ℂ)‖ = 1 := by rw [hζ, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨h1, h2, h3, h4, -⟩ := hu ζ hn
  fin_cases k <;> simp only [Polygon.rectangleTimes] at hζ
  · exact h1 (by rw [hζ, ModelDisk.exp_neg_pi_div_two_mul_I])
  · exact h4 (by rw [hζ, ModelDisk.exp_pi_div_two_mul_I'])
  · refine h3 ?_ ?_
    · rw [hζ, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
      linarith [Real.cos_arcsin_nonneg m]
    · rw [hζ, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub,
        Real.sin_arcsin (by linarith [h.1, h.2.1]) h.2.2.le]
  · refine h2 ?_ ?_
    · rw [hζ, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
      linarith [Real.cos_arcsin_nonneg l]
    · rw [hζ, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub,
        Real.sin_arcsin h.1.le (by linarith [h.2.1, h.2.2])]
  · exact h1 (by rw [hζ, ModelDisk.exp_three_pi_div_two_mul_I])

/-- A map has its own values at the vertices of the rectangle of any height. -/
theorem boundaryIn_vertexValues {Y : Type*} [TopologicalSpace Y] (c : ℝ)
    (f : C(closedBall (0 : ℂ) 1, Y)) :
    BoundaryIn (vertexValues 0 (Real.tanh (π * c)) fun k => f (rectangleVertex c k)) f := by
  intro ζ hζ
  have hat : ∀ t : ℝ, (ζ : ℂ).re ≤ 0 → (ζ : ℂ).im = Real.tanh (π * t) → ζ = heightPoint t :=
    fun t hre him => Subtype.ext <| by
      have hn : ‖(heightPoint t : ℂ)‖ = 1 ∧ (heightPoint t : ℂ).re ≤ 0 := by
        rw [heightPoint_eq_stripShift]
        refine ⟨norm_stripShift_eq t (by simp), ?_⟩
        rw [stripShift_neg_one]
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero,
          add_zero]
        exact neg_nonpos.2 (one_div_nonneg.2 (Real.cosh_pos _).le)
      have h1 := Complex.sq_norm (ζ : ℂ)
      have h2 := Complex.sq_norm (heightPoint t : ℂ)
      rw [hζ, Complex.normSq_apply, him] at h1
      rw [hn.1, Complex.normSq_apply, im_heightPoint t] at h2
      exact Complex.ext (by nlinarith [hn.2]) (him.trans (im_heightPoint t).symm)
  refine ⟨fun e => congrArg f (Subtype.ext ?_), fun hre him => congrArg f ?_,
    fun hre him => congrArg f ?_, fun e => congrArg f (Subtype.ext ?_), fun _ => mem_univ _,
    fun _ _ => mem_univ _, fun _ _ _ => mem_univ _, fun _ _ => mem_univ _⟩
  · simp [e, rectangleVertex, endVertex]
  · simpa [rectangleVertex] using hat 0 hre (by simpa using him)
  · simpa [rectangleVertex] using hat c hre him
  · simp [e, rectangleVertex, endVertex]

/-- Vertex values move with a constant. -/
theorem boundaryIn_vertexValues_add {l m : ℝ} {P : Fin 4 → ℝ}
    {L Θ : C(closedBall (0 : ℂ) 1, ℝ)} {C : ℝ} (hL : BoundaryIn (vertexValues l m P) L)
    (hΘ : ∀ w, Θ w = L w + C) : BoundaryIn (vertexValues l m fun k => P k + C) Θ := by
  intro ζ hζ
  obtain ⟨h1, h2, h3, h4, -⟩ := hL ζ hζ
  exact ⟨fun e => by rw [hΘ, h1 e], fun e e' => by rw [hΘ, h2 e e'],
    fun e e' => by rw [hΘ, h3 e e'], fun e => by rw [hΘ, h4 e], fun _ => mem_univ _,
    fun _ _ => mem_univ _, fun _ _ _ => mem_univ _, fun _ _ => mem_univ _⟩

variable {X : Type*} [TopologicalSpace X] {κ : Type*} {h : κ → C(X, Circle)}
  {Ta Tb Tc Td : Set X} {x x' y y' z z' v v' : X}

/-- Some rectangle of the class `c`, at some heights, has angles of each map `h a` whose values
at the four vertices are `θ a` up to a common constant. -/
def HasRectangleTurns (h : κ → C(X, Circle)) (c : RectangleClass Ta Tb Tc Td x y z v)
    (θ : κ → Fin 4 → ℝ) : Prop :=
  ∃ (l m : ℝ) (hlm : -1 < l ∧ l < m ∧ m < 1) (u : C(closedBall (0 : ℂ) 1, X))
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u),
    rectangleClassAt hlm u hu = c ∧
    ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ w, Circle.exp (Θ w) = h a (u w)) →
      ∃ C : ℝ, BoundaryIn (vertexValues l m fun k => θ a k + C) Θ

/-- The turns are read at any heights. -/
theorem HasRectangleTurns.exists_at {c : RectangleClass Ta Tb Tc Td x y z v} {θ : κ → Fin 4 → ℝ}
    (hc : HasRectangleTurns h c θ) {l m : ℝ} (hlm : -1 < l ∧ l < m ∧ m < 1) :
    ∃ (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u),
      rectangleClassAt hlm u hu = c ∧
      ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ w, Circle.exp (Θ w) = h a (u w)) →
        ∃ C : ℝ, BoundaryIn (vertexValues l m fun k => θ a k + C) Θ := by
  obtain ⟨l₀, m₀, h₀, u, hu, rfl, ht⟩ := hc
  obtain ⟨p, hp⟩ := exists_isRectangleMap hlm h₀
  refine ⟨u.comp p, hp.boundaryIn_comp hu, rectangleClassAt_comp hlm h₀ hp hu, fun a Θ hΘ => ?_⟩
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨Λ, hΛ⟩ := Bubble.exists_angle_closedBall ((h a).comp u)
  obtain ⟨C, hC⟩ := ht a Λ hΛ
  have heq := Bubble.sub_eq_sub_of_exp_eq Θ.continuous (Λ.comp p).continuous
    (fun w => (hΘ w).trans (hΛ (p w)).symm)
  let o : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  refine ⟨C + (Θ o - Λ (p o)), ?_⟩
  simpa only [add_assoc] using boundaryIn_vertexValues_add (P := fun k => θ a k + C)
    (hp.boundaryIn_comp hC) (Θ := Θ) (C := Θ o - Λ (p o)) fun w => by
      have := heq w o
      simp only [ContinuousMap.comp_apply] at this ⊢
      linarith

/-- An angle is a disc in the line between its values at the ends. -/
theorem boundaryIn_discBoundary_univ (L : C(closedBall (0 : ℂ) 1, ℝ)) :
    BoundaryIn (discBoundary univ univ (L StripPath.bottomPoint) (L StripPath.topPoint)) L :=
  boundaryIn_discBoundary.2 (isWhitneyDisk_univ L)

/-- An angle along a spliced map differs from one spliced from angles along the parts by a
constant. -/
theorem Pinch.exists_angle_splice_add (P : Pinch) (g : C(X, Circle))
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)} (hn : u₁ P.node₁ = u₂ P.node₂)
    {Θ : C(closedBall (0 : ℂ) 1, ℝ)} (hΘ : ∀ w, Circle.exp (Θ w) = g (P.splice u₁ u₂ hn w)) :
    ∃ (L₁ L₂ : C(closedBall (0 : ℂ) 1, ℝ)) (hL : L₁ P.node₁ = L₂ P.node₂) (C : ℝ),
      (∀ w, Circle.exp (L₁ w) = g (u₁ w)) ∧ (∀ w, Circle.exp (L₂ w) = g (u₂ w)) ∧
      ∀ w, Θ w = P.splice L₁ L₂ hL w + C := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨L₁, h₁'⟩ := Bubble.exists_angle_closedBall (g.comp u₁)
  obtain ⟨Λ, hΛ'⟩ := Bubble.exists_angle_closedBall (g.comp u₂)
  have h₁ : ∀ w, Circle.exp (L₁ w) = g (u₁ w) := h₁'
  have hΛ : ∀ w, Circle.exp (Λ w) = g (u₂ w) := hΛ'
  obtain ⟨L₂, h₂, hL⟩ : ∃ L₂ : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ w, Circle.exp (L₂ w) = g (u₂ w)) ∧ L₁ P.node₁ = L₂ P.node₂ := by
    refine ⟨Λ + ContinuousMap.const _ (L₁ P.node₁ - Λ P.node₂), fun w => ?_, by simp⟩
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply, Circle.exp_add, Circle.exp_sub,
      h₁, hΛ w, hΛ P.node₂, hn, div_self', mul_one]
  have key : ∀ w, Circle.exp (P.splice L₁ L₂ hL w) = g (P.splice u₁ u₂ hn w) := fun w => by
    simp only [Pinch.splice, ContinuousMap.coe_mk]
    split_ifs <;> simp only [h₁, h₂]
  have hd := Bubble.sub_eq_sub_of_exp_eq Θ.continuous (P.splice L₁ L₂ hL).continuous
    (fun w => (hΘ w).trans (key w).symm)
  exact ⟨L₁, L₂, hL, Θ P.node₁ - P.splice L₁ L₂ hL P.node₁, h₁, h₂, fun w => by
    linarith [hd w P.node₁]⟩

section Splices

variable {d : C(closedBall (0 : ℂ) 1, X)} {p : κ → ℝ}
  (hp : ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ w, Circle.exp (Θ w) = h a (d w)) →
    Θ StripPath.topPoint - Θ StripPath.bottomPoint = p a)

include hp

/-- A class spliced at its first vertex with a disc whose angles increase by `p`. -/
theorem HasRectangleTurns.spliceFirst {c : RectangleClass Ta Tb Tc Td x' y z v}
    {θ : κ → Fin 4 → ℝ} (hc : HasRectangleTurns h c θ) (hd : IsWhitneyDisk Ta Tb x x' d) :
    HasRectangleTurns h (spliceRectangleFirst (Quot.mk _ ⟨d, hd⟩) c)
      fun a => ![θ a 0 - p a, θ a 1, θ a 2, θ a 3] := by
  obtain ⟨u, hu, rfl, ht⟩ := hc.exists_at standardHeights
  have hl : ∀ t ∈ Icc (-1 / 2 : ℝ) 1,
      (ShiftProfile.rampUp (-3 / 4) (-1 / 2) (by norm_num) (by norm_num)).toFun t = 0 :=
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1
  refine ⟨_, _, standardHeights, _, _,
    (spliceRectangleFirst_eq isIncomingNeck_rectangle standardHeights hl hd hu).symm,
    fun a Θ hΘ => ?_⟩
  obtain ⟨L₁, L₂, hn, C', hL₁, hL₂, hΘ'⟩ := Pinch.exists_angle_splice_add _ (h a) _ hΘ
  obtain ⟨C, hC⟩ := ht a L₂ hL₂
  have b₁ := boundaryIn_discBoundary_univ L₁
  -- the angles meet at the node
  have hnode : L₁ StripPath.topPoint = θ a 0 + C := by
    have e₁ : L₁ _ = L₁ StripPath.topPoint := mem_singleton_iff.1
      ((isIncomingNeck_rectangle.fits_rectangle_first (Tc := (univ : Set ℝ)) (Td := univ)
        (y := (0 : ℝ)) (z := 0) (v := 0) standardHeights.2.1.le hl).node₁
          (b₁ _ (isIncomingNeck_rectangle.pinch 1 1).norm_node₁))
    have e₂ : L₂ _ = θ a 0 + C := mem_singleton_iff.1
      ((isIncomingNeck_rectangle.fits_rectangle_first (x := (0 : ℝ)) standardHeights.2.1.le
        hl).node₂
          (hC _ (isIncomingNeck_rectangle.pinch 1 1).norm_node₂))
    rw [← e₁, hn, e₂]
  rw [hnode] at b₁
  have hfit := isIncomingNeck_rectangle.fits_rectangle_first (x := L₁ StripPath.bottomPoint)
    (Ta := (univ : Set ℝ)) (Tb := univ) (Tc := univ) (Td := univ) (x' := θ a 0 + C)
    (y := θ a 1 + C) (z := θ a 2 + C) (v := θ a 3 + C) standardHeights.2.1.le hl
  have hb := boundaryIn_vertexValues_add
    (P := ![L₁ StripPath.bottomPoint, θ a 1 + C, θ a 2 + C, θ a 3 + C])
    (Pinch.boundaryIn_splice (h := hn) b₁ hC hfit.lower hfit.upper) hΘ'
  refine ⟨C + C', ?_⟩
  convert hb using 2
  funext k
  fin_cases k <;> simp <;> linarith [hp a L₁ hL₁]

/-- A class spliced at its second vertex with a disc whose angles increase by `p`. -/
theorem HasRectangleTurns.spliceSecond {c : RectangleClass Ta Tb Tc Td x y' z v}
    {θ : κ → Fin 4 → ℝ} (hc : HasRectangleTurns h c θ) (hd : IsWhitneyDisk Tb Tc y y' d) :
    HasRectangleTurns h (spliceRectangleSecond (Quot.mk _ ⟨d, hd⟩) c)
      fun a => ![θ a 0, θ a 1 - p a, θ a 2, θ a 3] := by
  obtain ⟨u, hu, rfl, ht⟩ := hc.exists_at (l := 0) (m := 3 / 5) (by norm_num)
  have hl : ∀ t ∈ Icc (-(4 / 5) : ℝ) 1,
      (ShiftProfile.rampUp (-9 / 10) (-4 / 5) (by norm_num) (by norm_num)).toFun t = 0 :=
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])
  refine ⟨_, _, _, _, _, (spliceRectangleSecond_eq isIncomingNeck_side (n := 4 / 5) (by norm_num)
    (by norm_num) (by norm_num) hl hd hu).symm, fun a Θ hΘ => ?_⟩
  obtain ⟨L₁, L₂, hn, C', hL₁, hL₂, hΘ'⟩ := Pinch.exists_angle_splice_add _ (h a) _ hΘ
  obtain ⟨C, hC⟩ := ht a L₂ hL₂
  have b₁ := boundaryIn_discBoundary_univ L₁
  have hf : ∀ {p p' q r s : ℝ}, (isIncomingNeck_side.pinch circleI circleNegI).Fits
      (discBoundary univ univ p p') (rectangleBoundary 0 (3 / 5) univ univ univ univ q p' r s)
      (rectangleBoundary 0 (3 / 5) univ univ univ univ q p r s) p' := fun {_ _ _ _ _} =>
    isIncomingNeck_side.fits_rectangle_second (n := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) hl
  -- the angles meet at the node
  have hnode : L₁ StripPath.topPoint = θ a 1 + C := by
    have e₁ : L₁ _ = L₁ StripPath.topPoint := mem_singleton_iff.1
      ((hf (q := 0) (r := 0) (s := 0)).node₁
        (b₁ _ (isIncomingNeck_side.pinch circleI circleNegI).norm_node₁))
    have e₂ : L₂ _ = θ a 1 + C := mem_singleton_iff.1
      ((hf (p := 0)).node₂ (hC _ (isIncomingNeck_side.pinch circleI circleNegI).norm_node₂))
    rw [← e₁, hn, e₂]
  rw [hnode] at b₁
  have hb := boundaryIn_vertexValues_add
    (P := ![θ a 0 + C, L₁ StripPath.bottomPoint, θ a 2 + C, θ a 3 + C])
    (Pinch.boundaryIn_splice (h := hn) b₁ hC hf.lower hf.upper) hΘ'
  refine ⟨C + C', ?_⟩
  convert hb using 2
  funext k
  fin_cases k <;> simp <;> linarith [hp a L₁ hL₁]

/-- A class spliced at its third vertex with a disc whose angles increase by `p`. -/
theorem HasRectangleTurns.spliceThird {c : RectangleClass Ta Tb Tc Td x y z' v}
    {θ : κ → Fin 4 → ℝ} (hc : HasRectangleTurns h c θ) (hd : IsWhitneyDisk Tc Td z z' d) :
    HasRectangleTurns h (spliceRectangleThird (Quot.mk _ ⟨d, hd⟩) c)
      fun a => ![θ a 0, θ a 1, θ a 2 - p a, θ a 3] := by
  obtain ⟨u, hu, rfl, ht⟩ := hc.exists_at (l := -(3 / 5)) (m := 0) (by norm_num)
  have hl : ∀ t ∈ Icc (-(4 / 5) : ℝ) 1,
      (ShiftProfile.rampUp (-9 / 10) (-4 / 5) (by norm_num) (by norm_num)).toFun t = 0 :=
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])
  refine ⟨_, _, _, _, _, (spliceRectangleThird_eq isIncomingNeck_side (n := 4 / 5) (by norm_num)
    (by norm_num) (by norm_num) hl hd hu).symm, fun a Θ hΘ => ?_⟩
  obtain ⟨L₁, L₂, hn, C', hL₁, hL₂, hΘ'⟩ := Pinch.exists_angle_splice_add _ (h a) _ hΘ
  obtain ⟨C, hC⟩ := ht a L₂ hL₂
  have b₁ := boundaryIn_discBoundary_univ L₁
  have hf : ∀ {p p' q r s : ℝ}, (isIncomingNeck_side.pinch circleI circleNegI).Fits
      (discBoundary univ univ p p') (rectangleBoundary (-(3 / 5)) 0 univ univ univ univ q r p' s)
      (rectangleBoundary (-(3 / 5)) 0 univ univ univ univ q r p s) p' := fun {_ _ _ _ _} =>
    isIncomingNeck_side.fits_rectangle_third (n := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) hl
  -- the angles meet at the node
  have hnode : L₁ StripPath.topPoint = θ a 2 + C := by
    have e₁ : L₁ _ = L₁ StripPath.topPoint := mem_singleton_iff.1
      ((hf (q := 0) (r := 0) (s := 0)).node₁
        (b₁ _ (isIncomingNeck_side.pinch circleI circleNegI).norm_node₁))
    have e₂ : L₂ _ = θ a 2 + C := mem_singleton_iff.1
      ((hf (p := 0)).node₂ (hC _ (isIncomingNeck_side.pinch circleI circleNegI).norm_node₂))
    rw [← e₁, hn, e₂]
  rw [hnode] at b₁
  have hb := boundaryIn_vertexValues_add
    (P := ![θ a 0 + C, θ a 1 + C, L₁ StripPath.bottomPoint, θ a 3 + C])
    (Pinch.boundaryIn_splice (h := hn) b₁ hC hf.lower hf.upper) hΘ'
  refine ⟨C + C', ?_⟩
  convert hb using 2
  funext k
  fin_cases k <;> simp <;> linarith [hp a L₁ hL₁]

/-- A class spliced at its last vertex with a disc whose angles increase by `p`. -/
theorem HasRectangleTurns.spliceLast {c : RectangleClass Ta Tb Tc Td x y z v'}
    {θ : κ → Fin 4 → ℝ} (hc : HasRectangleTurns h c θ) (hd : IsWhitneyDisk Ta Td v' v d) :
    HasRectangleTurns h (spliceRectangleLast c (Quot.mk _ ⟨d, hd⟩))
      fun a => ![θ a 0, θ a 1, θ a 2, θ a 3 + p a] := by
  obtain ⟨u, hu, rfl, ht⟩ := hc.exists_at standardHeights
  have hm : ∀ t ∈ Icc (-1 : ℝ) (1 / 2),
      (ShiftProfile.rampDown (1 / 2) (3 / 4) (by norm_num) (by norm_num)).toFun t = 0 :=
    fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2
  refine ⟨_, _, standardHeights, _, _,
    (spliceRectangleLast_eq isOutgoingNeck_rectangle standardHeights hm hu hd).symm,
    fun a Θ hΘ => ?_⟩
  obtain ⟨L₂, L₁, hn, C', hL₂, hL₁, hΘ'⟩ := Pinch.exists_angle_splice_add _ (h a) _ hΘ
  obtain ⟨C, hC⟩ := ht a L₂ hL₂
  have b₁ := boundaryIn_discBoundary_univ L₁
  have hf : ∀ {p p' q r s : ℝ}, isOutgoingNeck_rectangle.pinch.Fits
      (rectangleBoundary (-1 / 2) (1 / 2) univ univ univ univ q r s p)
      (discBoundary univ univ p p')
      (rectangleBoundary (-1 / 2) (1 / 2) univ univ univ univ q r s p') p := fun {_ _ _ _ _} =>
    isOutgoingNeck_rectangle.fits_rectangle_last standardHeights.2.1.le hm
  -- the angles meet at the node
  have hnode : L₁ StripPath.bottomPoint = θ a 3 + C := by
    have e₁ : L₁ _ = L₁ StripPath.bottomPoint := mem_singleton_iff.1
      ((hf (q := 0) (r := 0) (s := 0)).node₂ (b₁ _ isOutgoingNeck_rectangle.pinch.norm_node₂))
    have e₂ : L₂ _ = θ a 3 + C := mem_singleton_iff.1
      ((hf (p' := 0)).node₁ (hC _ isOutgoingNeck_rectangle.pinch.norm_node₁))
    rw [← e₁, ← hn, e₂]
  rw [hnode] at b₁
  have hb := boundaryIn_vertexValues_add
    (P := ![θ a 0 + C, θ a 1 + C, θ a 2 + C, L₁ StripPath.topPoint])
    (Pinch.boundaryIn_splice (h := hn) hC b₁ hf.lower hf.upper) hΘ'
  refine ⟨C + C', ?_⟩
  convert hb using 2
  funext k
  fin_cases k <;> simp <;> linarith [hp a L₁ hL₁]

end Splices

end FurtherProofs.RationalSurgery.FloerAnalysis
