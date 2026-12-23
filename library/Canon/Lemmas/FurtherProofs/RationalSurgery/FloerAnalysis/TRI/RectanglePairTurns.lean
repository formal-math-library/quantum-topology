/-
Turns of maps to the circle of rectangles spliced from two triangles.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.SpliceTurns

/-!
# Turns of a pair of triangles

The class of rectangles of a pair of triangles of either kind has a rectangle whose angles, along
a map to the circle, increase between the vertices as the angles along the two triangles do, the
two meeting at the node.

## Main results

* `FloerAnalysis.HasTurns.spliceFirstPair`: the increases for a pair of the first kind.
* `FloerAnalysis.HasTurns.spliceSecondPair`: the increases for a pair of the second kind.
-/

open Complex Set Metric HeegaardFloer
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {κ : Type*} {h : κ → C(X, Circle)}
  {Ta Tb Tc Td : Set X} {x y z v w : X}

/-- Some rectangle of the class of a first pair has angles of each map `h a` whose increases from
the first vertex are those of the first triangle and, past the node, those of the first triangle to
its node and of the second one onwards.  The vertices are in the order of
`Polygon.rectangleTimes`. -/
theorem HasTurns.spliceFirstPair {c : TriangleClass Ta Tb Tc x y w}
    {c' : TriangleClass Ta Tc Td w z v} {t t' : κ → ℝ × ℝ} (hc : HasTurns h c t)
    (hc' : HasTurns h c' t') :
    ∃ (l m : ℝ) (hlm : -1 < l ∧ l < m ∧ m < 1) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u),
      rectangleClassAt hlm u hu = FloerAnalysis.spliceFirstPair c c' ∧
      ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ s, Circle.exp (Θ s) = h a (u s)) →
        ∀ (k : Fin 5) (s : closedBall (0 : ℂ) 1),
          (s : ℂ) = Complex.exp (Polygon.rectangleTimes l m k * I) →
          Θ s - Θ StripPath.bottomPoint =
            ![0, (t a).2 + (t' a).2, (t a).2 + (t' a).1, (t a).1, 0] k := by
  obtain ⟨u₁, hu₁, rfl, ht⟩ := hc
  obtain ⟨u₂, hu₂, rfl, ht'⟩ := hc'
  have N := isFirstPairNeck_standard
  have hk := (translationHeights_admissible N.mem).1
  refine ⟨0, translationHeight (1 / 2), hk, _, N.boundaryIn hu₁ hu₂ (N.fits.eq_node
    (boundaryIn_triangleBoundary.2 hu₁) (boundaryIn_triangleBoundary.2 hu₂)),
    (spliceFirstPair_eq N hu₁ hu₂).symm, fun a Θ hΘ => ?_⟩
  obtain ⟨L₁, L₂, hn, hL₁, hL₂, hdiff⟩ := Pinch.exists_angle_splice _ (h a) _ hΘ
  let p : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  -- the angles meet at the node
  have h₁ : L₁ N.neck.pinch.node₁ = L₁ StripPath.topPoint := mem_singleton_iff.1
    ((N.fits (Ta := univ) (Tb := univ) (Tc := univ) (Td := univ) (z := (0 : ℝ))
      (v := (0 : ℝ))).node₁
      ((boundaryIn_triangleBoundary.2 (isWhitneyTriangle_univ L₁ (z := p) rfl)) _
        N.neck.pinch.norm_node₁))
  have h₂ : L₂ N.neck.pinch.node₂ = L₂ StripPath.bottomPoint := mem_singleton_iff.1
    ((N.fits (Ta := univ) (Tb := univ) (Tc := univ) (Td := univ) (x := (0 : ℝ))
      (y := (0 : ℝ))).node₂
      ((boundaryIn_triangleBoundary.2 (isWhitneyTriangle_univ L₂ (z := p) rfl)) _
        N.neck.pinch.norm_node₂))
  have hnode : L₁ StripPath.topPoint = L₂ StripPath.bottomPoint := by rw [← h₁, ← h₂, hn]
  have hL := N.boundaryIn (isWhitneyTriangle_univ L₁ (z := p) rfl)
    (hnode ▸ isWhitneyTriangle_univ L₂ (z := p) rfl) hn
  obtain ⟨e₁, e₁'⟩ := Prod.ext_iff.1 (ht a L₁ hL₁ p rfl)
  obtain ⟨e₂, e₂'⟩ := Prod.ext_iff.1 (ht' a L₂ hL₂ p rfl)
  intro k s hs
  have hnorm : ‖(s : ℂ)‖ = 1 := by rw [hs, norm_exp_ofReal_mul_I]
  have hb : N.neck.pinch.splice L₁ L₂ hn StripPath.bottomPoint = L₁ StripPath.bottomPoint :=
    (hL StripPath.bottomPoint (by simp [StripPath.bottomPoint])).1 rfl
  obtain ⟨hx, hy, hz, hv, -⟩ := hL s hnorm
  rw [hdiff, hb]
  fin_cases k <;>
    simp only [Polygon.rectangleTimes, ModelDisk.exp_neg_pi_div_two_mul_I,
      ModelDisk.exp_pi_div_two_mul_I', ModelDisk.exp_three_pi_div_two_mul_I] at hs
  · rw [hx hs]; simp
  · rw [hv hs]; simp at e₁' e₂' ⊢; linarith
  · have him : (s : ℂ).im = translationHeight (1 / 2) := by
      rw [hs, exp_ofReal_mul_I_im, Real.sin_pi_sub,
        Real.sin_arcsin (by linarith [hk.1, hk.2.1]) hk.2.2.le]
    have hre : (s : ℂ).re ≤ 0 := by
      rw [hs, exp_ofReal_mul_I_re, Real.cos_pi_sub]
      linarith [Real.cos_arcsin_nonneg (translationHeight (1 / 2))]
    rw [hz hre him]; simp at e₁' e₂ ⊢; linarith
  · have him : (s : ℂ).im = 0 := by rw [hs, exp_ofReal_mul_I_im, Real.sin_pi_sub]; simp
    have hre : (s : ℂ).re ≤ 0 := by rw [hs, exp_ofReal_mul_I_re, Real.cos_pi_sub]; simp
    rw [hy hre him]; simp at e₁ ⊢; linarith
  · rw [hx hs]; simp

/-- Some rectangle of the class of a second pair has angles of each map `h a` whose increases from
the first vertex are those of the second triangle and, at the two middle vertices, those of the
second triangle to the node less those of the first one from there.  The vertices are in the order
of `Polygon.rectangleTimes`. -/
theorem HasTurns.spliceSecondPair {c : TriangleClass Tb Tc Td y z w}
    {c' : TriangleClass Ta Tb Td x w v} {t t' : κ → ℝ × ℝ} (hc : HasTurns h c t)
    (hc' : HasTurns h c' t') :
    ∃ (l m : ℝ) (hlm : -1 < l ∧ l < m ∧ m < 1) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u),
      rectangleClassAt hlm u hu = FloerAnalysis.spliceSecondPair c c' ∧
      ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ s, Circle.exp (Θ s) = h a (u s)) →
        ∀ (k : Fin 5) (s : closedBall (0 : ℂ) 1),
          (s : ℂ) = Complex.exp (Polygon.rectangleTimes l m k * I) →
          Θ s - Θ StripPath.bottomPoint =
            ![0, (t' a).2, (t' a).1 - (t a).2 + (t a).1, (t' a).1 - (t a).2, 0] k := by
  obtain ⟨u₁, hu₁, rfl, ht⟩ := hc
  obtain ⟨u₂, hu₂, rfl, ht'⟩ := hc'
  have N := isSecondPairNeck_standard
  have hk := (translationHeights_admissible N.mem).2
  refine ⟨0, translationCoheight (1 / 2), hk, _, N.boundaryIn hu₁ hu₂ (N.fits.eq_node
    (boundaryIn_triangleBoundary.2 hu₁) (boundaryIn_triangleBoundary.2 hu₂)),
    (spliceSecondPair_eq N hu₁ hu₂).symm, fun a Θ hΘ => ?_⟩
  obtain ⟨L₁, L₂, hn, hL₁, hL₂, hdiff⟩ := Pinch.exists_angle_splice _ (h a) _ hΘ
  let p : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  -- the angles meet at the node
  have h₁ : L₁ (N.neck.pinch circleI circleNegI).node₁ = L₁ StripPath.topPoint :=
    mem_singleton_iff.1 ((N.fits (Ta := univ) (Tb := univ) (Tc := univ) (Td := univ)
      (x := (0 : ℝ)) (v := (0 : ℝ))).node₁
      ((boundaryIn_triangleBoundary.2 (isWhitneyTriangle_univ L₁ (z := p) rfl)) _
        (N.neck.pinch circleI circleNegI).norm_node₁))
  have h₂ : L₂ (N.neck.pinch circleI circleNegI).node₂ = L₂ p :=
    mem_singleton_iff.1 ((N.fits (Ta := univ) (Tb := univ) (Tc := univ) (Td := univ)
      (y := (0 : ℝ)) (z := (0 : ℝ))).node₂
      ((boundaryIn_triangleBoundary.2 (isWhitneyTriangle_univ L₂ (z := p) rfl)) _
        (N.neck.pinch circleI circleNegI).norm_node₂))
  have hnode : L₁ StripPath.topPoint = L₂ p := by rw [← h₁, ← h₂, hn]
  have hL := N.boundaryIn (isWhitneyTriangle_univ L₁ (z := p) rfl)
    (hnode ▸ isWhitneyTriangle_univ L₂ (z := p) rfl) hn
  obtain ⟨e₁, e₁'⟩ := Prod.ext_iff.1 (ht a L₁ hL₁ p rfl)
  obtain ⟨e₂, e₂'⟩ := Prod.ext_iff.1 (ht' a L₂ hL₂ p rfl)
  intro k s hs
  have hnorm : ‖(s : ℂ)‖ = 1 := by rw [hs, norm_exp_ofReal_mul_I]
  have hb : (N.neck.pinch circleI circleNegI).splice L₁ L₂ hn StripPath.bottomPoint =
      L₂ StripPath.bottomPoint :=
    (hL StripPath.bottomPoint (by simp [StripPath.bottomPoint])).1 rfl
  obtain ⟨hx, hy, hz, hv, -⟩ := hL s hnorm
  rw [hdiff, hb]
  fin_cases k <;>
    simp only [Polygon.rectangleTimes, ModelDisk.exp_neg_pi_div_two_mul_I,
      ModelDisk.exp_pi_div_two_mul_I', ModelDisk.exp_three_pi_div_two_mul_I] at hs
  · rw [hx hs]; simp
  · rw [hv hs]; simp at e₂' ⊢; linarith
  · have him : (s : ℂ).im = translationCoheight (1 / 2) := by
      rw [hs, exp_ofReal_mul_I_im, Real.sin_pi_sub,
        Real.sin_arcsin (by linarith [hk.1, hk.2.1]) hk.2.2.le]
    have hre : (s : ℂ).re ≤ 0 := by
      rw [hs, exp_ofReal_mul_I_re, Real.cos_pi_sub]
      linarith [Real.cos_arcsin_nonneg (translationCoheight (1 / 2))]
    rw [hz hre him]; simp at e₁ e₁' e₂ ⊢; linarith
  · have him : (s : ℂ).im = 0 := by rw [hs, exp_ofReal_mul_I_im, Real.sin_pi_sub]; simp
    have hre : (s : ℂ).re ≤ 0 := by rw [hs, exp_ofReal_mul_I_re, Real.cos_pi_sub]; simp
    rw [hy hre him]; simp at e₁' e₂ ⊢; linarith
  · rw [hx hs]; simp

end FurtherProofs.RationalSurgery.FloerAnalysis
