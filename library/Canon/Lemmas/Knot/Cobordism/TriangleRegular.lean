/-
General position of the links in which a strand is moved across a crossing.
-/
import Canon.Lemmas.Knot.Cobordism.TriangleFamily
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.Knot.Cobordism.StepTime

/-!
# The strand moved across a crossing is in general position except at one time

For `0 ≤ κ ≤ 1` the vertical projection of the link `Knot.triLink κ` consists of two unit circles,
which meet at the points `(3/5, 4/5)` and `(3/5, -4/5)`, and of a third curve whose flat lower
part, on the line of height `3/5`, has its middle raised to the height `3/5 + (9/25) κ`.  The
third curve meets each circle in two points, at which it is horizontal: one on the flat part away
from the bump and one on the top of the bump.  So the three curves are transversal to one another,
and they have a triple point exactly when the top of the bump passes through the point
`(3/5, 4/5)`, that is for `κ = 5/9`.

So, along the family `Knot.triFamily`, the link projects to a plane diagram at every time except
at the one time at which the smooth step of the family takes the value `5/9`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

open Diagram Diagram.Witness

/-! ### The third plane curve -/

/-- The third plane curve under the link `triLink κ`: its flat lower part lies on the line of
height `3/5`, with a bump of height `(9/25) κ` in the middle. -/
def triMixC (κ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  planeCurve (fun u => 3 / 5 + 2 * Real.sin u) (fun u => triMixY κ (Real.cos u))

/-- The three plane curves under the link `triLink κ`. -/
def triPlaneCurve (κ : ℝ) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := ![triA, triB, triMixC κ]

/-- Seen from above, the link `triLink κ` is the triple of plane curves `triPlaneCurve κ`. -/
theorem vertProj_triLink (κ : ℝ) (i : Fin 3) (s : ℝ) :
    vertProj (triLink κ i s) = triPlaneCurve κ i s := by
  fin_cases i
  · show vertProj (triLevelPoint 0 (3 / 5) (-4 / 5) 0 _ s) = triA s
    rw [vertProj_triLevelPoint, triA_apply]
    congr 2
    ring
  · show vertProj (triLevelPoint (6 / 5) (-3 / 5) (-4 / 5) 3 _ s) = triB s
    rw [vertProj_triLevelPoint, triB_apply]
    congr 2
    ring
  · show vertProj (triLevelPoint (3 / 5) 0 2 6 (triMixY κ (Real.cos s)) s) = triMixC κ s
    rw [vertProj_triLevelPoint]
    show _ = !₂[3 / 5 + 2 * Real.sin s, triMixY κ (Real.cos s)]
    congr 2
    ring

/-- Where `c ≤ 39/40` the height of the third curve is that of the curve without bump. -/
theorem triMixY_eq_triY (κ : ℝ) {c : ℝ} (h : c ≤ 39 / 40) : triMixY κ c = triY false c := by
  rw [triMixY_of_le κ h, triMixY_zero]

/-- Where `49/50 ≤ c` the height of the third curve is the height `3/5 + (9/25) κ` of the top
of the bump. -/
theorem triMixY_of_ge (κ : ℝ) {c : ℝ} (h : 49 / 50 ≤ c) : triMixY κ c = 3 / 5 + 9 / 25 * κ := by
  have h1 : Real.smoothTransition (200 * c - 195) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (3 - 5 * c) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [triMixY, h1, h2]
  ring

/-- The height of the third curve is a smooth function. -/
theorem contDiff_triMixY (κ : ℝ) : ContDiff ℝ ∞ (triMixY κ) :=
  contDiff_triMixY_comp contDiff_const contDiff_id

/-- Below `39/40` the height of the third curve has the derivative of the height without
bump. -/
theorem deriv_triMixY_of_lt (κ : ℝ) {c : ℝ} (h : c < 39 / 40) :
    deriv (triMixY κ) c = deriv (triY false) c := by
  have he : triMixY κ =ᶠ[𝓝 c] triY false := by
    filter_upwards [gt_mem_nhds h] with x hx
    exact triMixY_eq_triY κ hx.le
  exact he.deriv_eq

/-- Above `49/50`, on the top of the bump, the height of the third curve has derivative zero. -/
theorem deriv_triMixY_of_gt (κ : ℝ) {c : ℝ} (h : 49 / 50 < c) : deriv (triMixY κ) c = 0 := by
  have he : triMixY κ =ᶠ[𝓝 c] fun _ => 3 / 5 + 9 / 25 * κ := by
    filter_upwards [lt_mem_nhds h] with x hx
    exact triMixY_of_ge κ hx.le
  rw [he.deriv_eq]
  exact deriv_const c _

/-- For `0 ≤ κ ≤ 1` the height of the third curve at a positive `c` is less than `6/5 + c`, its
height at `-c`. -/
theorem triMixY_lt {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {c : ℝ} (hc : 0 < c) :
    triMixY κ c < 6 / 5 + c := by
  rcases le_or_gt c (3 / 5) with h | h
  · rw [triMixY_eq_triY κ (by linarith)]
    exact triY_lt false hc
  · have := (triMixY_mem h0 h1 h.le).2
    linarith

/-- The velocity of the third plane curve. -/
theorem deriv_triMixC (κ u : ℝ) :
    deriv (triMixC κ) u = !₂[2 * Real.cos u, deriv (triMixY κ) (Real.cos u) * -Real.sin u] := by
  have h1 : HasDerivAt (fun u => 3 / 5 + 2 * Real.sin u) (2 * Real.cos u) u :=
    ((Real.hasDerivAt_sin u).const_mul (2 : ℝ)).const_add (3 / 5)
  have hY : HasDerivAt (triMixY κ) (deriv (triMixY κ) (Real.cos u)) (Real.cos u) :=
    ((contDiff_triMixY κ).differentiable (by simp)).differentiableAt.hasDerivAt
  exact deriv_planeCurve h1 (hY.comp u (Real.hasDerivAt_cos u))

/-- The velocity of the third plane curve vanishes nowhere. -/
theorem deriv_triMixC_ne_zero (κ u : ℝ) : deriv (triMixC κ) u ≠ 0 := by
  rw [deriv_triMixC]
  by_cases h : Real.cos u = 0
  · refine mk_ne_zero (Or.inr ?_)
    rw [h, deriv_triMixY_of_lt κ (by norm_num), deriv_triY_of_lt false (by norm_num)]
    intro h0
    have hsq := Real.sin_sq_add_cos_sq u
    have h1 : Real.sin u = 0 := by linarith
    rw [h, h1] at hsq
    norm_num at hsq
  · exact mk_ne_zero (Or.inl (mul_ne_zero two_ne_zero h))

/-- For `0 ≤ κ ≤ 1` the third plane curve is injective on the circle. -/
theorem triMixC_eq {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {s t : ℝ} (h : triMixC κ s = triMixC κ t) :
    Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  rw [triMixC, planeCurve_eq_iff] at h
  obtain ⟨hx, hy⟩ := h
  have hs : Real.sin s = Real.sin t := by linarith
  refine ⟨hs, ?_⟩
  have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq s
    have e2 := Real.sin_sq_add_cos_sq t
    rw [hs] at e1
    linarith
  have hcc : (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) = 0 := by nlinarith
  rcases mul_eq_zero.1 hcc with h | h
  · linarith
  · -- opposite cosines: the point with positive cosine is lower than the other one
    have ht : Real.cos t = -Real.cos s := by linarith
    rcases lt_trichotomy (Real.cos s) 0 with hc | hc | hc
    · have h3 := triMixY_lt h0 h1 (c := Real.cos t) (by linarith)
      have h4 : triMixY κ (Real.cos s) = 6 / 5 - Real.cos s := by
        rw [triMixY_eq_triY κ (by linarith), triY_of_le false (by linarith)]
      linarith
    · linarith
    · have h3 := triMixY_lt h0 h1 hc
      have h4 : triMixY κ (Real.cos t) = 6 / 5 - Real.cos t := by
        rw [triMixY_eq_triY κ (by linarith), triY_of_le false (by linarith)]
      linarith

/-! ### The crossings of the third curve with the two circles -/

/-- For `0 ≤ κ ≤ 1`, at a common point of the first circle and of the third curve the third curve
is horizontal and runs to the right, the point does not lie on the axis `x = 0`, and it is either
the point `(-4/5, 3/5)` of the flat part or a point of the top of the bump. -/
theorem triA_eq_triMixC {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {s u : ℝ}
    (h : triA s = triMixC κ u) :
    0 < Real.cos u ∧ deriv (triMixY κ) (Real.cos u) = 0 ∧ 3 / 5 + 2 * Real.sin u ≠ 0 ∧
      (Real.sin u = -7 / 10 ∨ triMixY κ (Real.cos u) = 3 / 5 + 9 / 25 * κ) := by
  have hu := Real.sin_sq_add_cos_sq u
  rcases le_or_gt (Real.cos u) (39 / 40) with hc | hc
  · -- off the bump the curve is the curve without bump
    have h' : triA s = triC false u := by
      rw [h]
      exact planeCurve_eq_iff.2 ⟨rfl, triMixY_eq_triY κ hc⟩
    rcases (triA_eq_triC_iff false).1 h' with ⟨-, -, -, h3, h4⟩ | ⟨he, -⟩ | ⟨-, -, h3, h4⟩
    · exfalso
      rw [h3] at hu
      nlinarith
    · exact absurd he (by decide)
    · have h35 : 3 / 5 < Real.cos u := by
        rw [h3] at hu
        nlinarith
      have h39 : Real.cos u < 39 / 40 := by
        rw [h3] at hu
        nlinarith
      refine ⟨h4, ?_, by rw [h3]; norm_num, Or.inl h3⟩
      rw [deriv_triMixY_of_lt κ h39, deriv_triY_of_flat false h35 (Or.inl rfl)]
  · -- on the bump the point lies on its top
    have hs := Real.sin_sq_add_cos_sq s
    rw [triA, triMixC, planeCurve_eq_iff] at h
    obtain ⟨hx, hy⟩ := h
    have hXY : (3 / 5 + 2 * Real.sin u) ^ 2 + triMixY κ (Real.cos u) ^ 2 = 1 := by
      rw [← hx, ← hy]
      linear_combination hs
    obtain ⟨hY1, hY2⟩ := triMixY_mem h0 h1 (c := Real.cos u) (by linarith)
    have hsin2 : Real.sin u ^ 2 < 79 / 1600 := by
      nlinarith [mul_pos (sub_pos.2 hc) (by linarith : 0 < Real.cos u + 39 / 40)]
    have hX0 : 0 < 3 / 5 + 2 * Real.sin u := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith [mul_nonneg (by linarith : 0 ≤ -3 / 10 - Real.sin u)
        (by linarith : 0 ≤ 3 / 10 - Real.sin u)]
    have hXlo : 7 / 25 ≤ 3 / 5 + 2 * Real.sin u := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [mul_nonneg (sub_nonneg.2 hY2)
        (by linarith : 0 ≤ 24 / 25 + triMixY κ (Real.cos u))]
    have hXhi : 3 / 5 + 2 * Real.sin u ≤ 4 / 5 := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [mul_nonneg (sub_nonneg.2 hY1)
        (by linarith : 0 ≤ triMixY κ (Real.cos u) + 3 / 5)]
    have hσ2 : Real.sin u ^ 2 ≤ 16 / 625 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ Real.sin u + 4 / 25)
        (by linarith : 0 ≤ 4 / 25 - Real.sin u)]
    have hc' : 49 / 50 < Real.cos u := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith [mul_nonneg (sub_nonneg.2 hle) (by linarith : 0 ≤ Real.cos u + 49 / 50)]
    exact ⟨by linarith, deriv_triMixY_of_gt κ hc', hX0.ne', Or.inr (triMixY_of_ge κ hc'.le)⟩

/-- The reflection in the line `x = 3/5` exchanges the two circles and preserves the third
curve. -/
theorem triB_eq_triMixC_iff_neg (κ : ℝ) {t u : ℝ} :
    triB t = triMixC κ u ↔ triA (-t) = triMixC κ (-u) := by
  rw [triA, triB, triMixC, planeCurve_eq_iff, planeCurve_eq_iff]
  simp only [Real.cos_neg, Real.sin_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For `0 ≤ κ ≤ 1` the first circle and the third curve cross transversally. -/
theorem planeDet_deriv_triA_triMixC_ne_zero {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {s u : ℝ}
    (h : triA s = triMixC κ u) : planeDet (deriv triA s) (deriv (triMixC κ) u) ≠ 0 := by
  obtain ⟨hc, hd, hX, -⟩ := triA_eq_triMixC h0 h1 h
  rw [triA, triMixC, planeCurve_eq_iff] at h
  obtain ⟨hx, -⟩ := h
  rw [deriv_triA, deriv_triMixC, hd, zero_mul, planeDet_mk]
  intro h0'
  have h2 : (3 / 5 + 2 * Real.sin u) * Real.cos u = 0 := by
    rw [← hx]
    linarith
  rcases mul_eq_zero.1 h2 with h | h
  · exact hX h
  · exact hc.ne' h

/-- For `0 ≤ κ ≤ 1` the second circle and the third curve cross transversally. -/
theorem planeDet_deriv_triB_triMixC_ne_zero {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {t u : ℝ}
    (h : triB t = triMixC κ u) : planeDet (deriv triB t) (deriv (triMixC κ) u) ≠ 0 := by
  obtain ⟨hc, hd, hX, -⟩ := triA_eq_triMixC h0 h1 ((triB_eq_triMixC_iff_neg κ).1 h)
  rw [Real.cos_neg] at hc hd
  rw [Real.sin_neg] at hX
  rw [triB, triMixC, planeCurve_eq_iff] at h
  obtain ⟨hx, -⟩ := h
  rw [deriv_triB, deriv_triMixC, hd, zero_mul, planeDet_mk]
  intro h0'
  have h2 : (3 / 5 + 2 * -Real.sin u) * Real.cos u = 0 := by
    have h3 : 3 / 5 + 2 * -Real.sin u = 3 / 5 * Real.cos t + 4 / 5 * Real.sin t := by linarith
    rw [h3]
    linarith
  rcases mul_eq_zero.1 h2 with h | h
  · exact hX h
  · exact hc.ne' h

/-- For `0 ≤ κ ≤ 1` other than `5/9`, no point lies on all three curves. -/
theorem triPlaneCurve_no_common {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hκ : κ ≠ 5 / 9) (s t u : ℝ)
    (hAB : triA s = triB t) (hAC : triA s = triMixC κ u) : False := by
  obtain ⟨-, -, -, hcase⟩ := triA_eq_triMixC h0 h1 hAC
  rw [triA, triMixC, planeCurve_eq_iff] at hAC
  obtain ⟨hx, hy⟩ := hAC
  rcases triA_eq_triB_iff.1 hAB with ⟨a, b, -, -⟩ | ⟨a, b, -, -⟩
  · rw [a, b] at hx hy
    rcases hcase with hsin | hY
    · rw [hsin] at hx
      norm_num at hx
    · rw [hY] at hy
      apply hκ
      linarith
  · rw [a, b] at hx hy
    rcases hcase with hsin | hY
    · rw [hsin] at hx
      norm_num at hx
    · rw [hY] at hy
      linarith

/-! ### General position -/

/-- For `0 ≤ κ ≤ 1` each of the three plane curves is injective on the circle. -/
theorem triPlaneCurve_eq_self {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (i : Fin 3) (s t : ℝ)
    (h : triPlaneCurve κ i s = triPlaneCurve κ i t) :
    Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  fin_cases i
  · exact triA_eq_iff.1 h
  · exact triB_eq_iff.1 h
  · exact triMixC_eq h0 h1 h

/-- For `0 ≤ κ ≤ 1` two different parameter points with the same image lie on different
curves. -/
theorem triPlaneCurve_ne_of_crossing {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {i j : Fin 3} {s t : ℝ}
    (h : triPlaneCurve κ i s = triPlaneCurve κ j t) (hne : ¬ SameParam i j s t) : i ≠ j := by
  rintro rfl
  exact hne (sameParam_iff_sin_cos.2 ⟨rfl, triPlaneCurve_eq_self h0 h1 i s t h⟩)

/-- For `0 ≤ κ ≤ 1` the link `triLink κ` is in general position, its vertical projection being a
plane diagram, exactly when `κ` is not `5/9`: for `κ = 5/9` the three projected curves pass
through the point `(3/5, 4/5)`. -/
theorem exists_isProjectionOf_triLink_iff {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    (∃ D : PlaneDiagram 3, D.IsProjectionOf (triLink κ)) ↔ κ ≠ 5 / 9 := by
  rw [exists_isProjectionOf_iff (triLink κ) (triPlaneCurve κ) (vertProj_triLink κ)]
  constructor
  · rintro ⟨-, -, h3⟩ rfl
    have eAB : triPlaneCurve (5 / 9) 0 0 = triPlaneCurve (5 / 9) 1 0 :=
      triA_eq_triB_iff.2 (Or.inl ⟨Real.cos_zero, Real.sin_zero, Real.cos_zero, Real.sin_zero⟩)
    have eBC : triPlaneCurve (5 / 9) 1 0 = triPlaneCurve (5 / 9) 2 0 := by
      show triB 0 = triMixC (5 / 9) 0
      rw [triB, triMixC, planeCurve_eq_iff]
      simp only [Real.cos_zero, Real.sin_zero]
      rw [triMixY_of_ge _ (by norm_num)]
      constructor <;> norm_num
    rcases h3 0 1 2 0 0 0 eAB eBC with h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · intro hκ
    refine ⟨fun i t => ?_, fun i j s t h ne => ?_, fun i j k s t u h h' => ?_⟩
    · fin_cases i
      · exact deriv_triCurve_ne_zero false 0 t
      · exact deriv_triCurve_ne_zero false 1 t
      · exact deriv_triMixC_ne_zero κ t
    · have hij := triPlaneCurve_ne_of_crossing h0 h1 h ne
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · exact planeDet_deriv_triA_triB_ne_zero h
      · exact planeDet_deriv_triA_triMixC_ne_zero h0 h1 h
      · show planeDet (deriv triB s) (deriv triA t) ≠ 0
        rw [planeDet_swap]
        exact neg_ne_zero.2 (planeDet_deriv_triA_triB_ne_zero h.symm)
      · exact planeDet_deriv_triB_triMixC_ne_zero h0 h1 h
      · show planeDet (deriv (triMixC κ) s) (deriv triA t) ≠ 0
        rw [planeDet_swap]
        exact neg_ne_zero.2 (planeDet_deriv_triA_triMixC_ne_zero h0 h1 h.symm)
      · show planeDet (deriv (triMixC κ) s) (deriv triB t) ≠ 0
        rw [planeDet_swap]
        exact neg_ne_zero.2 (planeDet_deriv_triB_triMixC_ne_zero h0 h1 h.symm)
    · by_contra hcon
      rw [not_or, not_or] at hcon
      have hij := triPlaneCurve_ne_of_crossing h0 h1 h hcon.1
      have hjk := triPlaneCurve_ne_of_crossing h0 h1 h' hcon.2.1
      have hik := triPlaneCurve_ne_of_crossing h0 h1 (h.trans h') hcon.2.2
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | exact hij rfl | exact hjk rfl | exact hik rfl | skip
      · exact triPlaneCurve_no_common h0 h1 hκ s t u h (h.trans h')
      · exact triPlaneCurve_no_common h0 h1 hκ s u t (h.trans h') h
      · exact triPlaneCurve_no_common h0 h1 hκ t s u h.symm h'
      · exact triPlaneCurve_no_common h0 h1 hκ u s t (h.trans h').symm h'.symm
      · exact triPlaneCurve_no_common h0 h1 hκ t u s h' h.symm
      · exact triPlaneCurve_no_common h0 h1 hκ u t s h'.symm (h.trans h').symm

/-- There is a time strictly between `0` and `1` such that the link `triFamily t` of the family in
which a strand is moved across a crossing is in general position exactly at the other times: the
third Reidemeister move occurs at that one time. -/
theorem exists_isProjectionOf_triFamily_iff :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
      ∀ t, (∃ D : PlaneDiagram 3, D.IsProjectionOf (triFamily t)) ↔ t ≠ t₀ := by
  obtain ⟨t₀, h0, h1, h⟩ :=
    exists_smoothStep_third_eq_iff (κ₀ := 5 / 9) (by norm_num) (by norm_num)
  exact ⟨t₀, h0, h1, fun t =>
    (exists_isProjectionOf_triLink_iff (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)).trans
      (not_congr (h t))⟩

end Knot
