/-
General position of the links in which a finger is pushed over a circle.
-/
import Canon.Lemmas.Knot.Cobordism.BigonFamily
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.Knot.Cobordism.StepTime

/-!
# The finger that is pushed over a circle is in general position except at one time

For `0 ≤ κ ≤ 1` the vertical projection of the link `Knot.bigonLink κ` consists of the unit circle
and of the circle with centre `(8/3, 0)` whose left part is pushed to the left by `(5/3) κ`.  The
two curves meet only where the left part is fully pushed, that is where it is the unit circle
with centre `(8/3 - (5/3) κ, 0)`: not at all for `κ < 2/5`, in two transversal double points for
`κ > 2/5`, and in one point of tangency, the point `(1, 0)`, for `κ = 2/5`.

So, along the family `Knot.bigonFamily`, the link projects to a plane diagram at every time
except at the one time at which the smooth step of the family takes the value `2/5`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

open Diagram Diagram.Witness

/-- The two plane curves under the link `bigonLink κ`: the unit circle, and the circle with centre
`(8/3, 0)` with its left part pushed to the left by `(5/3) κ`. -/
def bigonPlaneCurve (κ : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![planeCurve Real.cos Real.sin, planeCurve (bigonMix κ) Real.sin]

/-- Seen from above, the link `bigonLink κ` is the pair of plane curves `bigonPlaneCurve κ`. -/
theorem vertProj_bigonLink (κ : ℝ) (h0 : 0 ≤ κ) :
    ∀ i t, vertProj (bigonLink κ h0 i t) = bigonPlaneCurve κ i t := by
  refine Fin.forall_fin_two.2 ⟨fun s => ?_, fun t => ?_⟩
  · show vertProj (bigonCircle s) = planeCurve Real.cos Real.sin s
    ext k
    fin_cases k <;> simp [vertProj, bigonCircle, planeCurve]
  · show vertProj (bigonFinger κ t) = planeCurve (bigonMix κ) Real.sin t
    ext k
    fin_cases k <;> simp [vertProj, bigonFinger, planeCurve]

/-- The first coordinate of the second curve is smooth. -/
theorem contDiff_bigonMix (κ : ℝ) : ContDiff ℝ ∞ (bigonMix κ) := by
  unfold bigonMix
  exact (contDiff_const.add Real.contDiff_cos).sub (contDiff_const.mul contDiff_fingerStep)

/-- Where `cos t < -1/4` the left part is fully pushed, and the first coordinate of the second
curve has the derivative `-sin t` of the cosine. -/
theorem hasDerivAt_bigonMix_of_lt (κ : ℝ) {t : ℝ} (h : Real.cos t < -1 / 4) :
    HasDerivAt (bigonMix κ) (-Real.sin t) t := by
  have hd : HasDerivAt (fun u => 8 / 3 + Real.cos u - 5 / 3 * κ) (-Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_add (8 / 3)).sub_const _
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Real.continuous_cos.continuousAt.eventually (gt_mem_nhds h)] with u hu
  rw [bigonMix, fingerStep_of_le hu.le]
  ring

/-- The velocity of the first plane curve. -/
theorem deriv_bigonPlaneCurve_zero (κ s : ℝ) :
    deriv (bigonPlaneCurve κ 0) s = !₂[-Real.sin s, Real.cos s] :=
  deriv_planeCurve (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)

/-- The velocity of the second plane curve. -/
theorem deriv_bigonPlaneCurve_one (κ t : ℝ) :
    deriv (bigonPlaneCurve κ 1) t = !₂[deriv (bigonMix κ) t, Real.cos t] :=
  deriv_planeCurve ((contDiff_bigonMix κ).differentiable (by simp) t).hasDerivAt
    (Real.hasDerivAt_sin t)

/-- The velocities of the two plane curves vanish nowhere. -/
theorem deriv_bigonPlaneCurve_ne_zero (κ : ℝ) : ∀ i t, deriv (bigonPlaneCurve κ i) t ≠ 0 := by
  refine Fin.forall_fin_two.2 ⟨fun s => ?_, fun t => ?_⟩
  · rw [deriv_bigonPlaneCurve_zero]
    by_cases hc : Real.cos s = 0
    · refine mk_ne_zero (Or.inl fun h0 => ?_)
      have hsq := Real.sin_sq_add_cos_sq s
      have h1 : Real.sin s = 0 := by linarith
      rw [hc, h1] at hsq
      norm_num at hsq
    · exact mk_ne_zero (Or.inr hc)
  · rw [deriv_bigonPlaneCurve_one]
    by_cases hc : Real.cos t = 0
    · refine mk_ne_zero (Or.inl ?_)
      rw [(hasDerivAt_bigonMix κ (by rw [hc]; norm_num)).deriv]
      intro h0
      have hsq := Real.sin_sq_add_cos_sq t
      have h1 : Real.sin t = 0 := by linarith
      rw [hc, h1] at hsq
      norm_num at hsq
    · exact mk_ne_zero (Or.inr hc)

/-- For `κ ≥ 0` each of the two plane curves is injective on the circle. -/
theorem bigonPlaneCurve_eq_self {κ : ℝ} (h0 : 0 ≤ κ) : ∀ (i : Fin 2) (s t : ℝ),
    bigonPlaneCurve κ i s = bigonPlaneCurve κ i t → SameParam i i s t := by
  refine Fin.forall_fin_two.2 ⟨fun s t h => ?_, fun s t h => ?_⟩
  · obtain ⟨hx, hy⟩ : Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t := planeCurve_eq_iff.1 h
    exact sameParam_iff_sin_cos.2 ⟨rfl, hy, hx⟩
  · obtain ⟨hx, hy⟩ : bigonMix κ s = bigonMix κ t ∧ Real.sin s = Real.sin t :=
      planeCurve_eq_iff.1 h
    exact sameParam_iff_sin_cos.2 ⟨rfl, hy, cos_eq_of_bigonMix_eq h0 hx hy⟩

/-- For `κ ≤ 1` the two plane curves meet only where the left part of the second curve is fully
pushed: at a common point the parameters have the same sine, and their cosines are
`4/3 - (5/6) κ` and its opposite. -/
theorem bigonPlaneCurve_zero_eq_one {κ : ℝ} (h1 : κ ≤ 1) {s t : ℝ}
    (h : bigonPlaneCurve κ 0 s = bigonPlaneCurve κ 1 t) :
    Real.sin s = Real.sin t ∧ Real.cos s = 4 / 3 - 5 / 6 * κ ∧
      Real.cos t = -(4 / 3 - 5 / 6 * κ) ∧ Real.cos t < -1 / 4 := by
  obtain ⟨hx, hy⟩ : Real.cos s = bigonMix κ t ∧ Real.sin s = Real.sin t := planeCurve_eq_iff.1 h
  have e1 := Real.sin_sq_add_cos_sq s
  have e2 := Real.sin_sq_add_cos_sq t
  have hlow := le_bigonMix h1 t
  have hsq : (bigonMix κ t - Real.cos t) * (bigonMix κ t + Real.cos t) = 0 := by
    rw [hy, hx] at e1
    linear_combination e1 - e2
  have hsum : bigonMix κ t + Real.cos t = 0 := by
    rcases mul_eq_zero.1 hsq with h' | h'
    · linarith
    · exact h'
  have hX : bigonMix κ t = 8 / 3 + Real.cos t - 5 / 3 * κ := by
    rw [bigonMix, fingerStep_of_le (by linarith)]
    ring
  exact ⟨hy, by linarith, by linarith, by linarith⟩

/-- For `0 ≤ κ ≤ 1` the link `bigonLink κ` is in general position, its vertical projection being
a plane diagram, exactly when `κ` is not `2/5`: for `κ = 2/5` the two projected curves are tangent
to one another at the point `(1, 0)`. -/
theorem exists_isProjectionOf_bigonLink_iff {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    (∃ D : PlaneDiagram 2, D.IsProjectionOf (bigonLink κ h0)) ↔ κ ≠ 2 / 5 := by
  rw [exists_isProjectionOf_iff (bigonLink κ h0) (bigonPlaneCurve κ) (vertProj_bigonLink κ h0)]
  constructor
  · rintro ⟨-, ht, -⟩ rfl
    have e : bigonPlaneCurve (2 / 5) 0 0 = bigonPlaneCurve (2 / 5) 1 Real.pi := by
      refine planeCurve_eq_iff.2 ⟨?_, ?_⟩
      · rw [Real.cos_zero, bigonMix, fingerStep_of_le (by rw [Real.cos_pi]; norm_num),
          Real.cos_pi]
        norm_num
      · rw [Real.sin_zero, Real.sin_pi]
    have ne : ¬ SameParam (0 : Fin 2) 1 0 Real.pi := fun h => absurd h.1 (by decide)
    apply ht 0 1 0 Real.pi e ne
    rw [deriv_bigonPlaneCurve_zero, deriv_bigonPlaneCurve_one, planeDet_mk, Real.sin_zero,
      Real.cos_zero, Real.cos_pi,
      (hasDerivAt_bigonMix_of_lt _ (by rw [Real.cos_pi]; norm_num)).deriv, Real.sin_pi]
    norm_num
  · intro hκ
    have hcross : ∀ {s t : ℝ}, bigonPlaneCurve κ 0 s = bigonPlaneCurve κ 1 t →
        planeDet (deriv (bigonPlaneCurve κ 0) s) (deriv (bigonPlaneCurve κ 1) t) ≠ 0 := by
      intro s t h
      obtain ⟨hy, hcs, hct, hlt⟩ := bigonPlaneCurve_zero_eq_one h1 h
      rw [deriv_bigonPlaneCurve_zero, deriv_bigonPlaneCurve_one,
        (hasDerivAt_bigonMix_of_lt κ hlt).deriv, planeDet_mk, hy, hcs, hct]
      have e1 := Real.sin_sq_add_cos_sq s
      have hle := Real.cos_le_one s
      have hκ' : 2 / 5 < κ := lt_of_le_of_ne (by linarith) (Ne.symm hκ)
      have hsin : Real.sin t ≠ 0 := by
        intro h0'
        rw [hy, h0', hcs] at e1
        nlinarith
      intro hdet
      have h2 : Real.sin t * (4 / 3 - 5 / 6 * κ) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h' | h'
      · exact hsin h'
      · linarith
    have ne_of : ∀ {a b : Fin 2} {x y : ℝ}, bigonPlaneCurve κ a x = bigonPlaneCurve κ b y →
        ¬ SameParam a b x y → a ≠ b := by
      rintro a b x y hab hn rfl
      exact hn (bigonPlaneCurve_eq_self h0 a x y hab)
    refine ⟨deriv_bigonPlaneCurve_ne_zero κ, fun i j s t h ne => ?_,
      fun i j k s t u h h' => ?_⟩
    · have hij := ne_of h ne
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · exact hcross h
      · show planeDet (deriv (bigonPlaneCurve κ 1) s) (deriv (bigonPlaneCurve κ 0) t) ≠ 0
        rw [planeDet_swap]
        exact neg_ne_zero.2 (hcross h.symm)
    · by_contra hcon
      rw [not_or, not_or] at hcon
      exact (by decide : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False) i j k
        (ne_of h hcon.1) (ne_of h' hcon.2.1) (ne_of (h.trans h') hcon.2.2)

/-- There is a time strictly between `0` and `1` such that the link `bigonFamily t` of the family
in which a finger is pushed over a circle is in general position exactly at the other times: the
second Reidemeister move occurs at that one time. -/
theorem exists_isProjectionOf_bigonFamily_iff :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
      ∀ t, (∃ D : PlaneDiagram 2, D.IsProjectionOf (bigonFamily t)) ↔ t ≠ t₀ := by
  obtain ⟨t₀, h0, h1, h⟩ :=
    exists_smoothStep_third_eq_iff (κ₀ := 2 / 5) (by norm_num) (by norm_num)
  exact ⟨t₀, h0, h1, fun t =>
    (exists_isProjectionOf_bigonLink_iff _ (smoothStep_le_one _ _ _)).trans (not_congr (h t))⟩

end Knot
