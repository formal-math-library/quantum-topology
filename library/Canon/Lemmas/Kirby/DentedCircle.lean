/-
A circle that is pushed into a strip next to it.
-/
import Canon.Lemmas.Kirby.CircleBandSum

/-!
# A dented circle

The unit circles with centres `(0, 0, 0)` and `(3, 0, 0)` are joined by the strip of half-width
`π/3`.  Here the second circle is pushed a little into the strip, along the open edge that it shares
with it.  The dented circle runs inside the second circle and the strip, contains the second circle
except for that edge, and avoids both open edges; so it has all properties of a band sum of the two
circles but one: it does not meet the first circle.

## Main results

* `Kirby.CircleBand.dentedCircle`: the dented circle as a knot.
* `Kirby.CircleBand.carrier_dentedCircle_subset`, `Kirby.CircleBand.sdiff_subset_dentedCircle`,
  `Kirby.CircleBand.disjoint_dentedCircle_edges`, `Kirby.CircleBand.disjoint_dentedCircle`: its
  position.
-/

open scoped ContDiff Manifold
open Real

noncomputable section

namespace Kirby

namespace CircleBand

/-- The unit circle with centre `(3, 0, 0)`, pushed to the left where its angle is within `π/3` of
`π`. -/
def dent (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 + cos θ - smoothTransition (-cos θ - 1 / 2) / 2, sin θ, 0]

/-- Outside the strip the dented circle is the circle. -/
theorem dent_of_le {θ : ℝ} (h : -1 / 2 ≤ cos θ) : dent θ = Knot.xyCircle 3 θ := by
  rw [dent, smoothTransition.zero_of_nonpos (by linarith), zero_div, sub_zero, Knot.xyCircle]

/-- The dented circle is a smooth curve. -/
theorem contDiff_dent : ContDiff ℝ ∞ dent := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add contDiff_cos).sub
      ((smoothTransition.contDiff.comp (contDiff_cos.neg.sub contDiff_const)).div_const 2)
  · exact contDiff_sin
  · exact contDiff_const

/-- The dented circle has no double points. -/
theorem dent_injective {θ θ' : ℝ} (h : dent θ = dent θ') : ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  have h0 : 3 + cos θ - smoothTransition (-cos θ - 1 / 2) / 2 =
      3 + cos θ' - smoothTransition (-cos θ' - 1 / 2) / 2 := congrFun (congrArg WithLp.ofLp h) 0
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ (congrFun (congrArg WithLp.ofLp h) 1)
  rcases lt_trichotomy (cos θ) (cos θ') with h | h | h
  · have := smoothTransition.monotone (show -cos θ' - 1 / 2 ≤ -cos θ - 1 / 2 by linarith)
    linarith
  · exact h
  · have := smoothTransition.monotone (show -cos θ - 1 / 2 ≤ -cos θ' - 1 / 2 by linarith)
    linarith

/-- The velocity of the dented circle vanishes nowhere. -/
theorem deriv_dent_ne_zero (θ : ℝ) : deriv dent θ ≠ 0 := by
  intro h
  -- the second coordinate is at rest only outside the strip
  have h1 : cos θ = 0 := by
    rw [← Real.deriv_sin]
    change deriv (fun θ => dent θ 1) θ = 0
    rw [← deriv_euclidean_apply (contDiff_dent.differentiable (by simp) θ) 1, h]
    rfl
  have hn : dent =ᶠ[nhds θ] Knot.xyCircle 3 :=
    (continuous_cos.continuousAt.eventually_const_lt (show -1 / 2 < cos θ by norm_num [h1])).mono
      fun x hx => dent_of_le hx.le
  exact Knot.deriv_xyCircle_ne_zero 3 θ (hn.deriv_eq ▸ h)

/-- The dented circle as a knot in `ℝ³`. -/
def dentedCircle : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => dent) (fun _ => contDiff_dent)
    (fun _ θ => by simp only [dent, cos_add_two_pi, sin_add_two_pi])
    (fun _ => deriv_dent_ne_zero) (fun i j _ _ h => ⟨Subsingleton.elim i j, dent_injective h⟩)

/-- The points of the second circle to the left of the strip's corners lie on its open edge. -/
theorem exists_angle_of_cos_lt {θ : ℝ} (h : cos θ < -1 / 2) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, cos (π / 3 * (2 * t - 1)) = -cos θ ∧
      sin (π / 3 * (2 * t - 1)) = sin θ := by
  have hpi := pi_pos
  have hc : cos (arcsin (sin θ)) = -cos θ := by
    rw [cos_arcsin, show 1 - sin θ ^ 2 = (-cos θ) ^ 2 by linarith [sin_sq_add_cos_sq θ],
      sqrt_sq (by linarith)]
  have hlt : |arcsin (sin θ)| < π / 3 := by
    by_contra hle
    have h1 := abs_le.2 ⟨neg_pi_div_two_le_arcsin (sin θ), arcsin_le_pi_div_two (sin θ)⟩
    have h2 := cos_le_cos_of_nonneg_of_le_pi (by positivity) (h1.trans (by linarith))
      (not_lt.1 hle)
    rw [cos_abs, hc, cos_pi_div_three] at h2
    linarith
  have e : π / 3 * (2 * ((arcsin (sin θ) / (π / 3) + 1) / 2) - 1) = arcsin (sin θ) := by
    field_simp
    ring
  have h1 : -1 < arcsin (sin θ) / (π / 3) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [(abs_lt.1 hlt).1]
  have h2 : arcsin (sin θ) / (π / 3) < 1 := by
    rw [div_lt_one (by positivity)]
    exact (abs_lt.1 hlt).2
  exact ⟨(arcsin (sin θ) / (π / 3) + 1) / 2, ⟨by linarith, by linarith⟩, by rw [e, hc],
    by rw [e, sin_arcsin (neg_one_le_sin θ) (sin_le_one θ)]⟩

/-- The image of the dented circle. -/
theorem carrier_dentedCircle : dentedCircle.carrier = Set.range dent :=
  carrier_eq_range fun _ => rfl

/-- The dented circle runs inside the second circle and the strip. -/
theorem carrier_dentedCircle_subset :
    dentedCircle.carrier ⊆ band (π / 3) '' Set.Icc 0 1 ∪ Set.range (Knot.xyCircle 3) := by
  rw [carrier_dentedCircle]
  rintro _ ⟨θ, rfl⟩
  rcases le_or_gt (-1 / 2) (cos θ) with h | h
  · exact Or.inr ⟨θ, (dent_of_le h).symm⟩
  obtain ⟨t, ht, hc, hs⟩ := exists_angle_of_cos_lt h
  have hpos : 1 ≤ 3 + 2 * cos θ := by linarith [neg_one_le_cos θ]
  have h0 := smoothTransition.nonneg (-cos θ - 1 / 2)
  have h1 := smoothTransition.le_one (-cos θ - 1 / 2)
  refine Or.inl ⟨(1 - smoothTransition (-cos θ - 1 / 2) / 2 / (3 + 2 * cos θ), t),
    ⟨⟨sub_nonneg.2 ((div_le_one (by linarith)).2 (by linarith)), ht.1.le⟩,
      ⟨sub_le_self 1 (div_nonneg (by linarith) (by linarith)), ht.2.le⟩⟩, ?_⟩
  ext i
  fin_cases i
  · refine (band_apply_zero _ _).trans ?_
    rw [hc]
    change _ = 3 + cos θ - smoothTransition (-cos θ - 1 / 2) / 2
    linear_combination -div_mul_cancel₀ (smoothTransition (-cos θ - 1 / 2) / 2)
      (show 3 + 2 * cos θ ≠ 0 by linarith)
  · exact (band_apply_one _ _).trans hs
  · rfl

/-- The dented circle contains the second circle except for the open edge of the strip. -/
theorem sdiff_subset_dentedCircle :
    Set.range (Knot.xyCircle 3) \ band (π / 3) '' {p | p.1 = 1 ∧ p.2 ∈ Set.Ioo 0 1} ⊆
      dentedCircle.carrier := by
  rw [carrier_dentedCircle]
  rintro _ ⟨⟨θ, rfl⟩, hθ⟩
  rcases le_or_gt (-1 / 2) (cos θ) with h | h
  · exact ⟨θ, dent_of_le h⟩
  obtain ⟨t, ht, hc, hs⟩ := exists_angle_of_cos_lt h
  refine absurd ⟨(1, t), ⟨rfl, ht⟩, ?_⟩ hθ
  ext i
  fin_cases i
  · refine (band_apply_zero _ _).trans ?_
    rw [hc]
    change _ = 3 + cos θ
    ring
  · exact (band_apply_one _ _).trans hs
  · rfl

/-- The dented circle avoids the two open edges of the strip. -/
theorem disjoint_dentedCircle_edges : Disjoint dentedCircle.carrier
    (band (π / 3) '' {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Set.Ioo 0 1}) := by
  rw [carrier_dentedCircle]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨θ, rfl⟩ ⟨⟨s, t⟩, ⟨hp, ht⟩, hx⟩
  have h0 := (band_apply_zero _ _).symm.trans (congrFun (congrArg WithLp.ofLp hx) 0)
  have h1 := (band_apply_one _ _).symm.trans (congrFun (congrArg WithLp.ofLp hx) 1)
  change cos (π / 3 * (2 * t - 1)) + s * (3 - 2 * cos (π / 3 * (2 * t - 1))) =
    3 + cos θ - smoothTransition (-cos θ - 1 / 2) / 2 at h0
  change sin (π / 3 * (2 * t - 1)) = sin θ at h1
  have hcos : 1 / 2 < cos (π / 3 * (2 * t - 1)) := half_lt_cos (by
    rw [abs_lt]
    constructor <;> nlinarith [pi_pos, ht.1, ht.2])
  have hsq : cos (π / 3 * (2 * t - 1)) ^ 2 = cos θ ^ 2 := by
    rw [cos_sq', cos_sq', h1]
  have hle := cos_le_one (π / 3 * (2 * t - 1))
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · rw [smoothTransition.zero_of_nonpos (by linarith)] at h0
    rcases hp with hp | hp <;> simp only at hp <;> subst hp <;> linarith
  · have h2 := smoothTransition.pos_of_pos (show 0 < -cos θ - 1 / 2 by linarith)
    have h3 := smoothTransition.le_one (-cos θ - 1 / 2)
    rcases hp with hp | hp <;> simp only at hp <;> subst hp <;> linarith

/-- The dented circle does not meet the first circle. -/
theorem disjoint_dentedCircle :
    Disjoint dentedCircle.carrier (Set.range (Knot.xyCircle 0)) := by
  rw [carrier_dentedCircle]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨θ, rfl⟩ hx
  have h : (3 + cos θ - smoothTransition (-cos θ - 1 / 2) / 2 - 0) ^ 2 + sin θ ^ 2 = 1 :=
    (mem_range_xyCircle.1 hx).1
  nlinarith [smoothTransition.le_one (-cos θ - 1 / 2), sin_sq_add_cos_sq θ, neg_one_le_cos θ]

end CircleBand

end Kirby
