/-
Sums of a weight over the crossing pairs of chords of the hump.
-/
import Canon.Lemmas.Kontsevich.HumpCross
import Canon.Lemmas.Kontsevich.Integrand

/-!
# Weights of the crossing pairs of chords of the hump

The hump has four points at each height between `1/2` and `3/4`, and the pairs of horizontal
chords at two such heights whose diagram is the diagram of two crossing chords are the pairs of
one of four chords of the upper level with one of four chords of the lower level.  The sum over
these pairs of a product of weights of the two chords is therefore a product of two sums, for
any weight.  At all other pairs of different non-critical heights there is no such pair.

Two weights other than the one of the Kontsevich integral are evaluated: with the form
`(dz + dz') / (z - z')` in place of `(dz - dz') / (z - z')` the sum over the four chords of the
upper level vanishes, and with the sign of the first foot only in place of the signs of both
feet the two sums are not positive.

## Main results

* `Kontsevich.finsum_humpPairings_weight`: the sum of the products of a weight over the crossing
  pairs of chords at two heights `τ 1 < τ 0` between `1/2` and `3/4`.
* `Kontsevich.finsum_humpPairings_weight_of_lt`: the same for heights listed in increasing
  order.
* `Kontsevich.humpPairings_eq_empty_of_lt`: there is no crossing pair of chords at two different
  non-critical heights that do not both lie between `1/2` and `3/4`.
* `Kontsevich.integral.finsum_pairings_cross_of_eq_hump`: the sum over the pairings of a knot
  with the height of the hump, for any weight of the chords.
* `Kontsevich.integral.finsum_pairings_sumForm_cross_of_eq_hump`: with the form
  `(dz + dz') / (z - z')` the sum vanishes.
* `Kontsevich.integral.finsum_pairings_firstSign_cross_of_eq_hump`: with the sign of the first
  foot only the sum is a real number that is not negative.
-/

open Set Real ChordDiagram

open scoped Manifold

noncomputable section

namespace Kontsevich

/-! ### Any weight -/

/-- The sum, over the pairs of horizontal chords of the hump at two heights `τ 1 < τ 0` between
`1/2` and `3/4` with the diagram of two crossing chords, of the product of the weights of the
two chords is the sum of the weights of four chords of the upper level times the sum of the
weights of four chords of the lower level. -/
theorem finsum_humpPairings_weight (w : (Fin 1 × ℝ) × (Fin 1 × ℝ) → ℂ) {τ : Fin 2 → ℝ}
    (h1 : 1 / 2 < τ 1) (hlt : τ 1 < τ 0) (h2 : τ 0 < 3 / 4)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ∑ᶠ P ∈ {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
          OnCircles.mk ![[0, 1, 0, 1]] h},
      ∏ j, w (P j) =
    (∑ u ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)), w (humpChord (τ 0) u)) *
      ∑ l ∈ ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)),
        w (humpChord (τ 1) l) := by
  rw [humpPairings_eq h1 hlt h2 h, finsum_mem_image (humpPairing_injective h1 hlt h2).injOn,
    finsum_mem_coe_finset]
  simp only [Fin.prod_univ_two, humpPairing_zero, humpPairing_one]
  rw [humpCrossing, Finset.sum_product, Finset.sum_mul_sum]

/-- Two chords of the hump at two heights, listed in the other order, are chords at the two
heights listed in the other order. -/
theorem isHumpChord_swap {τ : Fin 2 → ℝ} {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hP : ∀ j, IsHumpChord (τ j) (P j)) (j : Fin 2) :
    IsHumpChord ((![τ 1, τ 0] : Fin 2 → ℝ) j)
      ((![P 1, P 0] : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)) j) := by
  fin_cases j
  · exact hP 1
  · exact hP 0

/-- Whether two chords of the hump at different heights form the diagram of two crossing chords
does not depend on the order in which the two chords are listed. -/
theorem ofEndpoints_pairing_swap_eq_cross_iff {τ : Fin 2 → ℝ} (hτ : τ 1 ≠ τ 0)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hP : ∀ j, IsHumpChord (τ j) (P j)) :
    ofEndpoints (fun j b =>
        bif b then ((![P 1, P 0] : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)) j).2
        else ((![P 1, P 0] : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)) j).1) =
          OnCircles.mk ![[0, 1, 0, 1]] h ↔
      ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
        OnCircles.mk ![[0, 1, 0, 1]] h := by
  have hτ' : (![τ 1, τ 0] : Fin 2 → ℝ) 1 ≠ (![τ 1, τ 0] : Fin 2 → ℝ) 0 := hτ.symm
  rw [ofEndpoints_pairing_eq_cross_iff hτ' h (isHumpChord_swap hP),
    ofEndpoints_pairing_eq_cross_iff hτ h hP]
  exact or_comm

/-- The sum, over the pairs of horizontal chords of the hump at two heights `τ 0 < τ 1` between
`1/2` and `3/4` with the diagram of two crossing chords, of the product of the weights of the
two chords: the heights are listed in increasing order, so that the four chords of the upper
level are at the height `τ 1`. -/
theorem finsum_humpPairings_weight_of_lt (w : (Fin 1 × ℝ) × (Fin 1 × ℝ) → ℂ) {τ : Fin 2 → ℝ}
    (h1 : 1 / 2 < τ 0) (hlt : τ 0 < τ 1) (h2 : τ 1 < 3 / 4)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ∑ᶠ P ∈ {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
          OnCircles.mk ![[0, 1, 0, 1]] h},
      ∏ j, w (P j) =
    (∑ u ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)), w (humpChord (τ 1) u)) *
      ∑ l ∈ ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)),
        w (humpChord (τ 0) l) := by
  have key := finsum_humpPairings_weight w (τ := ![τ 1, τ 0]) h1 hlt h2 h
  have e0 : (![τ 1, τ 0] : Fin 2 → ℝ) 0 = τ 1 := rfl
  have e1 : (![τ 1, τ 0] : Fin 2 → ℝ) 1 = τ 0 := rfl
  rw [e0, e1] at key
  rw [← key]
  refine finsum_mem_eq_of_bijOn
    (fun P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) => (![P 1, P 0] : Fin 2 → _)) ⟨?_, ?_, ?_⟩
    fun P _ => ?_
  · rintro P ⟨hP, hD⟩
    exact ⟨isHumpChord_swap hP, (ofEndpoints_pairing_swap_eq_cross_iff hlt.ne' h hP).2 hD⟩
  · intro P _ Q _ hPQ
    funext j
    fin_cases j
    · exact congrFun hPQ 1
    · exact congrFun hPQ 0
  · rintro Q ⟨hQ, hD⟩
    have hτ : (![τ 1, τ 0] : Fin 2 → ℝ) 1 ≠ (![τ 1, τ 0] : Fin 2 → ℝ) 0 := hlt.ne
    refine ⟨![Q 1, Q 0], ⟨fun j => ?_, ?_⟩, ?_⟩
    · have hj := isHumpChord_swap hQ j
      fin_cases j
      · exact hj
      · exact hj
    · exact (ofEndpoints_pairing_swap_eq_cross_iff hτ h hQ).2 hD
    · funext j
      fin_cases j <;> rfl
  · rw [Fin.prod_univ_two, Fin.prod_univ_two]
    exact mul_comm _ _

/-- There is no pair of horizontal chords of the hump with the diagram of two crossing chords at
two heights `τ 0 < τ 1` that are not critical values and do not both lie between `1/2` and
`3/4`: below the height `1/2` of the local minimum the chords of the lower level do not cross
a chord of the upper level, and the hump has no point above its height `3/4`. -/
theorem humpPairings_eq_empty_of_lt {τ : Fin 2 → ℝ} (hlt : τ 0 < τ 1)
    (hcrit : ∀ (j : Fin 2) (s : ℝ), humpHeight s = τ j → deriv humpHeight s ≠ 0)
    (hnot : ¬ (1 / 2 < τ 0 ∧ τ 1 < 3 / 4)) (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
          OnCircles.mk ![[0, 1, 0, 1]] h} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun P hP => ?_
  obtain ⟨hP, hD⟩ := hP
  by_cases hhalf : τ 0 < 1 / 2
  · exact ofEndpoints_pairing_ne_cross (τ := ![τ 1, τ 0]) hlt hhalf h (isHumpChord_swap hP)
      ((ofEndpoints_pairing_swap_eq_cross_iff hlt.ne' h hP).2 hD)
  · have h0 : τ 0 ≠ 1 / 2 := by
      intro e
      refine hcrit 0 (π / 2) ?_ ?_
      · rw [e, humpHeight, Real.sin_pi_div_two, Real.cos_pi_div_two]
        norm_num
      · exact (deriv_humpHeight_eq_zero_iff _).2 (Or.inl Real.cos_pi_div_two)
    have h0' : 1 / 2 < τ 0 := lt_of_le_of_ne (not_lt.1 hhalf) h0.symm
    have h1 : 3 / 4 ≤ τ 1 := by
      by_contra hc
      exact hnot ⟨h0', not_le.1 hc⟩
    have hp : humpHeight (P 1).1.2 = τ 1 := (hP 1).2.2.1
    have h1' : humpHeight (P 1).1.2 = 3 / 4 :=
      le_antisymm (humpHeight_le _) (hp ▸ h1)
    exact hcrit 1 (P 1).1.2 hp ((deriv_humpHeight_eq_zero_iff _).2
      (Or.inr ((humpHeight_eq_three_quarters_iff _).1 h1')))

/-! ### Knots with the height of the hump -/

/-- The pairings of a knot whose height is the height of the hump, in terms of the chords of the
hump. -/
theorem integral.pairings_eq_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (D : OnCircles 1) (τ : Fin 2 → ℝ) :
    integral.pairings K D τ =
      {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} := by
  unfold integral.pairings integral.IsChord IsHumpChord
  simp only [hh]

/-- The sum, over the pairings of a knot with the height of the hump at two heights
`τ 0 < τ 1` that are not critical values, with the diagram of two crossing chords, of the
product of the weights of the two chords: the product of the sums over four chords of the upper
level and over four chords of the lower level if both heights lie between `1/2` and `3/4`, and
zero otherwise. -/
theorem integral.finsum_pairings_cross_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (w : (Fin 1 × ℝ) × (Fin 1 × ℝ) → ℂ) {τ : Fin 2 → ℝ}
    (hlt : τ 0 < τ 1)
    (hcrit : ∀ (j : Fin 2) (s : ℝ), K.height 0 s = τ j → deriv (K.height 0) s ≠ 0)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ∑ᶠ P ∈ integral.pairings K (OnCircles.mk ![[0, 1, 0, 1]] h) τ, ∏ j, w (P j) =
      if 1 / 2 < τ 0 ∧ τ 1 < 3 / 4 then
        (∑ u ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
            w (humpChord (τ 1) u)) *
          ∑ l ∈ ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)),
            w (humpChord (τ 0) l)
      else 0 := by
  rw [integral.pairings_eq_of_eq_hump K hh]
  rw [hh 0] at hcrit
  split_ifs with hc
  · exact finsum_humpPairings_weight_of_lt w hc.1 hlt hc.2 h
  · rw [humpPairings_eq_empty_of_lt hlt hcrit hc h, finsum_mem_empty]

/-- The sign of a point of a knot with the height of the hump is the sign of the point of the
hump with the same parameter. -/
theorem integral.sign_eq_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (i : Fin 1) (s : ℝ) :
    integral.sign K (i, s) = ((humpSign s : ℝ) : ℂ) := by
  rw [humpSign_ofReal, integral.sign, hh]

/-- The slope `dz/dt` at a point of a knot with the height and the complex coordinate of the
hump is the slope of the hump at the point with the same parameter. -/
theorem integral.slope_eq_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ))
    (i : Fin 1) (s : ℝ) : integral.slope K (i, s) = ((humpSlope s : ℝ) : ℂ) := by
  have e : integral.planar K i = fun s : ℝ => (Real.cos s : ℂ) := funext (hz i)
  rw [integral.slope, hh, e, deriv_ofReal_cos, humpSlope]
  push_cast
  ring

/-! ### The form with a sum of the two slopes -/

/-- With the sum of the two slopes in place of their difference, the forms of the four chords
of the hump at a height between `1/2` and `3/4` that can cross a chord of a lower level cancel:
the chords joining the two outer points and the two inner points have slopes of opposite signs
at their feet, and the two other chords are mirror images of each other with the same signs. -/
theorem humpSumForm_upper_sum {τ : ℝ} (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    ∑ u ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
      humpSign (humpPoint u.1 τ) * humpSign (humpPoint u.2 τ) *
        ((humpSlope (humpPoint u.1 τ) + humpSlope (humpPoint u.2 τ)) /
          (Real.cos (humpPoint u.1 τ) - Real.cos (humpPoint u.2 τ))) = 0 := by
  have hA := humpOuter_pos h1 h2
  have hB := humpInner_pos h1 h2
  have hAB : humpOuter τ + humpInner τ ≠ 0 := by positivity
  have hBA : humpInner τ + humpOuter τ ≠ 0 := by positivity
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [humpSign_humpPoint h1 h2, humpSlope_humpPoint h1 h2, cos_humpPoint']
  simp
  field_simp
  ring

/-- For a knot with the height and the complex coordinate of the hump, the sum over the pairings
at two heights `τ 0 < τ 1` that are not critical values, with the diagram of two crossing
chords, of the products of the signs of the feet and of the forms `(dz + dz') / (z - z')` of the
chords vanishes. -/
theorem integral.finsum_pairings_sumForm_cross_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ))
    {τ : Fin 2 → ℝ} (hlt : τ 0 < τ 1)
    (hcrit : ∀ (j : Fin 2) (s : ℝ), K.height 0 s = τ j → deriv (K.height 0) s ≠ 0)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ∑ᶠ P ∈ integral.pairings K (OnCircles.mk ![[0, 1, 0, 1]] h) τ,
      ∏ j, (integral.sign K (P j).1 * integral.sign K (P j).2 *
        ((integral.slope K (P j).1 + integral.slope K (P j).2) /
          (integral.planar K (P j).1.1 (P j).1.2 - integral.planar K (P j).2.1 (P j).2.2))) =
      0 := by
  rw [integral.finsum_pairings_cross_of_eq_hump K hh (fun q => integral.sign K q.1 *
    integral.sign K q.2 * ((integral.slope K q.1 + integral.slope K q.2) /
      (integral.planar K q.1.1 q.1.2 - integral.planar K q.2.1 q.2.2))) hlt hcrit h]
  split_ifs with hc
  · have hU : ∑ u ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
        integral.sign K (humpChord (τ 1) u).1 * integral.sign K (humpChord (τ 1) u).2 *
          ((integral.slope K (humpChord (τ 1) u).1 + integral.slope K (humpChord (τ 1) u).2) /
            (integral.planar K (humpChord (τ 1) u).1.1 (humpChord (τ 1) u).1.2 -
              integral.planar K (humpChord (τ 1) u).2.1 (humpChord (τ 1) u).2.2)) = 0 := by
      have e := congrArg (fun x : ℝ => (x : ℂ)) (humpSumForm_upper_sum (hc.1.trans hlt) hc.2)
      simp only [humpChord, integral.sign_eq_of_eq_hump K hh,
        integral.slope_eq_of_eq_hump K hh hz, hz]
      push_cast at e ⊢
      exact e
    rw [hU, zero_mul]
  · rfl

/-! ### The sign of the first foot only -/

/-- With the sign of the first foot only, the forms of the four chords of the hump at a height
between `1/2` and `3/4` that can cross a chord of a lower level add up to a number that is not
positive. -/
theorem humpFirstSignForm_upper_sum {τ : ℝ} (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    ∑ u ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
      humpSign (humpPoint u.1 τ) *
        ((humpSlope (humpPoint u.1 τ) - humpSlope (humpPoint u.2 τ)) /
          (Real.cos (humpPoint u.1 τ) - Real.cos (humpPoint u.2 τ))) =
      -(humpOuterSlope τ / humpOuter τ + humpInnerSlope τ / humpInner τ) := by
  have hA := humpOuter_pos h1 h2
  have hB := humpInner_pos h1 h2
  have hAB : humpOuter τ + humpInner τ ≠ 0 := by positivity
  have hBA : humpInner τ + humpOuter τ ≠ 0 := by positivity
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [humpSign_humpPoint h1 h2, humpSlope_humpPoint h1 h2, cos_humpPoint']
  simp
  field_simp
  ring

/-- With the sign of the first foot only, the forms of the four chords of the hump at a height
between `1/2` and `3/4` that can cross a chord of a higher level add up to a number that is not
positive. -/
theorem humpFirstSignForm_lower_sum {τ : ℝ} (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    ∑ l ∈ ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)),
      humpSign (humpPoint l.1 τ) *
        ((humpSlope (humpPoint l.1 τ) - humpSlope (humpPoint l.2 τ)) /
          (Real.cos (humpPoint l.1 τ) - Real.cos (humpPoint l.2 τ))) =
      -(2 * (humpOuterSlope τ + humpInnerSlope τ) / (humpOuter τ - humpInner τ)) := by
  have hA := humpOuter_pos h1 h2
  have hB := humpInner_pos h1 h2
  have hAB : humpOuter τ + humpInner τ ≠ 0 := by positivity
  have hBA : humpInner τ + humpOuter τ ≠ 0 := by positivity
  have hd : humpOuter τ - humpInner τ ≠ 0 := (sub_pos.2 (humpInner_lt_humpOuter h1 h2)).ne'
  have hd' : -humpInner τ + humpOuter τ ≠ 0 := by
    rw [neg_add_eq_sub]
    exact hd
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [humpSign_humpPoint h1 h2, humpSlope_humpPoint h1 h2, cos_humpPoint']
  simp
  field_simp
  ring

/-- For a knot with the height and the complex coordinate of the hump, the sum over the pairings
at two heights `τ 0 < τ 1` that are not critical values, with the diagram of two crossing
chords, of the products of the sign of the first foot and of the form `(dz - dz') / (z - z')` of
the chords is a real number that is not negative. -/
theorem integral.finsum_pairings_firstSign_cross_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ))
    {τ : Fin 2 → ℝ} (hlt : τ 0 < τ 1)
    (hcrit : ∀ (j : Fin 2) (s : ℝ), K.height 0 s = τ j → deriv (K.height 0) s ≠ 0)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∑ᶠ P ∈ integral.pairings K (OnCircles.mk ![[0, 1, 0, 1]] h) τ,
        ∏ j, (integral.sign K (P j).1 * integral.chordForm K (P j)) = (r : ℂ) := by
  rw [integral.finsum_pairings_cross_of_eq_hump K hh
    (fun q => integral.sign K q.1 * integral.chordForm K q) hlt hcrit h]
  split_ifs with hc
  · have h1 : 1 / 2 < τ 1 := hc.1.trans hlt
    have h2 : τ 0 < 3 / 4 := hlt.trans hc.2
    have hU : ∑ u ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
        integral.sign K (humpChord (τ 1) u).1 * integral.chordForm K (humpChord (τ 1) u) =
          ((-(humpOuterSlope (τ 1) / humpOuter (τ 1) +
            humpInnerSlope (τ 1) / humpInner (τ 1)) : ℝ) : ℂ) := by
      have e := congrArg (fun x : ℝ => (x : ℂ)) (humpFirstSignForm_upper_sum h1 hc.2)
      simp only [humpChord, integral.chordForm, integral.sign_eq_of_eq_hump K hh,
        integral.slope_eq_of_eq_hump K hh hz, hz]
      push_cast at e ⊢
      exact e
    have hL : ∑ l ∈ ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)),
        integral.sign K (humpChord (τ 0) l).1 * integral.chordForm K (humpChord (τ 0) l) =
          ((-(2 * (humpOuterSlope (τ 0) + humpInnerSlope (τ 0)) /
            (humpOuter (τ 0) - humpInner (τ 0))) : ℝ) : ℂ) := by
      have e := congrArg (fun x : ℝ => (x : ℂ)) (humpFirstSignForm_lower_sum hc.1 h2)
      simp only [humpChord, integral.chordForm, integral.sign_eq_of_eq_hump K hh,
        integral.slope_eq_of_eq_hump K hh hz, hz]
      push_cast at e ⊢
      exact e
    refine ⟨-(humpOuterSlope (τ 1) / humpOuter (τ 1) + humpInnerSlope (τ 1) / humpInner (τ 1)) *
      -(2 * (humpOuterSlope (τ 0) + humpInnerSlope (τ 0)) / (humpOuter (τ 0) - humpInner (τ 0))),
      ?_, ?_⟩
    · refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 ?_) (neg_nonpos.2 ?_)
      · exact add_nonneg
          (div_nonneg (humpOuterSlope_pos h1 hc.2).le (humpOuter_pos h1 hc.2).le)
          (div_nonneg (humpInnerSlope_pos h1 hc.2).le (humpInner_pos h1 hc.2).le)
      · exact div_nonneg (mul_nonneg zero_le_two
          (add_nonneg (humpOuterSlope_pos hc.1 h2).le (humpInnerSlope_pos hc.1 h2).le))
          (sub_pos.2 (humpInner_lt_humpOuter hc.1 h2)).le
    · rw [hU, hL]
      push_cast
      ring
  · exact ⟨0, le_rfl, by simp⟩

/-! ### Integrals of functions with non-negative real values -/

/-- The strictly increasing pairs of levels taken in a measurable set form a measurable set. -/
theorem measurableSet_strictMono_fin_two {Q : Set ℝ} (hQ : MeasurableSet Q) :
    MeasurableSet {τ : Fin 2 → ℝ | StrictMono τ ∧ ∀ j, τ j ∈ Q} := by
  have e : {τ : Fin 2 → ℝ | StrictMono τ ∧ ∀ j, τ j ∈ Q} =
      {τ : Fin 2 → ℝ | τ 0 < τ 1} ∩ ⋂ j, (fun τ : Fin 2 → ℝ => τ j) ⁻¹' Q := by
    ext τ
    have hm : StrictMono τ ↔ τ 0 < τ 1 := by
      rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
      rfl
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, hm]
  rw [e]
  exact (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
    (MeasurableSet.iInter fun j => hQ.preimage (measurable_pi_apply j))

/-- The integral over a measurable set of a complex function whose values on the set are real
and not negative is a real number that is not negative; this holds whether the function is
integrable or not, the integral of a function that is not integrable being zero. -/
theorem setIntegral_eq_ofReal_of_forall_mem {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    {G : (Fin 2 → ℝ) → ℂ} (hG : ∀ τ ∈ S, ∃ r : ℝ, 0 ≤ r ∧ G τ = (r : ℂ)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∫ τ in S, G τ = (R : ℂ) := by
  refine ⟨∫ τ in S, (G τ).re, MeasureTheory.setIntegral_nonneg hS fun τ hτ => ?_, ?_⟩
  · obtain ⟨r, hr, e⟩ := hG τ hτ
    rw [e, Complex.ofReal_re]
    exact hr
  · rw [← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun hS fun τ hτ => ?_
    obtain ⟨r, -, e⟩ := hG τ hτ
    rw [e, Complex.ofReal_re]

end Kontsevich

end
