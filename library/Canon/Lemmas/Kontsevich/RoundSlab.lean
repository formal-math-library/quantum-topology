/-
One chord of the round unknot over a slab of heights.
-/
import Canon.Lemmas.Kontsevich.Integrand
import Canon.Lemmas.Kontsevich.HopfPairing
import Canon.Lemmas.Kontsevich.MorseLinks
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# One chord of the round unknot over a slab

Between two heights `0 ≤ a ≤ b < 1` the round unknot, the unit circle of a vertical plane, is made
of a rising and a falling strand, and at each height `t` a single horizontal chord joins them, of
length `2 √(1 - t²)`. This file computes the integral over such a slab of the sum over the chords
of a level that enters the part of degree one of the Kontsevich integral, for any weight of a
chord whose value on the chord of height `t` is a constant `σ` times `t / (1 - t²)`: it is `σ`
times `(log (1 - a²) - log (1 - b²)) / 2`, the logarithm of the ratio of the lengths of the
chords at the bottom and at the top of the slab. The weight of the Kontsevich integral, the
product of the signs of the two feet and of the coefficient of `d log (z - z')`, has `σ = 1`; the
coefficient of the form alone, without the signs, has `σ = -1`.

## Main results

* `Kontsevich.ofEndpoints_one_eq`: a single chord on one circle gives the diagram with one chord.
* `Kontsevich.integral.isChord_roundUnknot_of_nonneg`: the chord of the round unknot at a height.
* `Kontsevich.integral.sign_roundUnknot_upFoot`, `Kontsevich.integral.sign_roundUnknot_downFoot`,
  `Kontsevich.integral.slope_roundUnknot_upFoot`, `Kontsevich.integral.slope_roundUnknot_downFoot`,
  `Kontsevich.integral.chordForm_roundUnknot`: the signs and the slopes at its feet, and its form.
* `Kontsevich.integral.setIntegral_roundUnknot_oneChord`: the integral over the slab.
* `Kontsevich.log_one_sub_sq_half`: its value from the height `0` to the height `1/2`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory

/-- A single chord on one circle gives the chord diagram with one chord. -/
theorem ofEndpoints_one_eq (e : Fin 1 → Bool → Fin 1 × ℝ) :
    ofEndpoints e = OnCircles.mk ![[0, 0]] (by decide) := by
  have hw : endpointWords e = ![[0, 0]] := by
    funext c
    rw [endpointWords_one, if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _)]
    fin_cases c
    rfl
  unfold ofEndpoints
  congr 1

/-! ### The chord of the round unknot at a height -/

/-- No point of the round unknot at a height strictly between `-1` and `1` is a critical point of
the height. -/
theorem deriv_height_roundUnknot_ne_zero {t s : ℝ} (h1 : -1 < t) (h2 : t < 1)
    (hs : roundUnknot.height 0 s = t) : deriv (roundUnknot.height 0) s ≠ 0 := by
  rw [deriv_height_roundUnknot]
  have hs' : Real.sin s = t := hs
  intro hc
  have := Real.sin_sq_add_cos_sq s
  rw [hc, hs'] at this
  nlinarith

/-- At a height `0 ≤ t < 1` the round unknot has exactly one horizontal chord, which is listed
from its rising point to its falling point. -/
theorem integral.isChord_roundUnknot_of_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1)
    (q : (Fin 1 × ℝ) × (Fin 1 × ℝ)) :
    integral.IsChord roundUnknot t q ↔ q = ((0, upFoot t), (0, downFoot t)) := by
  have hm : -1 < t := by linarith
  constructor
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ha, hb, hlt⟩
    obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := q
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    have hab : a < b := by
      rcases hlt with h | h
      · exact absurd h (lt_irrefl _)
      · exact h.2
    have ha' : Real.sin a = t := ha
    have hb' : Real.sin b = t := hb
    have hud := upFoot_lt_downFoot h0 h1
    rcases eq_upFoot_or_eq_downFoot ha0 ha1 ha' with rfl | rfl <;>
      rcases eq_upFoot_or_eq_downFoot hb0 hb1 hb' with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · rfl
    · exact absurd hab (not_lt.2 hud.le)
    · exact absurd hab (lt_irrefl _)
  · rintro rfl
    refine ⟨⟨upFoot_nonneg hm, upFoot_lt_two_pi h1⟩,
      ⟨(downFoot_pos h1).le, downFoot_lt_two_pi hm⟩,
      sin_upFoot hm.le h1.le, sin_downFoot hm.le h1.le, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, upFoot_lt_downFoot h0 h1⟩

/-- The round unknot runs upwards at the rising point of each height. -/
theorem integral.sign_roundUnknot_upFoot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    integral.sign roundUnknot (0, upFoot t) = 1 := by
  unfold integral.sign
  rw [deriv_height_roundUnknot]
  simp only
  rw [cos_upFoot, if_neg (not_lt.2 (halfChord_pos h1 h2).le)]

/-- The round unknot runs downwards at the falling point of each height. -/
theorem integral.sign_roundUnknot_downFoot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    integral.sign roundUnknot (0, downFoot t) = -1 := by
  unfold integral.sign
  rw [deriv_height_roundUnknot]
  simp only
  rw [cos_downFoot, if_pos (neg_lt_zero.2 (halfChord_pos h1 h2))]

/-- The complex coordinate of the point of parameter `s` of the round unknot is `cos s`. -/
theorem integral.planar_roundUnknot (s : ℝ) :
    integral.planar roundUnknot 0 s = ((Real.cos s : ℝ) : ℂ) :=
  rfl

/-- Along the round unknot `dz / dt = -tan s`. -/
theorem integral.slope_roundUnknot (s : ℝ) :
    integral.slope roundUnknot (0, s) = -(Real.sin s : ℂ) / (Real.cos s : ℂ) := by
  have hp : integral.planar roundUnknot 0 = fun u => ((Real.cos u : ℝ) : ℂ) := rfl
  have hd : deriv (integral.planar roundUnknot 0) s = -(Real.sin s : ℂ) := by
    rw [hp, ((Real.hasDerivAt_cos s).ofReal_comp).deriv]
    push_cast
    rfl
  unfold integral.slope
  rw [hd, deriv_height_roundUnknot]

/-- On the rising strand of the round unknot `dz / dt = -t / √(1 - t²)` at the height `t`. -/
theorem integral.slope_roundUnknot_upFoot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    integral.slope roundUnknot (0, upFoot t) = ((-t / halfChord t : ℝ) : ℂ) := by
  rw [integral.slope_roundUnknot, sin_upFoot h1.le h2.le, cos_upFoot]
  push_cast
  ring

/-- On the falling strand of the round unknot `dz / dt = t / √(1 - t²)` at the height `t`. -/
theorem integral.slope_roundUnknot_downFoot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    integral.slope roundUnknot (0, downFoot t) = ((t / halfChord t : ℝ) : ℂ) := by
  have hr : ((halfChord t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (halfChord_pos h1 h2).ne'
  rw [integral.slope_roundUnknot, sin_downFoot h1.le h2.le, cos_downFoot]
  push_cast
  field_simp

/-- Along the chord of the round unknot at the height `t` the form `d log (z - z')` is
`d log (2 √(1 - t²)) = -t / (1 - t²) dt`. -/
theorem integral.chordForm_roundUnknot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    integral.chordForm roundUnknot ((0, upFoot t), (0, downFoot t))
      = ((-t / (1 - t ^ 2) : ℝ) : ℂ) := by
  have hr := halfChord_pos h1 h2
  have hr2 := halfChord_sq h1.le h2.le
  unfold integral.chordForm
  simp only
  rw [integral.slope_roundUnknot_upFoot h1 h2, integral.slope_roundUnknot_downFoot h1 h2,
    integral.planar_roundUnknot, integral.planar_roundUnknot, cos_upFoot, cos_downFoot,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  congr 1
  rw [← hr2]
  field_simp
  ring

/-! ### The integral over a slab -/

/-- The sum over the chords of the round unknot, integrated over a slab between its extrema. Let
`0 ≤ a ≤ b < 1`, and let `w` be a weight of chords whose value on the chord of the round unknot
at each height `0 < t < 1` is `σ` times `t / (1 - t²)`. Then the integral over the heights
`a < t < b` of the sum of the weights of the pairings with one chord is `σ` times
`(log (1 - a²) - log (1 - b²)) / 2`. -/
theorem integral.setIntegral_roundUnknot_oneChord (σ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < 1) (w : (Fin 1 × ℝ) × (Fin 1 × ℝ) → ℂ)
    (hw : ∀ t, 0 < t → t < 1 →
      w ((0, upFoot t), (0, downFoot t)) = σ * ((t / (1 - t ^ 2) : ℝ) : ℂ)) :
    ∫ τ in {τ : Fin 1 → ℝ | StrictMono τ ∧ ∀ j, (a < τ j ∧ τ j < b) ∧
        ∀ s : ℝ, roundUnknot.height 0 s = τ j → deriv (roundUnknot.height 0) s ≠ 0},
      ∑ᶠ P ∈ integral.pairings roundUnknot (OnCircles.mk ![[0, 0]] (by decide)) τ, ∏ j, w (P j)
      = σ * (((Real.log (1 - a ^ 2) - Real.log (1 - b ^ 2)) / 2 : ℝ) : ℂ) := by
  -- the domain of integration
  have hdom : {τ : Fin 1 → ℝ | StrictMono τ ∧ ∀ j, (a < τ j ∧ τ j < b) ∧
      ∀ s : ℝ, roundUnknot.height 0 s = τ j → deriv (roundUnknot.height 0) s ≠ 0} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo a b := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.forall_fin_one, Set.mem_Ioo]
    constructor
    · exact fun h => h.2.1
    · intro h
      have h' : a < τ 0 ∧ τ 0 < b := h
      exact ⟨Subsingleton.strictMono τ, h, fun s hs =>
        deriv_height_roundUnknot_ne_zero (by linarith [h'.1]) (by linarith [h'.2]) hs⟩
  rw [hdom]
  -- the sum over the chords at one level
  have key : ∀ τ ∈ (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo a b,
      (∑ᶠ P ∈ integral.pairings roundUnknot (OnCircles.mk ![[0, 0]] (by decide)) τ,
        ∏ j, w (P j)) = σ * ((τ 0 / (1 - τ 0 ^ 2) : ℝ) : ℂ) := by
    intro τ hτ
    have h0 : 0 < τ 0 := lt_of_le_of_lt ha hτ.1
    have h1 : τ 0 < 1 := lt_trans hτ.2 hb
    have hset : integral.pairings roundUnknot (OnCircles.mk ![[0, 0]] (by decide)) τ =
        {P | P 0 ∈ ({((0, upFoot (τ 0)), (0, downFoot (τ 0)))} :
          Set ((Fin 1 × ℝ) × (Fin 1 × ℝ)))} := by
      ext P
      unfold integral.pairings
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, ofEndpoints_one_eq, and_true,
        Set.mem_singleton_iff]
      exact integral.isChord_roundUnknot_of_nonneg h0.le h1 (P 0)
    rw [hset, finsum_mem_pairing_one, finsum_mem_singleton, hw _ h0 h1]
  rw [setIntegral_congr_fun
    ((MeasurableEquiv.funUnique (Fin 1) ℝ).measurable measurableSet_Ioo) key]
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun t => σ * ((t / (1 - t ^ 2) : ℝ) : ℂ)) (Set.Ioo a b)
  rw [show (∫ τ in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo a b,
      σ * ((τ 0 / (1 - τ 0 ^ 2) : ℝ) : ℂ)) = _ from hmp]
  -- the integral of `t / (1 - t²)`
  have hpos : ∀ u ∈ Set.Icc a b, 0 < 1 - u ^ 2 := by
    intro u hu
    have h0 : 0 ≤ u := le_trans ha hu.1
    have h1 : u < 1 := lt_of_le_of_lt hu.2 hb
    nlinarith
  have hder : ∀ u ∈ Set.Icc a b,
      HasDerivAt (fun u : ℝ => -(Real.log (1 - u ^ 2)) / 2) (u / (1 - u ^ 2)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
      simpa using ((hasDerivAt_id u).pow 2).const_sub 1
    have h := ((Real.hasDerivAt_log (hpos u hu).ne').comp u h1).neg.div_const 2
    have e : -((1 - u ^ 2)⁻¹ * -(2 * u)) / 2 = u / (1 - u ^ 2) := by
      have := (hpos u hu).ne'
      field_simp
    rw [e] at h
    exact h
  have hint : IntervalIntegrable (fun u : ℝ => u / (1 - u ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_id.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun u hu => (hpos u hu).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun u : ℝ => -(Real.log (1 - u ^ 2)) / 2) (f' := fun u : ℝ => u / (1 - u ^ 2))
    (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
    (fun u hu => hder u (Set.Ioo_subset_Icc_self hu)) hint
  rw [integral_const_mul, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, hftc]
  congr 2
  ring

/-- From the height `0` to the height `1/2` the chord of the round unknot shrinks from the length
`2` to the length `√3`: the logarithm of the ratio of the lengths is `log (4/3) / 2`. -/
theorem log_one_sub_sq_half :
    (Real.log (1 - (0 : ℝ) ^ 2) - Real.log (1 - (1 / 2 : ℝ) ^ 2)) / 2 = Real.log (4 / 3) / 2 := by
  have h : (1 : ℝ) - (1 / 2) ^ 2 = (4 / 3)⁻¹ := by norm_num
  rw [h, Real.log_inv]
  norm_num

end Kontsevich

end
