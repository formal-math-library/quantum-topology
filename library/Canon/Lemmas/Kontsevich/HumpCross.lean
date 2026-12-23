/-
The degree two part of the Kontsevich integral of the hump, in raw form.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Prod.Lex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.RealDeriv
import Canon.Lemmas.Kontsevich.HumpRatio
import Canon.Lemmas.Kontsevich.TriangleIntegral
import Canon.Lemmas.ChordDiagram.TwoChords

/-!
# Two crossing chords on the hump

The coefficient of the chord diagram with two crossing chords in the Kontsevich integral of the
hump is `1 / 24`.  This file proves the statement behind it, over the raw data of the hump: the
integral, over the pairs of regular levels `τ 0 > τ 1`, of the sum over the pairs of horizontal
chords at these levels whose diagram is the diagram of two crossing chords, of the product of
the signed chord forms, is `-π² / 6`.  The factor `(2πi)⁻² = -1 / (4π²)` then gives `1 / 24`.

Two chords cross only when both levels lie between the local minimum `1/2` and the maxima
`3/4`; there the crossing pairs are the same sixteen for all levels, the sum factorises, and the
two factors are the logarithmic derivatives of the cross ratio `U` of the four points of a level
and of `1 - U`, so that the integral is the dilogarithm integral of `TriangleIntegral.lean`.

## Main results

* `Kontsevich.isHumpChord_iff`: the chords of a level between `1/2` and `3/4`.
* `Kontsevich.humpPairings_eq`: the sixteen crossing pairs of chords.
* `Kontsevich.finsum_humpPairings`: the sum over the crossing pairs.
* `Kontsevich.integral_humpForm_cross`: the integral is `-π² / 6`.
* `Kontsevich.integral_cross_of_eq_hump`: the same for any height function and complex
  coordinate that agree with those of the hump, in the exact shape of the definition of the
  Kontsevich integral.
-/

open Set Real MeasureTheory ChordDiagram

noncomputable section

namespace Kontsevich

/-! ### Horizontal chords of the hump -/

/-- A horizontal chord of the hump at the height `τ`: a pair of points of the hump at that
height, each given by the number of its component (there is one) and its parameter in
`[0, 2π)`, listed in increasing order. -/
def IsHumpChord (τ : ℝ) (q : (Fin 1 × ℝ) × (Fin 1 × ℝ)) : Prop :=
  (0 ≤ q.1.2 ∧ q.1.2 < 2 * π) ∧ (0 ≤ q.2.2 ∧ q.2.2 < 2 * π) ∧
    humpHeight q.1.2 = τ ∧ humpHeight q.2.2 = τ ∧ toLex q.1 < toLex q.2

/-- On one circle the lexicographic order of points is the order of their parameters. -/
theorem toLex_lt_toLex_fin_one (x y : Fin 1 × ℝ) : toLex x < toLex y ↔ x.2 < y.2 := by
  rw [Prod.Lex.toLex_lt_toLex]
  have h1 : x.1 = y.1 := Subsingleton.elim _ _
  simp [h1]

/-- The chord joining two of the four points of the hump at a height between `1/2` and `3/4`. -/
def humpChord (τ : ℝ) (u : Fin 4 × Fin 4) : (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  ((0, humpPoint u.1 τ), (0, humpPoint u.2 τ))

/-- The chords of the hump at a height between `1/2` and `3/4` join two of its four points. -/
theorem isHumpChord_iff {τ : ℝ} (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4)
    (q : (Fin 1 × ℝ) × (Fin 1 × ℝ)) :
    IsHumpChord τ q ↔ ∃ u : Fin 4 × Fin 4, u.1 < u.2 ∧ q = humpChord τ u := by
  have hm := strictMono_humpPoint h1 h2
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨ha, hb, hha, hhb, hlt⟩
    obtain ⟨i, hi⟩ := exists_eq_humpPoint h1 h2 ⟨ha.1, ha.2⟩ hha
    obtain ⟨j, hj⟩ := exists_eq_humpPoint h1 h2 ⟨hb.1, hb.2⟩ hhb
    rw [toLex_lt_toLex_fin_one, hi, hj] at hlt
    refine ⟨(i, j), hm.lt_iff_lt.1 hlt, ?_⟩
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) hi) (Prod.ext (Subsingleton.elim _ _) hj)
  · rintro ⟨u, hu, rfl⟩
    have ha := humpPoint_mem_Ioo h1 h2 u.1
    have hb := humpPoint_mem_Ioo h1 h2 u.2
    have ha' : humpPoint u.1 τ < 2 * π := by linarith [ha.2]
    have hb' : humpPoint u.2 τ < 2 * π := by linarith [hb.2]
    refine ⟨⟨ha.1.le, ha'⟩, ⟨hb.1.le, hb'⟩,
      humpHeight_humpPoint h1 h2 _, humpHeight_humpPoint h1 h2 _, ?_⟩
    rw [toLex_lt_toLex_fin_one]
    exact hm hu

/-! ### The eight points of two levels -/

/-- The eight points of the hump at two heights `τ₁ < τ₀` between `1/2` and `3/4`, in increasing
order of their parameters. -/
def humpMerge (τ₀ τ₁ : ℝ) : Fin 8 → ℝ :=
  ![humpPoint 0 τ₁, humpPoint 0 τ₀, humpPoint 1 τ₀, humpPoint 1 τ₁,
    humpPoint 2 τ₁, humpPoint 2 τ₀, humpPoint 3 τ₀, humpPoint 3 τ₁]

/-- The places of the four points of the upper level among the eight points. -/
def humpUpperRank : Fin 4 → Fin 8 := ![1, 2, 5, 6]

/-- The places of the four points of the lower level among the eight points. -/
def humpLowerRank : Fin 4 → Fin 8 := ![0, 3, 4, 7]

/-- The points of the upper level among the eight points. -/
theorem humpMerge_upper (τ₀ τ₁ : ℝ) (i : Fin 4) :
    humpMerge τ₀ τ₁ (humpUpperRank i) = humpPoint i τ₀ := by
  fin_cases i <;> rfl

/-- The points of the lower level among the eight points. -/
theorem humpMerge_lower (τ₀ τ₁ : ℝ) (i : Fin 4) :
    humpMerge τ₀ τ₁ (humpLowerRank i) = humpPoint i τ₁ := by
  fin_cases i <;> rfl

/-- The eight points of two levels are listed in increasing order. -/
theorem strictMono_humpMerge {τ₀ τ₁ : ℝ} (h1 : 1 / 2 < τ₁) (h : τ₁ < τ₀) (h2 : τ₀ < 3 / 4) :
    StrictMono (humpMerge τ₀ τ₁) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h1' : 1 / 2 < τ₀ := h1.trans h
  have h2' : τ₁ < 3 / 4 := h.trans h2
  fin_cases i <;> simp [humpMerge]
  · exact humpPoint_zero_lt_of_lt h1 h h2
  · exact humpPoint_zero_lt_one h1' h2
  · exact humpPoint_one_lt_of_lt h1 h h2
  · exact (humpPoint_one_lt_pi_div_two h1).trans (pi_div_two_lt_humpPoint_two h1)
  · exact humpPoint_two_lt_of_lt h1 h h2
  · exact humpPoint_two_lt_three h1' h2
  · exact humpPoint_three_lt_of_lt h1 h h2

/-! ### Crossing pairs of chords -/

/-- For two chords of the hump at different heights, the diagram of the pair is the diagram of
two crossing chords exactly when the feet of the two chords alternate. -/
theorem ofEndpoints_pairing_eq_cross_iff {τ : Fin 2 → ℝ} (hτ : τ 1 ≠ τ 0)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hP : ∀ j, IsHumpChord (τ j) (P j)) :
    ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = OnCircles.mk ![[0, 1, 0, 1]] h ↔
      ((P 0).1.2 < (P 1).1.2 ∧ (P 1).1.2 < (P 0).2.2 ∧ (P 0).2.2 < (P 1).2.2) ∨
      ((P 1).1.2 < (P 0).1.2 ∧ (P 0).1.2 < (P 1).2.2 ∧ (P 1).2.2 < (P 0).2.2) := by
  refine ofEndpoints_two_eq_cross_iff _ h ?_ ?_ ?_
  · exact (toLex_lt_toLex_fin_one _ _).1 (hP 0).2.2.2.2
  · exact (toLex_lt_toLex_fin_one _ _).1 (hP 1).2.2.2.2
  · intro b b' hbb
    apply hτ
    have e0 : humpHeight ((bif b then (P 0).2 else (P 0).1).2) = τ 0 := by
      cases b
      · exact (hP 0).2.2.1
      · exact (hP 0).2.2.2.1
    have e1 : humpHeight ((bif b' then (P 1).2 else (P 1).1).2) = τ 1 := by
      cases b'
      · exact (hP 1).2.2.1
      · exact (hP 1).2.2.2.1
    rw [← e0, ← e1]
    exact congrArg humpHeight hbb.symm

/-- Two chords of the hump at different heights, the lower one below the height `1/2` of the
local minimum, do not form the diagram of two crossing chords. -/
theorem ofEndpoints_pairing_ne_cross {τ : Fin 2 → ℝ} (hlt : τ 1 < τ 0) (hhalf : τ 1 < 1 / 2)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hP : ∀ j, IsHumpChord (τ j) (P j)) :
    ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) ≠ OnCircles.mk ![[0, 1, 0, 1]] h := by
  rw [Ne, ofEndpoints_pairing_eq_cross_iff hlt.ne h hP]
  obtain ⟨ha, ha', hha, hha', hlt0⟩ := hP 0
  obtain ⟨hb, hb', hhb, hhb', hlt1⟩ := hP 1
  exact not_alternate_of_humpHeight_lt_half ⟨ha.1, ha.2⟩ ⟨ha'.1, ha'.2⟩ ⟨hb.1, hb.2⟩
    ⟨hb'.1, hb'.2⟩ (hha'.trans hha.symm) (hhb'.trans hhb.symm) (by rw [hhb, hha]; exact hlt)
    (by rw [hhb]; exact hhalf) ((toLex_lt_toLex_fin_one _ _).1 hlt0)
    ((toLex_lt_toLex_fin_one _ _).1 hlt1)

/-- The pairs of chords at two heights between `1/2` and `3/4` that cross: a chord of the upper
level from a right point to a left point, and a chord of the lower level from an outer point to
an inner point. Chords are named by the numbers of their end points. -/
def humpCrossing : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) ×ˢ
    ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))

/-- The chords of a crossing pair are named with their smaller end point first. -/
theorem lt_of_mem_humpCrossing :
    ∀ x ∈ humpCrossing, x.1.1 < x.1.2 ∧ x.2.1 < x.2.2 := by
  decide +kernel

/-- A pair of chords at two levels is a crossing pair exactly when the places of their end
points among the eight points alternate. -/
theorem mem_humpCrossing_iff : ∀ x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4),
    x.1.1 < x.1.2 → x.2.1 < x.2.2 → (x ∈ humpCrossing ↔
      (humpUpperRank x.1.1 < humpLowerRank x.2.1 ∧ humpLowerRank x.2.1 < humpUpperRank x.1.2 ∧
        humpUpperRank x.1.2 < humpLowerRank x.2.2) ∨
      (humpLowerRank x.2.1 < humpUpperRank x.1.1 ∧ humpUpperRank x.1.1 < humpLowerRank x.2.2 ∧
        humpLowerRank x.2.2 < humpUpperRank x.1.2)) := by
  decide +kernel

/-- The pairing made of a chord of the upper level and a chord of the lower level. -/
def humpPairing (τ : Fin 2 → ℝ) (x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :
    Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  ![humpChord (τ 0) x.1, humpChord (τ 1) x.2]

/-- The chord of the upper level in a pairing. -/
theorem humpPairing_zero (τ : Fin 2 → ℝ) (x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :
    humpPairing τ x 0 = humpChord (τ 0) x.1 := rfl

/-- The chord of the lower level in a pairing. -/
theorem humpPairing_one (τ : Fin 2 → ℝ) (x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :
    humpPairing τ x 1 = humpChord (τ 1) x.2 := rfl

/-- The pairings of chords of the hump at two heights `τ 1 < τ 0` between `1/2` and `3/4`
whose diagram is the diagram of two crossing chords. -/
theorem humpPairings_eq {τ : Fin 2 → ℝ} (h1 : 1 / 2 < τ 1) (hlt : τ 1 < τ 0) (h2 : τ 0 < 3 / 4)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
          OnCircles.mk ![[0, 1, 0, 1]] h} =
      humpPairing τ '' (humpCrossing : Set ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))) := by
  have h1' : 1 / 2 < τ 0 := h1.trans hlt
  have h2' : τ 1 < 3 / 4 := hlt.trans h2
  have hm := strictMono_humpMerge h1 hlt h2
  ext P
  constructor
  · rintro ⟨hP, hD⟩
    obtain ⟨u, hu, hPu⟩ := (isHumpChord_iff h1' h2 (P 0)).1 (hP 0)
    obtain ⟨v, hv, hPv⟩ := (isHumpChord_iff h1 h2' (P 1)).1 (hP 1)
    refine ⟨(u, v), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_humpCrossing_iff _ hu hv]
      rw [ofEndpoints_pairing_eq_cross_iff hlt.ne h hP, hPu, hPv] at hD
      simp only [humpChord, ← humpMerge_upper (τ 0) (τ 1), ← humpMerge_lower (τ 0) (τ 1),
        hm.lt_iff_lt] at hD
      exact hD
    · funext j
      fin_cases j
      · exact hPu.symm
      · exact hPv.symm
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_coe] at hx
    have hx' := lt_of_mem_humpCrossing x hx
    have hP : ∀ j, IsHumpChord (τ j) (humpPairing τ x j) := by
      intro j
      fin_cases j
      · exact (isHumpChord_iff h1' h2 _).2 ⟨x.1, hx'.1, rfl⟩
      · exact (isHumpChord_iff h1 h2' _).2 ⟨x.2, hx'.2, rfl⟩
    refine ⟨hP, ?_⟩
    rw [ofEndpoints_pairing_eq_cross_iff hlt.ne h hP]
    have hx2 := (mem_humpCrossing_iff x hx'.1 hx'.2).1 hx
    simp only [humpPairing_zero, humpPairing_one, humpChord, ← humpMerge_upper (τ 0) (τ 1),
      ← humpMerge_lower (τ 0) (τ 1), hm.lt_iff_lt]
    exact hx2

/-- Different pairs of chords give different pairings. -/
theorem humpPairing_injective {τ : Fin 2 → ℝ} (h1 : 1 / 2 < τ 1) (hlt : τ 1 < τ 0)
    (h2 : τ 0 < 3 / 4) : Function.Injective (humpPairing τ) := by
  have hm0 := (strictMono_humpPoint (h1.trans hlt) h2).injective
  have hm1 := (strictMono_humpPoint h1 (hlt.trans h2)).injective
  intro x y hxy
  have e0 := congrFun hxy 0
  have e1 := congrFun hxy 1
  rw [humpPairing_zero, humpPairing_zero, humpChord, humpChord, Prod.mk.injEq, Prod.mk.injEq,
    Prod.mk.injEq] at e0
  rw [humpPairing_one, humpPairing_one, humpChord, humpChord, Prod.mk.injEq, Prod.mk.injEq,
    Prod.mk.injEq] at e1
  exact Prod.ext (Prod.ext (hm0 e0.1.2) (hm0 e0.2.2)) (Prod.ext (hm1 e1.1.2) (hm1 e1.2.2))

/-- The sum over the crossing pairs of chords of the hump at two heights `τ 1 < τ 0` between
`1/2` and `3/4` of the products of the two chord forms. -/
theorem finsum_humpPairings {τ : Fin 2 → ℝ} (h1 : 1 / 2 < τ 1) (hlt : τ 1 < τ 0)
    (h2 : τ 0 < 3 / 4) (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ∑ᶠ P ∈ {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
          OnCircles.mk ![[0, 1, 0, 1]] h},
      ∏ j, (humpForm (P j).1.2 (P j).2.2 : ℂ) =
    ((-(humpRatioDeriv (τ 0) / humpRatio (τ 0) *
      (humpRatioDeriv (τ 1) / (1 - humpRatio (τ 1)))) : ℝ) : ℂ) := by
  have h1' : 1 / 2 < τ 0 := h1.trans hlt
  have h2' : τ 1 < 3 / 4 := hlt.trans h2
  rw [humpPairings_eq h1 hlt h2 h, finsum_mem_image (humpPairing_injective h1 hlt h2).injOn,
    finsum_mem_coe_finset]
  simp only [Fin.prod_univ_two, humpPairing_zero, humpPairing_one, humpChord]
  rw [humpCrossing, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have hU : ∑ x ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
      (humpForm (humpPoint x.1 (τ 0)) (humpPoint x.2 (τ 0)) : ℂ) =
        ((-(humpRatioDeriv (τ 0) / humpRatio (τ 0)) : ℝ) : ℂ) := by
    rw [← humpForm_upper_sum h1' h2, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    ring
  have hL : ∑ x ∈ ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)),
      (humpForm (humpPoint x.1 (τ 1)) (humpPoint x.2 (τ 1)) : ℂ) =
        ((humpRatioDeriv (τ 1) / (1 - humpRatio (τ 1)) : ℝ) : ℂ) := by
    rw [← humpForm_lower_sum h1 h2', Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    ring
  rw [hU, hL]
  push_cast
  ring

/-! ### The integral -/

/-- A function on `Fin 2` decreases strictly exactly when its second value is below the
first. -/
theorem strictAnti_fin_two_iff (τ : Fin 2 → ℝ) : StrictAnti τ ↔ τ 1 < τ 0 := by
  rw [Fin.strictAnti_iff_succ_lt, Fin.forall_fin_one]
  rfl

/-- The part of degree two of the Kontsevich integral of the hump, for the diagram of two
crossing chords and before the factor `(2πi)⁻²`: the integral over the pairs of regular levels
`τ 0 > τ 1` of the sum, over the pairs of chords at these levels that cross, of the product of
their chord forms, is `-π² / 6`. -/
theorem integral_humpForm_cross (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ∫ τ in {τ : Fin 2 → ℝ | StrictAnti τ ∧ ∀ j, -3 / 2 < τ j ∧ τ j < 3 / 4 ∧ τ j ≠ 1 / 2},
      ∑ᶠ P ∈ {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
            OnCircles.mk ![[0, 1, 0, 1]] h},
        ∏ j, (humpForm (P j).1.2 (P j).2.2 : ℂ) = -((π : ℂ) ^ 2 / 6) := by
  set G : (Fin 2 → ℝ) → ℂ := fun τ =>
    ∑ᶠ P ∈ {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
          OnCircles.mk ![[0, 1, 0, 1]] h},
      ∏ j, (humpForm (P j).1.2 (P j).2.2 : ℂ) with hG
  have hDom : MeasurableSet
      {τ : Fin 2 → ℝ | StrictAnti τ ∧ ∀ j, -3 / 2 < τ j ∧ τ j < 3 / 4 ∧ τ j ≠ 1 / 2} := by
    have e : {τ : Fin 2 → ℝ | StrictAnti τ ∧ ∀ j, -3 / 2 < τ j ∧ τ j < 3 / 4 ∧ τ j ≠ 1 / 2} =
        {τ : Fin 2 → ℝ | τ 1 < τ 0} ∩
          ⋂ j, (fun τ : Fin 2 → ℝ => τ j) ⁻¹' (Ioo (-3 / 2) (3 / 4) ∩ {1 / 2}ᶜ) := by
      ext τ
      simp [strictAnti_fin_two_iff, and_assoc]
    rw [e]
    exact (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      (MeasurableSet.iInter fun j => (measurable_pi_apply j)
        (measurableSet_Ioo.inter (measurableSet_singleton _).compl))
  have hTri : MeasurableSet {τ : Fin 2 → ℝ | 1 / 2 < τ 1 ∧ τ 1 < τ 0 ∧ τ 0 < 3 / 4} :=
    (measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
        (measurableSet_lt (measurable_pi_apply 0) measurable_const))
  have hsub : {τ : Fin 2 → ℝ | 1 / 2 < τ 1 ∧ τ 1 < τ 0 ∧ τ 0 < 3 / 4} ⊆
      {τ : Fin 2 → ℝ | StrictAnti τ ∧ ∀ j, -3 / 2 < τ j ∧ τ j < 3 / 4 ∧ τ j ≠ 1 / 2} := by
    rintro τ ⟨h1, hlt, h2⟩
    exact ⟨(strictAnti_fin_two_iff τ).2 hlt, Fin.forall_fin_two.2
      ⟨⟨by linarith, h2, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩⟩
  have hzero : ∀ τ ∈ {τ : Fin 2 → ℝ | StrictAnti τ ∧
      ∀ j, -3 / 2 < τ j ∧ τ j < 3 / 4 ∧ τ j ≠ 1 / 2} \
        {τ : Fin 2 → ℝ | 1 / 2 < τ 1 ∧ τ 1 < τ 0 ∧ τ 0 < 3 / 4}, G τ = 0 := by
    rintro τ ⟨⟨hanti, hreg⟩, hnot⟩
    have hlt := (strictAnti_fin_two_iff τ).1 hanti
    have hhalf : τ 1 < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      exact hnot ⟨lt_of_le_of_ne hge (hreg 1).2.2.symm, hlt, (hreg 0).2.1⟩
    have hS : {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | (∀ j, IsHumpChord (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
          OnCircles.mk ![[0, 1, 0, 1]] h} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun P hP =>
        ofEndpoints_pairing_ne_cross hlt hhalf h hP.1 hP.2
    simp only [hG]
    rw [hS, finsum_mem_empty]
  have hval : ∀ τ ∈ {τ : Fin 2 → ℝ | 1 / 2 < τ 1 ∧ τ 1 < τ 0 ∧ τ 0 < 3 / 4},
      G τ = ((-(humpRatioDeriv (τ 0) / humpRatio (τ 0) *
        (humpRatioDeriv (τ 1) / (1 - humpRatio (τ 1)))) : ℝ) : ℂ) :=
    fun τ hτ => finsum_humpPairings hτ.1 hτ.2.1 hτ.2.2 h
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDom hsub hzero,
    setIntegral_congr_fun hTri hval, integral_complex_ofReal, integral_neg,
    integral_triangle_fin_two (by norm_num) measurable_humpRatio measurable_humpRatioDeriv
      continuousOn_humpRatio (fun x hx => hasDerivAt_humpRatio hx.1 hx.2)
      (fun x hx => humpRatioDeriv_pos hx.1 hx.2) humpRatio_half humpRatio_three_quarters]
  push_cast
  ring

/-! ### The integral in terms of a height and a complex coordinate -/

/-- The sign of a point of the hump as a complex number. -/
theorem humpSign_ofReal (s : ℝ) :
    ((humpSign s : ℝ) : ℂ) = if deriv humpHeight s < 0 then -1 else 1 := by
  unfold humpSign
  split_ifs <;> simp

/-- The derivative of the abscissa of the hump, read as a complex number. -/
theorem deriv_ofReal_cos (s : ℝ) :
    deriv (fun s : ℝ => (Real.cos s : ℂ)) s = ((-Real.sin s : ℝ) : ℂ) :=
  (Real.hasDerivAt_cos s).ofReal_comp.deriv

/-- The signed chord form of the hump as a complex number, in terms of the height and of the
complex coordinate `z = cos s`. -/
theorem humpForm_ofReal (s s' : ℝ) :
    ((humpForm s s' : ℝ) : ℂ) =
      (if deriv humpHeight s < 0 then (-1 : ℂ) else 1) *
        (if deriv humpHeight s' < 0 then (-1 : ℂ) else 1) *
        ((deriv (fun s : ℝ => (Real.cos s : ℂ)) s / (deriv humpHeight s : ℝ) -
            deriv (fun s : ℝ => (Real.cos s : ℂ)) s' / (deriv humpHeight s' : ℝ)) /
          ((Real.cos s : ℂ) - (Real.cos s' : ℂ))) := by
  rw [← humpSign_ofReal, ← humpSign_ofReal, deriv_ofReal_cos, deriv_ofReal_cos, humpForm,
    humpSlope, humpSlope]
  push_cast
  ring

/-- The regular levels of the hump, with points given by a component and a parameter. -/
theorem humpHeight_regular_iff' (τ : ℝ) :
    ((∃ p q : Fin 1 × ℝ, humpHeight p.2 < τ ∧ τ < humpHeight q.2) ∧
        ∀ (_ : Fin 1) (s : ℝ), humpHeight s = τ → deriv humpHeight s ≠ 0) ↔
      -3 / 2 < τ ∧ τ < 3 / 4 ∧ τ ≠ 1 / 2 := by
  rw [← humpHeight_regular_iff]
  constructor
  · rintro ⟨⟨p, q, h⟩, h'⟩
    exact ⟨⟨p.2, q.2, h⟩, h' 0⟩
  · rintro ⟨⟨s, t, h⟩, h'⟩
    exact ⟨⟨(0, s), (0, t), h⟩, fun _ => h'⟩

/-- The part of degree two of the Kontsevich integral, for the diagram of two crossing chords
and before the factor `(2πi)⁻²`, of any closed curve with one component whose height is the
height of the hump and whose complex coordinate is `z = cos s`: the integral over the pairs of
regular levels `τ 0 > τ 1` of the sum over the pairs of horizontal chords with crossing diagram
of the product of the signed forms `(dz - dz') / (z - z')` is `-π² / 6`. -/
theorem integral_cross_of_eq_hump (ht : Fin 1 → ℝ → ℝ) (z : Fin 1 → ℝ → ℂ)
    (hht : ∀ i, ht i = humpHeight) (hz : ∀ i s, z i s = (Real.cos s : ℂ))
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ∫ τ in {τ : Fin 2 → ℝ | StrictAnti τ ∧ ∀ j,
        (∃ p q : Fin 1 × ℝ, ht p.1 p.2 < τ j ∧ τ j < ht q.1 q.2) ∧
          ∀ (i : Fin 1) (s : ℝ), ht i s = τ j → deriv (ht i) s ≠ 0},
      ∑ᶠ P ∈ {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
          (∀ j, (0 ≤ (P j).1.2 ∧ (P j).1.2 < 2 * π) ∧ (0 ≤ (P j).2.2 ∧ (P j).2.2 < 2 * π) ∧
            ht (P j).1.1 (P j).1.2 = τ j ∧ ht (P j).2.1 (P j).2.2 = τ j ∧
              toLex (P j).1 < toLex (P j).2) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) =
            OnCircles.mk ![[0, 1, 0, 1]] h},
        ∏ j, ((if deriv (ht (P j).1.1) (P j).1.2 < 0 then (-1 : ℂ) else 1) *
          (if deriv (ht (P j).2.1) (P j).2.2 < 0 then (-1 : ℂ) else 1) *
          ((deriv (z (P j).1.1) (P j).1.2 / (deriv (ht (P j).1.1) (P j).1.2 : ℝ) -
              deriv (z (P j).2.1) (P j).2.2 / (deriv (ht (P j).2.1) (P j).2.2 : ℝ)) /
            (z (P j).1.1 (P j).1.2 - z (P j).2.1 (P j).2.2))) = -((π : ℂ) ^ 2 / 6) := by
  obtain rfl : ht = fun _ => humpHeight := funext hht
  obtain rfl : z = fun _ s => (Real.cos s : ℂ) := funext fun i => funext (hz i)
  have key := integral_humpForm_cross h
  simp only [humpForm_ofReal, IsHumpChord] at key
  simp only [humpHeight_regular_iff']
  exact key

end Kontsevich
