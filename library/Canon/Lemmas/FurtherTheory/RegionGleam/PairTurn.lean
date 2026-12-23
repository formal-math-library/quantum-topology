/-
The turning of a pair of pushed points, and its change with the chart.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.SideTurn

/-!
# Turnings of pairs

The turning of a labelled pair of curves of pushed points is the sum of the turnings of the two
side values.  In a second chart it is the sign of the sheet's map times the first, up to the
difference at the ends of one function of the pair.

## Main definitions

* `FurtherTheory.RegionGleam.sideTurn`, `FurtherTheory.RegionGleam.pairTurn`: the turnings.
* `FurtherTheory.RegionGleam.TurnLaw`: a comparison of side values in two charts.

## Main results

* `FurtherTheory.RegionGleam.pairTurn_transition`: labelled pairs of curves.
* `FurtherTheory.RegionGleam.TurnLaw.eq_of_real`: curves with real side values.
-/

noncomputable section

open Set Topology

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [TopologicalSpace E]

/-- The turning of the side value of sign `σ` along a curve. -/
def sideTurn (g : (Fin 4 → ℝ) → E) (κ : Fin 3) (σ : ℝ) (γ : unitInterval → E) : ℝ :=
  (Complex.logChange fun t => sideValue g κ σ (γ t)).im

/-- The turning of a labelled pair of curves. -/
def pairTurn (g : (Fin 4 → ℝ) → E) (κ : Fin 3) (α β : unitInterval → E) : ℝ :=
  sideTurn g κ 1 α + sideTurn g κ (-1) β

/-- On `U` the side value of sign `τ` in the second chart vanishes only with that of sign `σ` in
the first, and turns `m` times as often up to the difference of `Λ` at the ends. -/
structure TurnLaw (g g' : (Fin 4 → ℝ) → E) (κ κ' : Fin 3) (σ τ m : ℝ) (U : Set E) (Λ : E → ℝ) :
    Prop where
  ne : ∀ e ∈ U, sideValue g κ σ e ≠ 0 → sideValue g' κ' τ e ≠ 0
  turn : ∀ γ : unitInterval → E, Continuous γ → (∀ t, γ t ∈ U ∧ sideValue g κ σ (γ t) ≠ 0) →
    sideTurn g' κ' τ γ = m * sideTurn g κ σ γ + (Λ (γ 1) - Λ (γ 0))

variable {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {σ τ m η : ℝ} {U U' V : Set E} {Λ Λ' : E → ℝ}
  {α β α' β' γ : unitInterval → E}

/-- A law holds on a smaller set. -/
theorem TurnLaw.mono (h : TurnLaw g g' κ κ' σ τ m U Λ) (hV : V ⊆ U) :
    TurnLaw g g' κ κ' σ τ m V Λ :=
  ⟨fun e he => h.ne e (hV he), fun γ hγ hmem => h.turn γ hγ fun t => ⟨hV (hmem t).1, (hmem t).2⟩⟩

omit [TopologicalSpace E] in
/-- Turnings of curves with the same values agree. -/
theorem sideTurn_congr {σ' : ℝ} (h : ∀ t, sideValue g κ σ (γ t) = sideValue g κ σ' (γ t)) :
    sideTurn g κ σ γ = sideTurn g κ σ' γ := by
  rw [sideTurn, sideTurn, funext h]

omit [TopologicalSpace E] in
/-- A curve with real side values off zero does not turn. -/
theorem sideTurn_eq_zero (hc : Continuous fun t => sideValue g κ σ (γ t))
    (hne : ∀ t, sideValue g κ σ (γ t) ≠ 0) (him : ∀ t, (sideValue g κ σ (γ t)).im = 0) :
    sideTurn g κ σ γ = 0 := by
  set F := fun t => sideValue g κ σ (γ t)
  have hre : ∀ t, (F t).re ≠ 0 := fun t e => hne t (Complex.ext e (him t))
  let c : ℂ := if 0 < (F 0).re then 1 else -1
  have hcc : c ≠ 0 ∧ c.im = 0 ∧ (c.re = 1 ∨ c.re = -1) ∧ 0 < c.re * (F 0).re := by
    by_cases h : 0 < (F 0).re
    · simp [c, h]
    · simp [c, h, lt_of_le_of_ne (not_lt.1 h) (hre 0)]
  have hpos : ∀ t, 0 < c.re * (F t).re := fun t => by
    by_contra hle
    obtain ⟨s, -, hs⟩ := (isPreconnected_univ (α := unitInterval)).intermediate_value
      (mem_univ t) (mem_univ 0) (f := fun s => c.re * (F s).re)
      ((continuous_const.mul (Complex.continuous_re.comp hc)).continuousOn)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, hcc.2.2.2.le⟩)
    rcases mul_eq_zero.1 hs with h | h
    · rcases hcc.2.2.1 with h' | h' <;> simp [h'] at h
    · exact hre s h
  have hlog : ∀ t, (Complex.log (c * F t)).im = 0 := fun t => by
    rw [Complex.log_im, Complex.arg_eq_zero_iff]
    simp [F, hcc.2.1, him t, (hpos t).le]
  rw [sideTurn, ← Complex.logChange_const_mul hcc.1 hc hne,
    Complex.logChange_of_mem_slitPlane (γ := fun s => c * F s) (continuous_const.mul hc) fun t => by
      rw [Complex.mem_slitPlane_iff]; left; simpa [hcc.2.1] using hpos t,
    Complex.sub_im, hlog, hlog, sub_zero]

/-- Along a curve whose side values are real in both charts the function does not change. -/
theorem TurnLaw.eq_of_real (h : TurnLaw g g' κ κ' σ τ m U Λ) (hγ : Continuous γ)
    (hmem : ∀ t, γ t ∈ U ∧ sideValue g κ σ (γ t) ≠ 0)
    (hc : Continuous fun t => sideValue g κ σ (γ t))
    (hc' : Continuous fun t => sideValue g' κ' τ (γ t))
    (him : ∀ t, (sideValue g κ σ (γ t)).im = 0) (him' : ∀ t, (sideValue g' κ' τ (γ t)).im = 0) :
    Λ (γ 1) = Λ (γ 0) := by
  have e := h.turn γ hγ hmem
  rw [sideTurn_eq_zero hc (fun t => (hmem t).2) him,
    sideTurn_eq_zero hc' (fun t => h.ne _ (hmem t).1 (hmem t).2) him'] at e
  linarith

omit [TopologicalSpace E] in
/-- Exchanging the labels where the two side values agree does not change the turning. -/
theorem pairTurn_swap (hα : ∀ t, sideValue g κ 1 (α t) = sideValue g κ (-1) (α t))
    (hβ : ∀ t, sideValue g κ 1 (β t) = sideValue g κ (-1) (β t)) :
    pairTurn g κ β α = pairTurn g κ α β := by
  rw [pairTurn, pairTurn, sideTurn_congr hβ, ← sideTurn_congr hα, add_comm]

/-- **Pairs in two charts.**  Labelled pairs of curves turn `m` times as often in the second
chart, up to the difference of the functions at the ends; the labels there are matched by `η`, or
are immaterial. -/
theorem pairTurn_transition (h : TurnLaw g g' κ κ' 1 (η * 1) m U Λ)
    (h' : TurnLaw g g' κ κ' (-1) (η * -1) m U' Λ') (hα : Continuous α) (hβ : Continuous β)
    (hαU : ∀ t, α t ∈ U ∧ sideValue g κ 1 (α t) ≠ 0)
    (hβU : ∀ t, β t ∈ U' ∧ sideValue g κ (-1) (β t) ≠ 0) (hη : η = 1 ∨ η = -1)
    (hlab : (η = 1 ∧ α' = α ∧ β' = β) ∨ (η = -1 ∧ α' = β ∧ β' = α) ∨
      ((∀ t, sideValue g' κ' 1 (α t) = sideValue g' κ' (-1) (α t)) ∧
        (∀ t, sideValue g' κ' 1 (β t) = sideValue g' κ' (-1) (β t)) ∧
          (α' = α ∧ β' = β ∨ α' = β ∧ β' = α))) :
    pairTurn g' κ' α' β' = m * pairTurn g κ α β +
      ((Λ (α 1) + Λ' (β 1)) - (Λ (α 0) + Λ' (β 0))) := by
  have e := h.turn α hα hαU
  have e' := h'.turn β hβ hβU
  have key : pairTurn g' κ' α' β' = sideTurn g' κ' (η * 1) α + sideTurn g' κ' (η * -1) β := by
    rcases hη with rfl | rfl
    · simp only [one_mul]
      rcases hlab with ⟨-, rfl, rfl⟩ | ⟨h1, -, -⟩ | ⟨ha, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rfl
      · norm_num at h1
      · rfl
      · exact pairTurn_swap ha hb
    · simp only [neg_mul_neg, mul_one]
      rw [add_comm]
      rcases hlab with ⟨h1, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨ha, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · norm_num at h1
      · rfl
      · exact (pairTurn_swap ha hb).symm
      · rfl
  rw [key, e, e', pairTurn]
  ring

end FurtherTheory.RegionGleam

end
