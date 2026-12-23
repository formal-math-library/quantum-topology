/-
Signs of operators over a line which become complex linear beside a static operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums

/-!
# Complex structures on pairs

An operator `1 + b R` over a line need not become complex linear by itself.  It is enough that it
does so beside a static operator, for a complex structure on pairs of values, which may exchange the
values of the two operators.  Then its coherent sign is the product of two numbers, which belong to
the limits.

A turn which keeps the signs, for example a gauge transformation, carries each limit to another one.
The numbers of both are equal if this is so for one limit, where the operator that joins them may
be complex linear.

## Main results

* `FurtherProofs.InstantonKnot.IsSignedLine.exists_degree`: degrees of limits.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_linear_of_pair`: **the signs of operators which
  become complex linear beside a static operator.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory WithLp
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Lines

variable {ι 𝓛 : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
  {σ : 𝓛 → 𝓛 → BorderFunction E F}

/-- **Degrees of limits.** -/
theorem IsSignedLine.exists_degree [l.NeBot] [CompleteSpace E] [CompleteSpace F]
    (h : IsSignedLine l Y 𝒟 σ) : ∃ d : 𝓛 → ZMod 2, ∀ s t, HasParity (𝒟 s t) (d s + d t) := by
  rcases isEmpty_or_nonempty 𝓛 with h𝓛 | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ => 0, fun s => h𝓛.elim s⟩
  choose d hd using fun s => (h.isOperatorClass s₀ s).exists_hasParity
  refine ⟨d, fun s t => ?_⟩
  obtain ⟨e, he⟩ := (h.isOperatorClass s t).exists_hasParity
  obtain ⟨i, hi⟩ := (h.isGlueing s₀ s t).exists
  rwa [(hd t).unique (hi.hasParity (hd s) he) (h.isOperatorClass s₀ t), ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

/-- Labels which name the same limits. -/
theorem IsSignedLine.comp {𝓜 : Type*} (h : IsSignedLine l Y 𝒟 σ) (o : 𝓜 → 𝓛) :
    IsSignedLine l Y (fun s t => 𝒟 (o s) (o t)) fun s t => σ (o s) (o t) :=
  ⟨fun r s t => h.isGlueing (o r) (o s) (o t), fun s t => h.orients (o s) (o t),
    fun r s t => h.multiplies (o r) (o s) (o t)⟩

end Lines

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {J₀ C : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)} {σ : ℝ} {hσ : σ * σ = 1}
  {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H} {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **The sign of a static operator** is one. -/
theorem IsGreenLine.static_eq_one (h : IsGreenLine hσ R β τ) (s : 𝓛) :
    τ s s (withoutBorder (greenOperator R (.const ℝ (β s)))) = 1 := by
  obtain ⟨a, ha⟩ := (h.isSignedLine.multiplies s s s).exists
  have h1 : greenOperator R (.const ℝ (β s)) ∈ greenHull σ R (β s) (β s) :=
    subset_hull _ (const_mem_greenOperators σ R _)
  have h2 := isInvertible_withoutBorder (h.isInvertible s)
  have h3 := ha.eq_of_isSplitting (S := withoutBorder (greenOperator R (.const ℝ (β s))))
    (S₀ := withoutBorder (greenOperator R (.const ℝ (β s)))) h1 h1 h1 h2 h2
    (h.isGreen.isSplitting hσ a (const_mem_greenOperators σ R (β s)))
  have h4 := (h.isSignedLine.orients s s).mul_self
    (S := withoutBorder (greenOperator R (.const ℝ (β s)))) h1 h2
  rw [h4] at h3
  exact h3.trans (one_mul 1)

/-- The identity keeps the signs of limits which have the same name. -/
private theorem keepsLine_refl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {σ : 𝓛 → 𝓛 → BorderFunction E F} {φ : 𝓛 → 𝓛}
    (h : ∀ s t, 𝒟 (φ s) (φ t) = 𝒟 s t ∧ σ (φ s) (φ t) = σ s t) :
    KeepsLine φ (.refl ℝ E) (.refl ℝ F) 𝒟 σ := by
  refine ⟨fun {s t T} hT => ?_, fun {s t p q S} _ _ => ?_⟩
  · rw [(h s t).1]
    exact hT
  · rw [(h s t).2]
    rfl

/-- Two static operators side by side. -/
private theorem greenSum_greenOperator (β β' : H →L[ℝ] H) :
    greenSum (greenOperator R (.const ℝ β)) (greenOperator R (.const ℝ β')) =
      greenOperator (greenSum R R) (.const ℝ (termSum β β')) := by
  refine ContinuousLinearMap.ext fun f => (lpProd H H volume).injective ?_
  rw [lpProd_greenSum, lpProd_greenOperator (b := .const ℝ β) (b' := .const ℝ β') fun _ => rfl]

private theorem corner_greenTogether_mem {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (h : corner S ∈ greenHull σ R β₀ β₁) (β : H →L[ℝ] H) :
    corner (greenTogether S (withoutBorder (greenOperator R (.const ℝ β)))) ∈
      greenHull σ (greenSum R R) (termSum β₀ β) (termSum β₁ β) := by
  rw [greenTogether, corner_carried, corner_together]
  exact mem_pairHull.1
    (prodMap_mem_pairHull h (subset_hull _ (const_mem_greenOperators σ R β)))

private theorem isInvertible_greenTogether {β : H →L[ℝ] H} {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)} (h : S.IsInvertible)
    (h' : (greenOperator R (.const ℝ β)).IsInvertible) :
    (greenTogether S (withoutBorder (greenOperator R (.const ℝ β)))).IsInvertible :=
  isInvertible_carried (isInvertible_together h (isInvertible_withoutBorder h'))

private theorem greenTogether_withoutBorder (T T' : PathOperator H) :
    greenTogether (withoutBorder T) (withoutBorder T') = withoutBorder (greenSum T T') :=
  (eq_withoutBorder _).trans (congrArg withoutBorder
    ((corner_carried _).trans (by rw [corner_together]; rfl)))

/-- Operators without further unknowns and equations which become complex linear. -/
theorem StaysBelow.together {J : ℝ →ᵇ WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    {T T' : PathOperator H} (h : StaysBelow (greenSum R R) J (greenSum T T')) :
    BecomesLinear (greenSum R R) J (greenTogether (withoutBorder T) (withoutBorder T')) := by
  rw [greenTogether_withoutBorder]
  exact h.becomesLinear

/-- Terms of pairs of which the first one is turned. -/
private theorem turnedLimit_unitSum (v : (H →L[ℝ] H)ˣ) (w β β' : H →L[ℝ] H) :
    turnedLimit (unitSum v 1) (termSum w 0) (termSum β β') = termSum (turnedLimit v w β) β' := by
  have h1 : (unitSum v (1 : (H →L[ℝ] H)ˣ)).1 * termSum β β' - termSum w 0 =
      termSum (v.1 * β - w) (1 * β' - 0) := rfl
  have h2 : termSum (v.1 * β - w) (1 * β' - 0) * (unitSum v (1 : (H →L[ℝ] H)ˣ))⁻¹.1 =
      termSum ((v.1 * β - w) * v⁻¹.1) ((1 * β' - 0) * 1) := rfl
  rw [turnedLimit, h1, h2, one_mul, sub_zero, mul_one]
  rfl

variable [CompleteSpace H]

/-- The signs of operators beside static ones. -/
private theorem IsGreenLine.exists_pairs (h : IsGreenLine hσ R β τ) (o : 𝓛 → 𝓛) :
    ∃ τ', IsGreenLine hσ (greenSum R R) (fun s => termSum (β s) (β (o s))) τ' ∧ (∀ {s t p q}
      {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}, Even p → Even q →
        o s = o t → corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible → τ' s t (greenTogether S
          (withoutBorder (greenOperator R (.const ℝ (β (o s)))))) = τ s t S) ∧
      ∀ {φ v w} (hv : IsTurn R (constTurn v) (.const ℝ w)),
        KeepsLine φ hv.unknowns (turnValues (constTurn v))
          (fun s t => greenHull σ R (β s) (β t)) τ → (∀ s, o (φ s) = o s) →
        KeepsLine φ (hv.sum_const (isTurn_one R)).unknowns (turnValues (constTurn (unitSum v 1)))
          (fun s t => greenHull σ (greenSum R R) (termSum (β s) (β (o s)))
            (termSum (β t) (β (o t)))) τ' := by
  obtain ⟨d, hd⟩ := h.isSignedLine.exists_degree
  obtain ⟨τ', h1, h2, h3⟩ := h.exists_sum (β₂ := fun s => β (o s)) (d := fun s => d (o s))
    ⟨h.isGreen, fun s => h.isInvertible (o s), h.isSignedLine.comp o⟩ fun s t => hd (o s) (o t)
  have h4 (s t) (hst : o s = o t) : greenOperator R (.const ℝ (β (o s))) ∈
      greenHull σ R (β (o s)) (β (o t)) ∧
        τ (o s) (o t) (withoutBorder (greenOperator R (.const ℝ (β (o s))))) = 1 := by
    rw [← hst]
    exact ⟨subset_hull _ (const_mem_greenOperators σ R _), h.static_eq_one (o s)⟩
  refine ⟨τ', h1, fun {s t p q S} hp hq hst hS hi => ?_, fun {φ v w} hv hk hφ => ?_⟩
  · obtain ⟨n, hn⟩ := hp.add hq
    rw [h2 (S₂ := withoutBorder (greenOperator R (.const ℝ (β (o s))))) hS (h4 s t hst).1 hi
      (isInvertible_withoutBorder (h.isInvertible (o s))), (h4 s t hst).2,
      (hp.mul_right _).neg_one_pow, hn, Nat.cast_add, CharTwo.add_self_eq_zero, mul_zero]
    simp
  · have h5 : KeepsLine φ (.refl ℝ (SquarePaths H)) (.refl ℝ (SquarePaths H))
        (fun s t => greenHull σ R (β (o s)) (β (o t))) fun s t => τ (o s) (o t) :=
      keepsLine_refl fun s t =>
        ⟨congrArg₂ (fun a b => greenHull σ R (β a) (β b)) (hφ s) (hφ t), congrArg₂ τ (hφ s) (hφ t)⟩
    rw [← hv.pairIso_unknowns (isTurn_one R), ← pairIso_turnValues, unknowns_one, turnValues_one]
    exact h3 hk h5 fun s => congrArg d (hφ s)

/-- **The signs of operators which become complex linear beside a static operator.**  The turn `v`
keeps the signs, and it commutes with the complex structures if it acts on the first operator only.
Then the signs of the limits `s` and `φ s` are equal, if a complex linear operator between such a
pair of limits has the sign one. -/
theorem IsGreenLine.exists_linear_of_pair (h : IsGreenLine hσ R β τ)
    (hJ : IsComplexFor (greenSum R R) J₀ C) (o : 𝓛 → 𝓛)
    {u : 𝓛 → unitInterval → (WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))ˣ}
    {c : 𝓛 → unitInterval → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    {j : 𝓛 → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (huc : ∀ s, IsTurnPath σ (greenSum R R) (fun z => (constTurn (u s z)).1)
      (fun z => .const ℝ (c s z)) (fun z => ((u s z).1, c s z)) fun z => ((u s z).1, c s z))
    (hj : ∀ s, (u s 1).1 * j s = J₀ * (u s 1).1)
    (hb : ∀ s, StaysBelow (greenSum R R) (.const ℝ (j s)) (greenSum
      (greenOperator R (.const ℝ (β s))) (greenOperator R (.const ℝ (β (o s)))))) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ (∀ {s t}
      {U : unitInterval → (ℝ →ᵇ WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))ˣ} {B J}, o s = o t →
      IsTurnPath σ (greenSum R R) (fun z => (U z).1) B (fun z => ((u s z).1, c s z))
        (fun z => ((u t z).1, c t z)) →
      (U 1).1 * J = .const ℝ J₀ * (U 1).1 → ∀ {p q}
        {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}, Even p → Even q →
          corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible → BecomesLinear (greenSum R R) J
            (greenTogether S (withoutBorder (greenOperator R (.const ℝ (β (o s)))))) →
          τ s t S = ρ s * ρ t) ∧
      (IsInverse R → ∀ {φ v w} (hv : IsTurn R (constTurn v) (.const ℝ w)),
        KeepsLine φ hv.unknowns (turnValues (constTurn v))
          (fun s t => greenHull σ R (β s) (β t)) τ → (∀ s, β (φ s) = turnedLimit v w (β s)) →
        (∀ s, o (φ s) = o s ∧ u (φ s) = u s ∧ c (φ s) = c s ∧
          ∀ z, u s z * unitSum v 1 = unitSum v 1 * u s z) →
        J₀ * (unitSum v 1).1 = (unitSum v 1).1 * J₀ → ∀ {b p q}
          {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}, Even p → Even q →
            corner S ∈ greenHull σ R (β b) (β (φ b)) → S.IsInvertible →
            BecomesLinear (greenSum R R) (.const ℝ (j b))
              (greenTogether S (withoutBorder (greenOperator R (.const ℝ (β (o b)))))) →
            τ b (φ b) S = 1 → ∀ s, ρ (φ s) = ρ s) := by
  obtain ⟨τ', h1, h2, h3⟩ := h.exists_pairs o
  simp only [greenSum_greenOperator] at hb
  obtain ⟨ρ, hρ, h4, h5⟩ := h1.exists_linear_of_turn hJ huc hj hb
  refine ⟨ρ, hρ, fun {s t U B J} hst hU hJ' {p q S} hp hq hS hi hSb => ?_,
    fun hR {φ v w} hv hk hβ hφ hJv {b p q S} hp hq hS hi hSb hS1 s => ?_⟩
  · rw [← h2 hp hq hst hS hi]
    exact h4 hU hJ' (p := p + 0) (q := q + 0) hp hq
      (by rw [← hst]; exact corner_greenTogether_mem hS (β (o s)))
      (isInvertible_greenTogether hi (h.isInvertible (o s))) hSb
  · have h6 (s : 𝓛) : termSum (β (φ s)) (β (o (φ s))) =
        turnedLimit (unitSum v 1) (termSum w 0) (termSum (β s) (β (o s))) := by
      rw [turnedLimit_unitSum, (hφ s).1, hβ]
    have h7 := h5 (hR.sum hR) (hv.sum_const (isTurn_one R)) (h3 hv hk fun s => (hφ s).1) h6
      (fun s => (hφ s).2) hJv s b
    have h8 : IsTurnPath σ (greenSum R R) (fun z => (constTurn (u b z)).1)
        (fun z => .const ℝ (c b z)) (fun z => ((u b z).1, c b z))
        fun z => ((u (φ b) z).1, c (φ b) z) := by
      rw [(hφ b).2.1, (hφ b).2.2.1]
      exact huc b
    have h9 := corner_greenTogether_mem hS (β (o b))
    have h10 : (constTurn (u b 1)).1 * .const ℝ (j b) = .const ℝ J₀ * (constTurn (u b 1)).1 :=
      BoundedContinuousFunction.ext fun _ => hj b
    have h11 := isInvertible_greenTogether hi (h.isInvertible (o b))
    have h12 := h4 (s := b) (t := φ b) h8 h10 (p := p + 0) (q := q + 0) hp hq
      (by rw [(hφ b).1]; exact h9) h11 hSb
    rw [h2 hp hq (hφ b).1.symm hS hi, hS1] at h12
    linear_combination ρ (φ b) * h7 - ρ (φ s) * hρ (φ b) - ρ s * h12

end FurtherProofs.InstantonKnot
