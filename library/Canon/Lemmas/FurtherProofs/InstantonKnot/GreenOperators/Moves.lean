/-
Operators over a line beside static ones, and the signs of adjoint operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums

/-!
# Operators which become complex linear beside static ones

A static operator stands beside an operator over a line, and both of them together can be made
complex linear.  We also turn the coherent signs of the operators `1 + b R` into those of the
adjoint operators.

## Main definition

* `FurtherProofs.InstantonKnot.IsLinearBeside R R' J C β' S`: the operator `S` can be made complex
  linear beside the static operator `1 + β' R'`.

## Main results

* `FurtherProofs.InstantonKnot.greenTogether_eq_withoutBorder`: operators beside each other.
* `FurtherProofs.InstantonKnot.IsSignedLine.exists_isGreenLine_adjoint`: **the signs of adjoint
  operators.**
-/

open ContinuousLinearMap Filter MeasureTheory Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The parity of a class is that of all comparable operators. -/
theorem HasParity.hull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} {e : ZMod 2}
    (h : HasParity 𝒟 e) (h𝒟 : IsOperatorClass 𝒟) : HasParity (InstantonKnot.hull 𝒟) e := by
  intro p q S hS hSi
  obtain ⟨p', q', S', hS', hSi'⟩ := h𝒟.exists_isInvertible
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).2
    (h𝒟.hull.modEq hS (subset_hull 𝒟 hS') hSi hSi')).trans (h hS' hSi')

/-- The limits of operators over a line have degrees. -/
theorem IsSignedLine.exists_hasParity {ι 𝓛 E F : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {Y : ι → ι → Pieces E F (E × E) (F × F)}
    {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {σ : 𝓛 → 𝓛 → BorderFunction E F} (h : IsSignedLine l Y 𝒟 σ) :
    ∃ d : 𝓛 → ZMod 2, ∀ s t, HasParity (𝒟 s t) (d s + d t) := by
  obtain h0 | ⟨⟨s₀⟩⟩ := isEmpty_or_nonempty 𝓛
  · exact ⟨isEmptyElim, isEmptyElim⟩
  choose d hd using fun s => (h.isOperatorClass s₀ s).exists_hasParity
  refine ⟨d, fun s t => ?_⟩
  obtain ⟨e, he⟩ := (h.isOperatorClass s t).exists_hasParity
  have h1 := ((h.isGlueing s₀ s t).exists.choose_spec.hasParity (hd s) he).unique (hd t)
    (h.isOperatorClass s₀ t)
  have h2 : (2 : ZMod 2) = 0 := rfl
  convert he using 1
  linear_combination -h1 + d s * h2

/-- Operators beside each other. -/
theorem greenTogether_eq_withoutBorder {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (K : PathOperator H) (K' : PathOperator H') :
    greenTogether (withoutBorder K) (withoutBorder K') = withoutBorder (greenSum K K') := by
  refine eq_of_corner_eq (ContinuousLinearMap.ext fun f => ?_)
  refine (DFunLike.congr_fun (corner_carried _) f).trans ((lpProd H H' volume).symm_apply_eq.2 ?_)
  rw [corner_together]
  exact (lpProd_greenSum f).symm

/-- Static operators beside each other. -/
theorem greenTogether_withoutBorder {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
    {β₁ : H₁ →L[ℝ] H₁} {β₂ : H₂ →L[ℝ] H₂} :
    greenTogether (withoutBorder (greenOperator R₁ (.const ℝ β₁)))
      (withoutBorder (greenOperator R₂ (.const ℝ β₂))) =
        withoutBorder (greenOperator (greenSum R₁ R₂) (.const ℝ (termSum β₁ β₂))) :=
  eq_of_corner_eq <| ContinuousLinearMap.ext fun f => by
    refine (DFunLike.congr_fun (corner_carried _) f).trans
      ((lpProd H₁ H₂ volume).symm_apply_eq.2 ?_)
    rw [corner_together]
    exact (lpProd_greenOperator (fun _ => rfl) f).symm

section Line

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β' : H' →L[ℝ] H'}

variable (R R' J C β') in
/-- The operator `S` beside the static operator `1 + β' R'` can be made complex linear for the
complex structure `J`, and it is bounded below all the time. -/
def IsLinearBeside {p q : ℕ}
    (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) : Prop :=
  ∀ z, IsBelow (linearised (greenSum R R') J C z
    (greenTogether S (withoutBorder (greenOperator R' (.const ℝ β')))))

variable [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **The signs of the adjoint operators** `1 + b R`. -/
theorem IsSignedLine.exists_isGreenLine_adjoint (h : IsSignedLine atTop
      (fun a : Ioi (0 : ℝ) => timePieces hσ a) (fun s t => greenOperators σ R (β s) (β t)) τ)
    (hR : IsGreen R) (hi : ∀ s, (greenOperator R (.const ℝ (β s))).IsInvertible)
    {d : 𝓛 → ZMod 2} (hd : ∀ s t, HasParity (greenOperators σ R (β s) (β t)) (d s + d t)) :
    ∃ υ, IsGreenLine hσ (adjoint R) (fun s => adjoint (β s)) υ ∧
      (∀ s t, HasParity (greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t))) (d s + d t)) ∧
      ∀ {s t b m S₁ S₂}, Tendsto (fun t => b (σ * t)) atBot (𝓝 (β s)) →
        Tendsto (fun t => b (σ * t)) atTop (𝓝 (β t)) → AreAdjoint (p := 0) (q := m) R b S₁ S₂ →
          S₁.IsInvertible → corner S₂ ∈ greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t)) ∧
            S₂.IsInvertible ∧ τ s t S₁ = (-1) ^ ((d s).val * m) * υ s t S₂ := by
  obtain ⟨τ₂, hτ₂, h1⟩ := h.exists_adjoint hR hi hd
  have hi' (s) := isInvertible_greenOperator_adjoint (hi s)
  simp only [adjointTerm_const] at hi'
  obtain ⟨υ, hυ, h2⟩ := hR.adjoint.exists_isGreenLine hi' hτ₂
  refine ⟨υ, hυ, fun s t => (hasParity_adjoint hR hσ hi (hd s t)).hull (hτ₂.isOperatorClass s t),
    fun {s t b m S₁ S₂} hb₀ hb₁ hS hSi => ?_⟩
  have h3 := (adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous
  have h4 : corner S₂ ∈ greenOperators σ (adjoint R) (adjoint (β s)) (adjoint (β t)) :=
    ⟨adjointTerm b, (h3.tendsto _).comp hb₀, (h3.tendsto _).comp hb₁, hS.corner_snd⟩
  have h5 := hS.isInvertible hSi
  have h6 := (hυ.isSignedLine.orients s t).mul_self (subset_hull _ h4) h5
  have h7 : τ s t S₁ * τ₂ s t S₂ = (-1) ^ ((d s).val * m) := by
    linear_combination h1 hb₀ hb₁ hS hSi
  have h8 := h2 s t S₂ h4 h5
  exact ⟨subset_hull _ h4, h5,
    by linear_combination υ s t S₂ * h7 - τ s t S₁ * h6 + τ s t S₁ * υ s t S₂ * h8⟩

end Line

end FurtherProofs.InstantonKnot
