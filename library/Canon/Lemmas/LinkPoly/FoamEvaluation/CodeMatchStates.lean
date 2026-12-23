/-
The choices of resolutions of two diagrams with one code.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatch

/-!
# Corresponding choices of resolutions

For uncoloured diagrams with one code the choices of resolutions correspond, with their degrees,
their powers of `q` and their steps.  The signs of corresponding steps differ by the signs of the
choices at their two ends, as the crossings may come in another order.

* `GlFoam.DrawnDiagram.CodeMatch.stateEquiv`: the corresponding choice.
* `GlFoam.DrawnDiagram.CodeMatch.stateSign`: the sign of a choice, with
  `GlFoam.DrawnDiagram.CodeMatch.stepSign_eq`.
-/

namespace GlFoam

namespace DrawnDiagram

namespace CodeMatch

variable {D D' : DrawnDiagram} (m : CodeMatch D D') (hD : ∀ e, D.colour e = 1)
  (hD' : ∀ e, D'.colour e = 1)

/-- The corresponding choice of resolutions: the same at corresponding crossings. -/
noncomputable def stateEquiv : D.State ≃ D'.State :=
  Equiv.piCongr m.crossing fun c => finCongr (by simp [leftColour, rightColour, hD, hD'])

/-- At corresponding crossings the choices are equal. -/
theorem val_stateEquiv (r : D.State) (c : Fin D.numCrossings) :
    (m.stateEquiv hD hD' r (m.crossing c) : ℕ) = r c := by
  rw [stateEquiv, Equiv.piCongr_apply_apply]
  rfl

/-- Corresponding crossings have equal signs. -/
theorem crossingSign_eq (c : Fin D.numCrossings) :
    D'.crossingSign (m.crossing c) = D.crossingSign c := by
  classical
  unfold crossingSign
  simp only [m.positive_iff]

/-- Corresponding choices have one degree. -/
theorem stateDegree_eq (r : D.State) :
    D'.stateDegree (m.stateEquiv hD hD' r) = D.stateDegree r := by
  unfold stateDegree
  rw [← m.crossing.sum_comp]
  simp only [crossingSign_eq, val_stateEquiv]

/-- Corresponding choices have one power of `q`. -/
theorem stateShift_eq (N : ℕ) (r : D.State) :
    D'.stateShift N (m.stateEquiv hD hD' r) = D.stateShift N r := by
  unfold stateShift
  rw [← m.crossing.sum_comp]
  simp only [crossingSign_eq, val_stateEquiv, baseShift, leftColour, rightColour, hD, hD']

/-- Corresponding steps. -/
theorem isStepAt_iff (c : Fin D.numCrossings) (r r' : D.State) :
    D'.IsStepAt (m.crossing c) (m.stateEquiv hD hD' r) (m.stateEquiv hD hD' r') ↔
      D.IsStepAt c r r' := by
  classical
  unfold IsStepAt
  rw [m.crossing.surjective.forall]
  simp only [val_stateEquiv, m.positive_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]

/-- The number of pairs of crossings in the other order, counted with the choices. -/
noncomputable def inversionSum (r : D.State) : ℤ :=
  ∑ a, ∑ b, if a < b ∧ m.crossing b < m.crossing a then ((r a : ℕ) : ℤ) * (r b : ℕ) else 0

/-- The sign of a choice. -/
noncomputable def stateSign (r : D.State) : ℤ :=
  (((m.inversionSum r).negOnePow : ℤˣ) : ℤ)

/-- The sign of a choice squares to one. -/
theorem stateSign_mul_self (r : D.State) : m.stateSign r * m.stateSign r = 1 := by
  rw [stateSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The signs of corresponding steps differ by the signs of the choices at the ends. -/
theorem stepSign_eq {c : Fin D.numCrossings} {r r' : D.State} (h : D.IsStepAt c r r') :
    D'.stepSign (m.crossing c) (m.stateEquiv hD hD' r) =
      m.stateSign r * D.stepSign c r * m.stateSign r' := by
  classical
  obtain ⟨δ, hδ, hc⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      ((r' c : ℕ) : ℤ) = (r c : ℕ) + δ := by
    by_cases hp : D.IsPositive c
    · exact ⟨-1, .inr rfl, by have := (if_pos hp).mp h.2; omega⟩
    · exact ⟨1, .inl rfl, by have := (if_neg hp).mp h.2; omega⟩
  have hv : ∀ a, ((r' a : ℕ) : ℤ) = (r a : ℕ) + if a = c then δ else 0 := fun a => by
    by_cases ha : a = c
    · subst ha; simpa using hc
    · simp [ha, h.1 a ha]
  have hdiff : m.inversionSum r' - m.inversionSum r =
      δ * ∑ d, ((if c < d ∧ m.crossing d < m.crossing c then ((r d : ℕ) : ℤ) else 0) +
        if d < c ∧ m.crossing c < m.crossing d then ((r d : ℕ) : ℤ) else 0) := by
    rw [inversionSum, inversionSum, ← Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    have e : ∀ a b, ((if a < b ∧ m.crossing b < m.crossing a then
        ((r' a : ℕ) : ℤ) * (r' b : ℕ) else 0) -
        if a < b ∧ m.crossing b < m.crossing a then ((r a : ℕ) : ℤ) * (r b : ℕ) else 0) =
        (if a = c then (if a < b ∧ m.crossing b < m.crossing a then δ * (r b : ℕ) else 0)
          else 0) +
          if b = c then (if a < b ∧ m.crossing b < m.crossing a then δ * (r a : ℕ) else 0)
            else 0 := by
      intro a b
      by_cases hab : a < b ∧ m.crossing b < m.crossing a
      · simp only [if_pos hab, hv]
        by_cases ha : a = c
        · have hb : b ≠ c := fun hb => (ha.trans hb.symm ▸ hab.1).false
          simp [ha, hb]
          ring
        · by_cases hb : b = c
          · simp [ha, hb]; ring
          · simp [ha, hb]
      · simp [hab]
    simp only [← Finset.sum_sub_distrib, e, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp [mul_ite]
    · simp [mul_ite]
  have hgoal : Even ((∑ d ∈ Finset.univ.filter (· < m.crossing c),
      ((m.stateEquiv hD hD' r d : ℕ) : ℤ)) -
        (m.inversionSum r + (∑ d ∈ Finset.univ.filter (· < c), ((r d : ℕ) : ℤ)) +
          m.inversionSum r')) := by
    rw [show (∑ d ∈ Finset.univ.filter (· < m.crossing c),
        ((m.stateEquiv hD hD' r d : ℕ) : ℤ)) = ∑ d, if m.crossing d < m.crossing c then
          ((r d : ℕ) : ℤ) else 0 by
      rw [Finset.sum_filter, ← m.crossing.sum_comp]
      simp only [val_stateEquiv],
      Finset.sum_filter, show m.inversionSum r' = m.inversionSum r +
        (m.inversionSum r' - m.inversionSum r) by ring, hdiff]
    have key : Even (∑ d, ((if m.crossing d < m.crossing c then ((r d : ℕ) : ℤ) else 0) -
        (if d < c then ((r d : ℕ) : ℤ) else 0) -
        δ * ((if c < d ∧ m.crossing d < m.crossing c then ((r d : ℕ) : ℤ) else 0) +
          if d < c ∧ m.crossing c < m.crossing d then ((r d : ℕ) : ℤ) else 0))) := by
      refine Finset.even_sum _ fun d _ => ?_
      rcases lt_trichotomy d c with h₁ | rfl | h₁
      · rcases lt_trichotomy (m.crossing d) (m.crossing c) with h₂ | h₂ | h₂
        · simp [h₁, h₂, h₁.not_gt, h₂.not_gt]
        · exact absurd (m.crossing.injective h₂) h₁.ne
        · rcases hδ with rfl | rfl <;> simp [h₁, h₂, h₁.not_gt, h₂.not_gt, parity_simps]
      · simp
      · rcases lt_trichotomy (m.crossing d) (m.crossing c) with h₂ | h₂ | h₂
        · rcases hδ with rfl | rfl <;> simp [h₁, h₂, h₁.not_gt, h₂.not_gt, parity_simps]
        · exact absurd (m.crossing.injective h₂) h₁.ne'
        · simp [h₁, h₂, h₁.not_gt, h₂.not_gt]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
    obtain ⟨w, hw⟩ := key
    exact ⟨w - m.inversionSum r, by linarith⟩
  simp only [stepSign, stateSign]
  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  exact congrArg _ ((Int.negOnePow_eq_iff _ _).2 hgoal)

end CodeMatch

end DrawnDiagram

end GlFoam
