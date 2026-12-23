/-
Coherent signs of operators over a line which are kept by a turn.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Turned
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KeptMoving

/-!
# Signs which are kept by a turn

A turn of the values may carry the limits of operators over a line to other limits, again and again.
Coherent signs of the operators with all these limits may be kept by the turn.  Then they stay kept
while the limits, the turn and the Green operator move.

## Main definition

* `FurtherProofs.InstantonKnot.IsTurnedLine`: coherent signs which are kept by a turn.

## Main result

* `FurtherProofs.InstantonKnot.IsTurnedLine.exists_moved`: **kept signs are continued.**
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {σ : ℝ} {𝓧 : Type*}

/-- Coherent signs `τ` of the operators `1 + b R` with the limits `β (x, k)`, where `k` is an
integer.  The turn `v` with the term `w` raises `k` by one, and it keeps the signs. -/
structure IsTurnedLine (hσ : σ * σ = 1) (R : PathOperator H) (β : 𝓧 × ℤ → H →L[ℝ] H)
    (v : (H →L[ℝ] H)ˣ) (w : H →L[ℝ] H)
    (τ : 𝓧 × ℤ → 𝓧 × ℤ → BorderFunction (SquarePaths H) (SquarePaths H)) : Prop extends
    IsGreenLine hσ R β τ where
  isTurn : IsTurn R (constTurn v) (.const ℝ w)
  turnedLimit_eq (x : 𝓧) (k : ℤ) : β (x, k + 1) = (v.1 * β (x, k) - w) * v⁻¹.1
  keepsLine : KeepsLine (fun s => (s.1, s.2 + 1)) isTurn.unknowns (turnValues (constTurn v))
    (fun s t => greenHull σ R (β s) (β t)) τ

/-- Limits which are turned back. -/
theorem turnedLimit_inv (v : (H →L[ℝ] H)ˣ) (w β : H →L[ℝ] H) :
    (v⁻¹.1 * ((v.1 * β - w) * v⁻¹.1) - -(v⁻¹.1 * w * v⁻¹.1)) * v⁻¹⁻¹.1 = β := by
  simp only [inv_inv]
  simp [sub_mul, mul_sub, mul_assoc]

private theorem continuous_turnedLimit {Z : Type*} [TopologicalSpace Z] {v : Z → (H →L[ℝ] H)ˣ}
    {w β : Z → H →L[ℝ] H} (hv : Continuous v) (hw : Continuous w) (hβ : Continuous β) :
    Continuous fun z => ((v z).1 * β z - w z) * (v z)⁻¹.1 :=
  (((Units.continuous_val.comp hv).mul hβ).sub hw).mul (Units.continuous_val.comp hv.inv)

/-- Constant paths of operators act continuously. -/
theorem continuous_fibreMul_const {Z : Type*} [TopologicalSpace Z] {b : Z → H →L[ℝ] H}
    (hb : Continuous b) :
    Continuous fun z => fibreMul (volume : Measure ℝ) 2 (.const ℝ (b z) : ℝ →ᵇ H →L[ℝ] H) := by
  have h1 : Continuous (BoundedContinuousFunction.const ℝ : (H →L[ℝ] H) → ℝ →ᵇ H →L[ℝ] H) :=
    (LipschitzWith.mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ =>
      le_rfl).continuous
  exact (fibreMul volume 2).continuous.comp (h1.comp hb)

variable [CompleteSpace H] {hσ : σ * σ = 1}
  {τ : 𝓧 × ℤ → 𝓧 × ℤ → BorderFunction (SquarePaths H) (SquarePaths H)}

omit [CompleteSpace H] in
/-- Limits which are turned stay limits of invertible operators. -/
private theorem isBelow_turnedLimit {R : PathOperator H} {v : (H →L[ℝ] H)ˣ} {w β : H →L[ℝ] H}
    (hv : IsTurn R (constTurn v) (.const ℝ w))
    (h : (greenOperator R (.const ℝ β)).IsInvertible) :
    (greenOperator R (.const ℝ ((v.1 * β - w) * v⁻¹.1))).IsInvertible := by
  have h1 : turnedTerm (constTurn v) (.const ℝ w) (.const ℝ β) =
      .const ℝ ((v.1 * β - w) * v⁻¹.1) := BoundedContinuousFunction.ext fun _ => rfl
  rw [← h1]
  exact hv.isInvertible_turnedTerm h

/-- **Kept signs are continued** while the limits, the turn and the Green operator move. -/
theorem IsTurnedLine.exists_moved {R : unitInterval → PathOperator H} (hR : Continuous R)
    (hG : ∀ z, IsGreen (R z)) {β : unitInterval → 𝓧 × ℤ → H →L[ℝ] H}
    {v : unitInterval → (H →L[ℝ] H)ˣ} {w : unitInterval → H →L[ℝ] H}
    (hv : ∀ z, IsTurn (R z) (constTurn (v z)) (.const ℝ (w z))) (hvc : Continuous v)
    (hwc : Continuous w)
    (hβ : ∀ z x k, β z (x, k + 1) = ((v z).1 * β z (x, k) - w z) * (v z)⁻¹.1)
    (h : IsTurnedLine hσ (R 0) (β 0) (v 0) (w 0) τ) (hβc : ∀ x, Continuous fun z => β z (x, 0))
    (hi : ∀ x z, (greenOperator (R z) (.const ℝ (β z (x, 0)))).IsInvertible) :
    ∃ τ', IsTurnedLine hσ (R 1) (β 1) (v 1) (w 1) τ' ∧ ∀ {s t p q}
      {T : unitInterval → SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
        Continuous T → (∀ z, corner (T z) ∈ greenHull σ (R z) (β z s) (β z t)) →
          (∀ z, (T z).IsInvertible) → τ' s t (T 1) = τ s t (T 0) := by
  have hinv (z : unitInterval) : IsTurn (R z) (constTurn (v z)⁻¹)
      (.const ℝ (-((v z)⁻¹.1 * w z * (v z)⁻¹.1))) := (hv z).inv
  have hback (z : unitInterval) (x : 𝓧) (k : ℤ) : β z (x, k - 1) =
      ((v z)⁻¹.1 * β z (x, k) - -((v z)⁻¹.1 * w z * (v z)⁻¹.1)) * (v z)⁻¹⁻¹.1 := by
    have h1 := hβ z x (k - 1)
    rw [sub_add_cancel] at h1
    rw [h1, turnedLimit_inv]
  have hwc' : Continuous fun z => -((v z)⁻¹.1 * w z * (v z)⁻¹.1) :=
    (((Units.continuous_val.comp hvc.inv).mul hwc).mul (Units.continuous_val.comp hvc.inv)).neg
  have hall (x : 𝓧) (k : ℤ) : (Continuous fun z => β z (x, k)) ∧
      ∀ z, (greenOperator (R z) (.const ℝ (β z (x, k)))).IsInvertible := by
    induction k with
    | zero => exact ⟨hβc x, hi x⟩
    | succ k ih =>
      simp only [hβ]
      exact ⟨continuous_turnedLimit hvc hwc ih.1, fun z => isBelow_turnedLimit (hv z) (ih.2 z)⟩
    | pred k ih =>
      simp only [hback]
      exact ⟨continuous_turnedLimit hvc.inv hwc' ih.1,
        fun z => isBelow_turnedLimit (hinv z) (ih.2 z)⟩
  obtain ⟨ς, hς, h1, h2⟩ := h.toIsGreenLine.exists_moving hR hG (fun s => (hall s.1 s.2).1)
    fun s z => isBelow_of_isInvertible ((hall s.1 s.2).2 z)
  refine ⟨ς 1, ⟨hς 1, hv 1, hβ 1, ?_⟩, fun {s t p q T} hT hT' hi => ?_⟩
  · refine (h.keepsLine.of_isMultiple h1).moved (a := fun z => (hv z).unknowns)
      (b := fun z => turnValues (constTurn (v z)))
      (𝒟 := fun z s t => greenHull σ (R z) (β z s) (β z t)) (z₀ := 0) h2
        ((continuous_fibreMul_const (Units.continuous_val.comp hvc.inv)).add
          ((continuous_fibreMul_const hwc').clm_comp hR))
        (continuous_fibreMul_const (Units.continuous_val.comp hvc)) (fun {z s t T} hT => ?_) 1
    simp only [hβ]
    exact (hv z).comp_comp_mem_of_const hT
  · obtain ⟨D, hD⟩ := h2 s t
    rw [hD.eq_of_continuous hT hT' hi 1 0, h1 s t _ (hT' 0) (hi 0), one_mul]

end FurtherProofs.InstantonKnot
