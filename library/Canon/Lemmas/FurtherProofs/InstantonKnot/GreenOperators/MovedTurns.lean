/-
Coherent signs over a line and turns of the values which move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingMaps

/-!
# Coherent signs and turns which move

Coherent signs of operators over a line are continued along a path of limits.  Turns of the values
which move along carry some of the limits to others.  If they keep the signs at the beginning of the
path, then they keep them at its end.

## Main definition

* `FurtherProofs.InstantonKnot.TurnsSigns R g c 𝒟 υ υ'`: the turn `g` carries the signs `υ` to the
  signs `υ'`.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_moved_turns`: **coherent signs are continued**
  together with their symmetries.
-/

open scoped BoundedContinuousFunction
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}

theorem continuous_compLpL : Continuous fun g : H →L[ℝ] H => g.compLpL 2 (volume : Measure ℝ) :=
  ((ContinuousLinearMap.id ℝ (H →L[ℝ] H)).compLpL₂ 2 volume).continuous

private theorem continuous_fibreMul_const {Z : Type*} [TopologicalSpace Z] {k : Z → H →L[ℝ] H}
    (hk : Continuous k) :
    Continuous fun z => (fibreMul volume 2 (.const ℝ (k z)) : PathOperator H) :=
  (continuous_compLpL.comp hk).congr fun z =>
    ContinuousLinearMap.ext fun f => (fibreMul_const (k z) f).symm

/-- The constant turn `g` with the term `c` carries the operators in `𝒟` and their signs `υ` to
operators with the signs `υ'`. -/
def TurnsSigns (R : PathOperator H) (g c : H →L[ℝ] H) (𝒟 : Set (PathOperator H))
    (υ υ' : BorderFunction (SquarePaths H) (SquarePaths H)) : Prop :=
  ∀ ⦃p q : ℕ⦄ ⦃T : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)⦄,
    corner T ∈ 𝒟 → T.IsInvertible → υ' (turnedOperator R g c T) = υ T

variable [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Coherent signs are continued** along a path of limits, together with their symmetries. -/
theorem IsGreenLine.exists_moved_turns {β : unitInterval → 𝓛 → H →L[ℝ] H}
    (h : IsGreenLine hσ R (β 0) τ) (hβ : ∀ s, Continuous fun z => β z s)
    (hi : ∀ s z, (greenOperator R (.const ℝ (β z s))).IsInvertible) :
    ∃ τ', IsGreenLine hσ R (β 1) τ' ∧
      (∀ {s t p q}
        {T : unitInterval → SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
        Continuous T → (∀ z, corner (T z) ∈ greenHull σ R (β z s) (β z t)) →
          (∀ z, (T z).IsInvertible) → τ' s t (T 1) = τ s t (T 0)) ∧
      ∀ {s t s' t'} {g c : unitInterval → H →L[ℝ] H}, Continuous g → Continuous c →
        (∀ z, IsTurn R (.const ℝ (g z)) (.const ℝ (c z))) →
        (∀ z, g z ∘L β z s = c z + β z s' ∘L g z) → (∀ z, g z ∘L β z t = c z + β z t' ∘L g z) →
        TurnsSigns R (g 0) (c 0) (greenHull σ R (β 0 s) (β 0 t)) (τ s t) (τ s' t') →
        TurnsSigns R (g 1) (c 1) (greenHull σ R (β 1 s) (β 1 t)) (τ' s t) (τ' s' t') := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨ς, hς, h1, h2⟩ := h.exists_orientsMoving (R := fun _ => R) continuous_const
    (fun _ => h.isGreen) hβ hi
  refine ⟨ς 1, hς 1, fun {s t m n T} hT hT' hi => ?_,
    fun {s t s' t' g c} hg hc hgc hs ht hk => ?_⟩
  · obtain ⟨D, hD⟩ := h2 s t
    rw [hD.eq_of_continuous hT hT' hi 1 0, h1 s t _ (hT' 0) (hi 0), one_mul]
  obtain ⟨D, hD⟩ := h2 s t
  obtain ⟨D', hD'⟩ := h2 s' t'
  choose b hb using fun z => (hgc z).isInvertible_compLpL
  choose u hu using fun z => (hgc z).isInvertible_turnUnknowns
  have h3 (z : unitInterval) {p q : ℕ}
      (T : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
      carried (u z) (b z) T = turnedOperator R (g z) (c z) T := by
    rw [turnedOperator, ← hb, ← hu, ContinuousLinearMap.inverse_equiv, carried]
  have h4 (z : unitInterval) {T : PathOperator H} (hT : T ∈ greenHull σ R (β z s) (β z t)) :
      (b z).toContinuousLinearMap ∘L T ∘L (u z).symm.toContinuousLinearMap ∈
        greenHull σ R (β z s') (β z t') := by
    refine (hgc z).comp_mem_greenHull (hs z) (ht z) hT ?_
    rw [← hb, ← hu]
    exact ContinuousLinearMap.ext fun x =>
      congrArg (fun x => b z (T x)) ((u z).symm_apply_apply x).symm
  have h6 := hD.isMultiple_carried_moving hD' (a := u) (b := b) ?_ ?_ (fun z _ => h4 z) (c := 1)
    (z₀ := 0) (fun p q S hS i => ?_) 1
  · intro p q S hS i
    rw [← h3]
    exact (h6 S hS i).trans (one_mul _)
  · refine continuous_iff_continuousAt.2 fun z => ?_
    have h5 (z : unitInterval) : ((u z).symm.toContinuousLinearMap) =
        (turnUnknowns R (.const ℝ (g z)) (.const ℝ (c z))).inverse := by
      rw [← hu, ContinuousLinearMap.inverse_equiv]
    simp only [h5]
    exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      ((hgc z).isInvertible_turnUnknowns.contDiffAt_map_inverse (n := 0)).continuousAt
        ((continuous_fibreMul_const hg).add
          ((continuous_fibreMul_const hc).clm_comp continuous_const)).continuousAt
  · refine (continuous_fibreMul_const hg).congr fun z => ?_
    rw [hb]
    exact ContinuousLinearMap.ext (fibreMul_const (g z))
  · refine (h1 s' t' (carried (u 0) (b 0) S) ?_ (isInvertible_carried i)).trans ?_
    · rw [corner_carried]
      exact h4 0 hS
    · rw [h3, hk hS i, h1 s t S hS i, one_mul, one_mul]

end FurtherProofs.InstantonKnot
