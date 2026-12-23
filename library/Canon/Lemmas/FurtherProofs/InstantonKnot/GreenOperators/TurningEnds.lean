/-
Ends of coupled operators which turn near given static limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedCouplings
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedFamilies

/-!
# Ends which turn near static limits

The terms of coupled operators move along a path, and then the coupling is switched on. Such an end
turns, and its couplings change, while it stays near given static limits. We describe the ends on
the way.

## Main definition

* `FurtherProofs.InstantonKnot.IsTurningEnd`: an end which turns near given static limits.

## Main result

* `FurtherProofs.InstantonKnot.IsTurningEnd.exists_family`: **the ends on the way.**
-/

open MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

/-- **An end which turns near the static limits `a₀`.** The maps `g` turn the end `a` to an end `s`
with other couplings, and the term at the beginning moves along `b`. -/
structure IsTurningEnd {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ε M : ℝ) (R₁ : PathOperator H₁) (R₂ : PathOperator H₂) (a₀ : CoupledEnd H₁ H₂)
    (a s : MovedEnd H₁ H₂) (g c b : unitInterval → H₂ →L[ℝ] H₂) : Prop where
  fst_eq : a.β₁ = a₀.β₁
  fst_eq' : s.β₁ = a₀.β₁
  coupling_eq : a.n = a₀.n
  coupling_eq' : a.n' = a₀.n'
  areNearCouplings : a₀.AreNearCouplings ε R₁ s.n s.n'
  isInvertible (z : unitInterval) : (greenOperator R₂ (.const ℝ (a.terms z))).IsInvertible
  continuous_turn : Continuous g
  continuous_start : Continuous b
  turn_zero : g 0 = .id ℝ H₂
  start_eq : b 0 = a.start
  isTurn (z : unitInterval) : IsTurn R₂ (.const ℝ (g z)) (.const ℝ (c z))
  comp_start (z : unitInterval) : g z ∘L a.start = c z + b z ∘L g z
  comp_terms (z : unitInterval) : g 1 ∘L a.terms z = c 1 + s.terms z ∘L g 1
  isSmallTermWith {z : unitInterval} {β₂ : H₂ →L[ℝ] H₂} (h : g z ∘L a.β₂ = c z + β₂ ∘L g z) :
    IsSmallTermWith ε M R₂ (a₀.β₂.compLpL 2 volume) ((β₂ - a₀.β₂).compLpL 2 volume)

section Family

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {ε ε' M : ℝ}
  {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {a₀ : CoupledEnd H₁ H₂} {a s : MovedEnd H₁ H₂}
  {n n' : H₁ →L[ℝ] H₂} {g c b : unitInterval → H₂ →L[ℝ] H₂}

omit [CompleteSpace H₂] in
/-- Couplings with a larger bound. -/
theorem CoupledEnd.AreNearCouplings.mono (h : a₀.AreNearCouplings ε R₁ n n') (hε : ε ≤ ε') :
    a₀.AreNearCouplings ε' R₁ n n' :=
  ⟨fun f => (h.norm_sub_le f).trans (by gcongr), fun f => (h.norm_sub_le' f).trans (by gcongr)⟩

/-- **The ends on the way** while an end turns. -/
theorem IsTurningEnd.exists_family (h : IsTurningEnd ε M R₁ R₂ a₀ a s g c b) (κ : ℝ) :
    s.start = b 1 ∧ ∃ N : unitInterval → MovedEnd H₁ H₂,
      (Continuous fun y : unitInterval × unitInterval => (N y.1).path κ y.2) ∧
      ⇑((N 0).path κ) = a.path κ ∧ ⇑((N 1).path κ) = s.path κ ∧
      (∀ z, (N z).β₁ = a₀.β₁ ∧ (N z).start = b z ∧ (N z).n = a₀.n + (z : ℝ) • (s.n - a₀.n) ∧
        (N z).n' = a₀.n' + (z : ℝ) • (s.n' - a₀.n')) ∧
      (∀ z w, (greenOperator R₂ (.const ℝ ((N z).terms w))).IsInvertible) ∧
      ∀ z, IsSmallTermWith ε M R₂ (a₀.β₂.compLpL 2 volume)
        (((N z).β₂ - a₀.β₂).compLpL 2 volume) := by
  have hc : Continuous c := by
    rw [funext fun z => eq_sub_of_add_eq (h.comp_start z).symm]
    exact (h.continuous_turn.clm_comp continuous_const).sub
      (h.continuous_start.clm_comp h.continuous_turn)
  have hc0 : c 0 = 0 := by
    have h3 := h.comp_start 0
    rw [h.turn_zero, h.start_eq] at h3
    exact add_eq_right.1 h3.symm
  -- the terms which the turns carry along
  let T (z : unitInterval) (b : H₂ →L[ℝ] H₂) : H₂ →L[ℝ] H₂ := (g z ∘L b - c z) ∘L (g z).inverse
  have hT (z : unitInterval) (b : H₂ →L[ℝ] H₂) : g z ∘L b = c z + T z b ∘L g z := by
    refine ContinuousLinearMap.ext fun x => ?_
    change g z (b x) = c z x + (g z (b ((g z).inverse (g z x))) - c z ((g z).inverse (g z x)))
    rw [(h.isTurn z).isInvertible.inverse_apply_self, add_sub_cancel]
  have hT' {z : unitInterval} {b b' : H₂ →L[ℝ] H₂} (hb : g z ∘L b = c z + b' ∘L g z) :
      T z b = b' := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (g z ∘L b - c z) ((g z).inverse x) = b' x
    rw [hb, add_sub_cancel_left]
    exact congrArg b' ((h.isTurn z).isInvertible.self_apply_inverse x)
  have hTc : Continuous fun y : unitInterval × (H₂ →L[ℝ] H₂) => T y.1 y.2 := by
    have h3 : Continuous fun z => (g z).inverse := continuous_iff_continuousAt.2 fun z =>
      ((h.isTurn z).isInvertible.contDiffAt_map_inverse (n := 0)).continuousAt.comp
        h.continuous_turn.continuousAt
    exact (((h.continuous_turn.comp continuous_fst).clm_comp continuous_snd).sub
      (hc.comp continuous_fst)).clm_comp (h3.comp continuous_fst)
  let N (z : unitInterval) : MovedEnd H₁ H₂ :=
    { β₁ := a₀.β₁
      β₂ := T z a.β₂
      n := a₀.n + (z : ℝ) • (s.n - a₀.n)
      n' := a₀.n' + (z : ℝ) • (s.n' - a₀.n')
      start := T z a.start
      terms := a.terms.map (f := T z) (hTc.comp (.prodMk_right z)) }
  have hn (n n' : H₁ →L[ℝ] H₂) : Continuous fun z : unitInterval => n + (z : ℝ) • (n' - n) := by
    fun_prop
  refine ⟨?_, N, continuous_movedEnd_path (s := N) (fun _ => rfl)
    (hTc.comp (continuous_fst.prodMk (a.terms.continuous.comp continuous_snd))) (hn a₀.n s.n)
      (hn a₀.n' s.n') κ, MovedEnd.path_congr (s := N 0) (s' := a) h.fst_eq.symm
        (fun z => hT' ?_) ?_ ?_ κ, MovedEnd.path_congr (s := N 1) (s' := s) h.fst_eq'.symm
          (fun z => hT' (h.comp_terms z)) ?_ ?_ κ, fun z => ⟨rfl, hT' (h.comp_start z), rfl, rfl⟩,
    fun z w => (h.isTurn z).isInvertible_greenOperator (hT z _) (h.isInvertible w),
    fun z => h.isSmallTermWith (hT z _)⟩
  · have h3 := hT' (h.comp_terms 0)
    rw [a.terms.source, s.terms.source, hT' (h.comp_start 1)] at h3
    exact h3.symm
  · simp [h.turn_zero, hc0]
  · simp [N, h.coupling_eq]
  · simp [N, h.coupling_eq']
  · simp [N]
  · simp [N]

end Family

end FurtherProofs.InstantonKnot
