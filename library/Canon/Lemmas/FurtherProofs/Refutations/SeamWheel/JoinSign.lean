/-
The sign of the graphs with three vertices and three boundary fields.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.Graphs
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.WheelJoins

/-!
# The sign of the graphs

At every configuration the products of forms of all joins of three vertices and three boundary
fields, times the structure constants of the Lie algebra of rotations, have one sign.

## Main results

* `FurtherProofs.SeamWheel.exists_sign_joinForms`: **the sign**, and a configuration at which one
  of the products does not vanish.
-/

open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

variable {P : ConfigurationVector 3 3 3}

/-- The structure constants of a wheel. -/
theorem prod_letterSign {τ : Fin 3 → Fin 3 × Fin 3 × Fin 3} {T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3}
    (hT : IsJoin τ id T) {ρ ℓ : Equiv.Perm (Fin 3)} {w : Fin 3 → Fin 2}
    (h : ∀ s, T s = wheelEnd ρ ℓ w s) :
    ∏ v, letterSign (τ v).1 (τ v).2.1 (τ v).2.2 = wheelCoefficient ρ ℓ w fun v => (τ v).1 := by
  refine Finset.prod_congr rfl fun v _ => ?_
  have h0 := (hT (v, 0)).2
  have h1 := (hT (v, 1)).2
  rw [h] at h0 h1
  exact congrArg₂ (letterSign (τ v).1) h0 h1

theorem coordinateDet_field_eq_zero (h : outerBox 2 (horizontalLift 3 (P.2 2)) = 0) :
    coordinateDet ((fderiv ℝ fieldMap (configurationPosition (Sum.inr 2) P)).comp
      (configurationPosition (Sum.inr 2) : ConfigurationVector 3 3 3 →L[ℝ] E₄)) = 0 :=
  coordinateDet_eq_zero 0 0 fun e => by
    rw [zero_mul, zero_mul, add_zero]
    exact fderiv_apply_zero_of_nonneg (g := fieldMap) (fun _ => boxPlateau_nonneg _) h _

theorem wedgeValue_joinForms_eq_zero {T : Fin 3 × Fin 2 → Fin 3 ⊕ Fin 3} {s : Fin 3 × Fin 2}
    (h : ∑ i, edgeForm P s.1 (T s) i = 0) {N : ℕ} (v : Fin N → ConfigurationVector 3 3 3) :
    wedgeValue (joinForms P T) v = 0 :=
  wedgeValue_eq_zero_of_mem (q := 3) (List.mem_cons_of_mem _ (List.mem_map.2
    ⟨s, (by decide : ∀ s, s ∈ edgeList) s, by rw [h]⟩)) v

/-- **The products of forms of all joins have one sign.** -/
theorem exists_sign_joinForms : ∃ κ : ℝ,
    (∀ (τ : Fin 3 → Fin 3 × Fin 3 × Fin 3) (T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3), IsJoin τ id T →
      ∀ P : ConfigurationVector 3 3 3, (∀ v, 0 < P.1 v 0) →
        0 ≤ κ * (slopeBox 0 (horizontalLift 3 (P.2 0)) * slopeBox 1 (horizontalLift 3 (P.2 1)) *
          ((∏ v, letterSign (τ v).1 (τ v).2.1 (τ v).2.2 : ℤ) *
            wedgeValue (joinForms P T) (configurationBasis 3 3 3)))) ∧
    ∃ P : ConfigurationVector 3 3 3, (∀ v, 0 < P.1 v 0) ∧
      Function.Injective (fun v => P.1 v 0) ∧ ∃ τ T, IsJoin τ id T ∧
        0 < κ * (slopeBox 0 (horizontalLift 3 (P.2 0)) * slopeBox 1 (horizontalLift 3 (P.2 1)) *
          ((∏ v, letterSign (τ v).1 (τ v).2.1 (τ v).2.2 : ℤ) *
            wedgeValue (joinForms P T) (configurationBasis 3 3 3))) := by
  obtain ⟨κ, hκ, P, hP, hr⟩ := exists_sign_wheelForm
  refine ⟨κ, fun τ T hT P hP => ?_, P, hP, ?_⟩
  · have hzero : ∀ {x : ℝ}, x = 0 → ∀ {y z : ℝ}, 0 ≤ κ * (y * (z * x)) := fun h y z => by
      rw [h, mul_zero, mul_zero, mul_zero]
    by_cases h0 : slopeBox 0 (horizontalLift 3 (P.2 0)) = 0
    · rw [h0, zero_mul, zero_mul, mul_zero]
    by_cases h1 : slopeBox 1 (horizontalLift 3 (P.2 1)) = 0
    · rw [h1, mul_zero, zero_mul, mul_zero]
    by_cases h2 : outerBox 2 (horizontalLift 3 (P.2 2)) = 0
    · exact hzero (wedgeValue_eq_zero_of_mem (q := 3)
        (List.mem_cons.2 (Or.inl (by rw [coordinateDet_field_eq_zero h2]))) _)
    by_cases hE : ∀ s, ∑ i, edgeForm P s.1 (T s) i ≠ 0
    · obtain ⟨ρ, ℓ, w, hw, h⟩ := exists_wheel hP ⟨h0, h1, h2⟩ (fun s => (hT s).1) hE
      have hTw : (T : Fin 3 × Fin 2 → Fin 3 ⊕ Fin 3) = wheelEnd ρ ℓ w := funext hw
      rw [hTw, wedgeValue_joinForms (fun s => by rw [← hw]; exact h s), prod_letterSign hT hw]
      rcases sign_mul_wheelCoefficient ρ ℓ w fun v => (τ v).1 with hc | hc
      · rw [hc, Int.cast_zero, zero_mul, mul_zero, mul_zero]
      · refine (hκ ρ ℓ.symm P hP).trans_eq ?_
        have hc' : ((-1) ^ inversions (wheelOrder ρ ℓ w) : ℝ) *
          (wheelCoefficient ρ ℓ w fun v => (τ v).1 : ℤ) = 1 := by
            exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hc
        linear_combination -(κ * (slopeBox 0 (horizontalLift 3 (P.2 0)) *
          slopeBox 1 (horizontalLift 3 (P.2 1)) *
            wedgeValue (wheelForm ρ ℓ.symm P) (configurationBasis 3 3 3))) * hc'
    · push Not at hE
      obtain ⟨s, hs⟩ := hE
      exact hzero (wedgeValue_joinForms_eq_zero hs _)
  · let ℓ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3 := Equiv.ofBijective (wheelEnd 1 ℓ 0) (by decide)
    let β : Fin 3 → Fin 3 := ![0, 2, 1]
    let τ : Fin 3 → Fin 3 × Fin 3 × Fin 3 := fun v =>
      (β v, Sum.elim β id (wheelEnd 1 ℓ 0 (v, 0)), Sum.elim β id (wheelEnd 1 ℓ 0 (v, 1)))
    have hT : IsJoin τ id T := by
      rintro ⟨v, k⟩
      revert v k
      decide
    have hpos := hr ℓ.symm (by decide)
    have hne : ∀ t, coordinateDet (wheelFactor 1 ℓ.symm P t) ≠ 0 := fun t h => by
      rw [wedgeValue_wheelForm_eq_zero h, mul_zero, mul_zero] at hpos
      exact hpos.false
    have hs : slopeBox 0 (horizontalLift 3 (P.2 0)) * slopeBox 1 (horizontalLift 3 (P.2 1)) ≠ 0 :=
      fun h => by
        rw [h, zero_mul, mul_zero] at hpos
        exact hpos.false
    have h2 : outerBox 2 (horizontalLift 3 (P.2 2)) ≠ 0 := fun h => hne 0 (by
      refine Eq.trans ?_ (coordinateDet_field_eq_zero h)
      exact congrArg coordinateDet (Matrix.cons_val_zero _ _))
    have e3 : edgeForm P 1 (Sum.inl 0) 2 ≠ 0 := hne 3
    have e5 : edgeForm P 0 (Sum.inl 2) 4 ≠ 0 := hne 5
    have b3 := middleLow_of_ne_zero (hP _) e3
    have b5 := highLow_of_ne_zero (hP _) e5
    have hinj : Function.Injective fun v => P.1 v 0 := by
      have h0 := hP 0
      intro v v' hv
      fin_cases v <;> fin_cases v' <;> first | rfl | (exfalso; dsimp at hv; linarith [b3.1, b5.1])
    refine ⟨hinj, τ, T, hT, hpos.trans_eq ?_⟩
    have hTw : (T : Fin 3 × Fin 2 → Fin 3 ⊕ Fin 3) = wheelEnd 1 ℓ 0 := rfl
    rw [hTw, wedgeValue_joinForms (sum_edgeForm_wheelEnd (ρ := 1) hP
      ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs, h2⟩ b3.1.1 b3.1.2 b5.1.1 ℓ 0),
      prod_letterSign hT fun _ => rfl]
    have hc := (sign_mul_wheelCoefficient 1 ℓ 0 β).resolve_left (by decide +kernel)
    have hc' : ((-1) ^ inversions (wheelOrder 1 ℓ 0) : ℝ) * (wheelCoefficient 1 ℓ 0 β : ℤ) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hc
    show _ = κ * (_ * ((wheelCoefficient 1 ℓ 0 β : ℤ) * (_ * _)))
    linear_combination -(κ * (slopeBox 0 (horizontalLift 3 (P.2 0)) *
      slopeBox 1 (horizontalLift 3 (P.2 1)) *
        wedgeValue (wheelForm 1 ℓ.symm P) (configurationBasis 3 3 3))) * hc'

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
