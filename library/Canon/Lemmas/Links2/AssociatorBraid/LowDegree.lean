/-
The terms with at most two chords of the values of the Knizhnik–Zamolodchikov associator.
-/
import Canon.Lemmas.KZAssociator.Eval
import Canon.Lemmas.KZAssociator.Rescale
import Canon.Lemmas.Links2.AssociatorBraid.Series

/-!
# Terms of low degree

The Knizhnik–Zamolodchikov series with both variables divided by `2 π i` is a Drinfeld associator
with parameter `1`.  Its value at two combinations `a`, `b` of chords is `1 + (a b - b a) / 24` up
to terms with at least three chords.

* `Published2.AssociatorBraid.component_two_value_mul`: the term with two chords of a product of two
  such values and of an exponential.
* `Published2.AssociatorBraid.chord_mul_sub_ne`: two chords that share one strand do not commute.
-/

namespace Published2.AssociatorBraid

open ChordDiagram ChordDiagram.HorizontalAlgebra PowerSeries

variable {n : ℕ}

/-- The terms with at most two chords of the value of the rescaled Knizhnik–Zamolodchikov series. -/
theorem coeff_value_phi (a b : gradedPart ℂ n 1) :
    coeff 0 ((value Associator.isDrinfeldAssociator_one_rescale_phi a b).val :
        PowerSeries (HorizontalAlgebra ℂ n)) = 1 ∧
      coeff 1 ((value Associator.isDrinfeldAssociator_one_rescale_phi a b).val :
        PowerSeries (HorizontalAlgebra ℂ n)) = 0 ∧
      coeff 2 ((value Associator.isDrinfeldAssociator_one_rescale_phi a b).val :
        PowerSeries (HorizontalAlgebra ℂ n)) =
          (24⁻¹ : ℂ) • ((a : HorizontalAlgebra ℂ n) * b - b * a) := by
  have h : ((value Associator.isDrinfeldAssociator_one_rescale_phi a b).val :
      PowerSeries (HorizontalAlgebra ℂ n)) =
        Associator.eval KZ.phi ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (a : HorizontalAlgebra ℂ n))
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (b : HorizontalAlgebra ℂ n)) :=
    Associator.eval_rescale _ _ _ _
  rw [h, KZAssociator.coeff_zero_eval_phi, KZAssociator.coeff_one_eval_phi,
    KZAssociator.coeff_two_eval_phi_smul_smul]
  refine ⟨rfl, rfl, congrArg (· • _) ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq]
  norm_num

/-- The term with two chords of the product of a value of the rescaled Knizhnik–Zamolodchikov
series, the exponential of half a combination of chords and another value. -/
theorem component_two_value_mul (a b t c d : gradedPart ℂ n 1) :
    GradedCompletion.component (gradedPart ℂ n) 2
        (value Associator.isDrinfeldAssociator_one_rescale_phi a b * expHalf t *
          value Associator.isDrinfeldAssociator_one_rescale_phi c d).val =
      (24⁻¹ : ℂ) • ((a : HorizontalAlgebra ℂ n) * b - b * a) +
        (8⁻¹ : ℂ) • ((t : HorizontalAlgebra ℂ n) * t) +
        (24⁻¹ : ℂ) • ((c : HorizontalAlgebra ℂ n) * d - d * c) := by
  obtain ⟨h0, h1, h2⟩ := coeff_value_phi a b
  obtain ⟨h3, h4, h5⟩ := coeff_value_phi c d
  have h6 : coeff 2 ((expHalf t).val : PowerSeries (HorizontalAlgebra ℂ n)) =
      (8⁻¹ : ℂ) • ((t : HorizontalAlgebra ℂ n) * t) := by
    rw [coe_expHalf, coeff_halfExp, pow_two (t : HorizontalAlgebra ℂ n)]
    norm_num [Nat.factorial]
  have h7 : coeff 0 ((expHalf t).val : PowerSeries (HorizontalAlgebra ℂ n)) = 1 := by
    rw [coe_expHalf, coeff_halfExp]
    norm_num
  change coeff 2 (_ * _ * _ : PowerSeries (HorizontalAlgebra ℂ n)) = _
  simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_map, Finset.sum_singleton, Function.Embedding.prodMap,
    Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
    zero_add, h0, h1, h2, h3, h4, h5, h6, h7, one_mul, mul_one, zero_mul, mul_zero, add_zero]
  abel

/-- The chords between the first two and between the last two of three strands do not commute. -/
theorem chord_mul_sub_ne (k : Type*) [CommRing k] [Nontrivial k] :
    chord k (0 : Fin 3) 1 (by decide) * chord k 1 2 (by decide) -
      chord k 1 2 (by decide) * chord k 0 1 (by decide) ≠ 0 := by
  intro h
  have h1 : Commute (chord k (0 : Fin 3) 1 (by decide)) (chord k 1 2 (by decide)) :=
    sub_eq_zero.mp h
  have h2 : Commute (chord k (0 : Fin 3) 1 (by decide)) (chord k 0 2 (by decide)) := by
    have := Commute.sub_right (chord_mul_add (k := k) (0 : Fin 3) 1 2 (by decide) (by decide)
      (by decide)) h1
    rwa [add_sub_cancel_right] at this
  have h3 : Commute (chord k (1 : Fin 3) 2 (by decide)) (chord k 0 2 (by decide)) := by
    have := Commute.sub_right (chord_mul_add (k := k) (1 : Fin 3) 2 0 (by decide) (by decide)
      (by decide)) ((chord_comm k (0 : Fin 3) 1 (by decide)) ▸ h1.symm)
    rwa [add_sub_cancel_left, chord_comm k 2 0] at this
  exact chord_mul_chord_mul_chord_ne (k := k) (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
    ((mul_assoc _ _ _).trans (h3.symm.mul_right h2.symm).eq)

end Published2.AssociatorBraid
