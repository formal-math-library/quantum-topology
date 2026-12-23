/-
Terms of operators 1 + B R that are small as bilinear forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallForms

/-!
# Small terms of operators with a Green operator

An operator `1 + B R` that is bounded below after `R` stays so if we add a term `E R` whose products
with the values of the adjoint of `R` are small, although its norm may be large.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_le_id_add_comp_of_forms`
-/

open ContinuousLinearMap (adjoint)
open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

/-- **Small terms of operators** `1 + B R`. The term `E` is bounded by `C'`, and its products are
smaller than `ε`. Then `1 + (B + E) R` is bounded below after `R`, as `1 + B R` is. -/
theorem exists_norm_le_id_add_comp_of_forms {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : ∃ ε > 0,
    ∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      {R B E : X →L[ℝ] X} {𝒮 𝒯 : Set X}, Dense 𝒮 → Dense 𝒯 → (.id ℝ X + B ∘L R).IsInvertible →
      (∀ f, ‖R f‖ ≤ C * ‖f + B (R f)‖) → ‖E‖ ≤ C' →
      (∀ f ∈ 𝒮, ∀ g ∈ 𝒯, |⟪E (R f), adjoint R g⟫| ≤ ε * ((‖R f‖ + ‖f + B (R f)‖) *
        (‖adjoint R g‖ + ‖g + adjoint B (adjoint R g)‖))) →
      ∀ f, ‖R f‖ ≤ (2 * C + 1) * ‖f + (B + E) (R f)‖ := by
  obtain ⟨ε, hε, h1⟩ := exists_norm_le_of_forms hC hC'
  refine ⟨ε, hε, fun {X} _ _ _ {R B E 𝒮 𝒯} h𝒮 h𝒯 hi h2 hE h3 f => ?_⟩
  have h4 (f g : X) : |⟪E (R f), adjoint R g⟫| ≤ ε * ((‖R f‖ + ‖f + B (R f)‖) *
      (‖adjoint R g‖ + ‖g + adjoint B (adjoint R g)‖)) := by
    induction g using h𝒯.induction with
    | isClosed => exact isClosed_le (by fun_prop) (by fun_prop)
    | mem g hg =>
      induction f using h𝒮.induction with
      | isClosed => exact isClosed_le (by fun_prop) (by fun_prop)
      | mem f hf => exact h3 f hf g hg
  have h5 : Function.Surjective fun g : X => g + adjoint B (adjoint R g) := by
    have h5 := isInvertible_of_adjoint (p := 0) (q := 0) (R := R) (B := B) (e := Fin.elim0)
      (c := Fin.elim0)
      (S₁ := withoutBorder (.id ℝ X + B ∘L R))
      (S₂ := withoutBorder (.id ℝ X + adjoint B ∘L adjoint R))
      (fun x => Prod.ext (by simp [withoutBorder]) (Subsingleton.elim _ _))
      (fun x => Prod.ext (by simp [withoutBorder]) (Subsingleton.elim _ _))
      (isInvertible_withoutBorder hi)
    intro g
    obtain ⟨x, hx⟩ := h5.bijective.surjective (g, 0)
    exact ⟨x.1, congrArg Prod.fst hx⟩
  have h6 := h1 (R := R) (T := fun f => f + B (R f)) (E := fun f => E (R f)) (R' := adjoint R)
    (T' := fun g => g + adjoint B (adjoint R g)) hi.bijective.surjective h5 h2 (fun f g => ?_)
    (fun f => (E.le_opNorm _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))) h4 f
  · refine h6.trans_eq (congrArg (fun x => (2 * C + 1) * ‖x‖) ?_)
    exact add_assoc _ _ _
  · rw [ContinuousLinearMap.adjoint_inner_right, map_add, inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

end FurtherProofs.InstantonKnot
