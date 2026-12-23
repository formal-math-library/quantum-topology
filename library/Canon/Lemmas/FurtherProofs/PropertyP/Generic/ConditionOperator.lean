/-
Fredholm operators with finitely many parameters and conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ParameterOperator

/-!
# Operators with parameters and conditions

Let `L` be an operator on the product of a space of parameters and a Banach space, whose restriction
to the second factor is a Fredholm operator.  Finitely many further unknowns and conditions change
the index by their numbers.

## Main definitions

* `FurtherProofs.PropertyP.conditionOperator L D a`: the operator `L` with the conditions `D` and
  with further unknowns, for the parameters `a t`.

## Main results

* `FurtherProofs.PropertyP.surjective_conditionOperator_iff`: when it is onto.
* `FurtherProofs.PropertyP.isFredholm_conditionOperator`: its index.
-/

open Module Function

namespace FurtherProofs.PropertyP

variable {X F V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Finitely many conditions lower the index** by their number. -/
theorem isFredholm_prod [FiniteDimensional ℝ V] {T : X →L[ℝ] F} (hT : T.IsFredholm)
    (D : X →L[ℝ] V) : (T.prod D).IsFredholm ∧
      (T.prod D).toLinearMap.index = T.toLinearMap.index - finrank ℝ V := by
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  have h1 : (LinearMap.inl ℝ F V).IsQuasiInverse (LinearMap.fst ℝ F V) := by
    refine ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
    · have h0 := (LinearMap.HasFiniteRange.of_finite_dom (f := -LinearMap.inr ℝ F V)).comp_right
        (LinearMap.snd ℝ F V)
      refine (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x => Prod.ext ?_ ?_)).mpr h0
      · simp
      · simp
    · have h0 : LinearMap.fst ℝ F V ∘ₗ LinearMap.inl ℝ F V - .id = 0 := sub_eq_zero.2 rfl
      rw [h0]
      exact .zero
  have h2 : (T.prod D).IsFredholm := .of_isQuasiInverse (v := pkg.quasiInverse ∘L .fst ℝ F V)
    (LinearMap.IsQuasiInverse.of_comp_right h1 pkg.isQuasiInverse)
  refine ⟨h2, ?_⟩
  set f : F × V →ₗ[ℝ] F := LinearMap.fst ℝ F V
  have e : f.ker ≃ₗ[ℝ] V := (LinearEquiv.ofEq _ _ (LinearMap.ker_fst ℝ F V)).trans
    (LinearEquiv.ofInjective (LinearMap.inr ℝ F V) LinearMap.inr_injective).symm
  have h3 : FiniteDimensional ℝ f.ker := e.symm.finiteDimensional
  have h4 : FiniteDimensional ℝ (F ⧸ f.range) := by
    rw [LinearMap.range_eq_top.2 (show Surjective f from Prod.fst_surjective)]
    infer_instance
  have h5 : FiniteDimensional ℝ (T.prod D).toLinearMap.ker := h2.finite_ker
  have h6 : FiniteDimensional ℝ ((F × V) ⧸ (T.prod D).toLinearMap.range) := h2.finite_coker
  have h7 := LinearMap.index_comp (f := (T.prod D).toLinearMap) f
  have h8 : f ∘ₗ (T.prod D).toLinearMap = T.toLinearMap := rfl
  have h9 := LinearMap.index_of_surjective (f := f) Prod.fst_surjective
  rw [h8, h9, e.finrank_eq] at h7
  omega

variable {Λ R T : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup R]
  [NormedSpace ℝ R] [NormedAddCommGroup T] [NormedSpace ℝ T]
  (L : Λ × X →L[ℝ] F) (D : (Λ × X) × R →L[ℝ] V) (a : T →L[ℝ] Λ)

/-- **The operator `L` with the conditions `D`**, with further unknowns in `R`, for the parameters
`a t`. -/
noncomputable def conditionOperator : (R × T) × X →L[ℝ] F × V :=
  (L ∘L .fst ℝ (Λ × X) R).prod D ∘L
    ((a ∘L .snd ℝ R T ∘L .fst ℝ (R × T) X).prod (.snd ℝ (R × T) X)).prod
      (.fst ℝ R T ∘L .fst ℝ (R × T) X)

@[simp]
theorem conditionOperator_apply (u : (R × T) × X) : conditionOperator L D a u =
    (L (a u.1.2, u.2), D ((a u.1.2, u.2), u.1.1)) := rfl

variable {L D a}

/-- The operator is onto if `L` is onto and the conditions are onto on its kernel. -/
theorem surjective_conditionOperator_iff : Surjective (conditionOperator L D a) ↔
    Surjective (L ∘L a.prodMap (.id ℝ X)) ∧
      ∀ v, ∃ t x r, L (a t, x) = 0 ∧ D ((a t, x), r) = v := by
  constructor
  · refine fun h => ⟨fun y => ?_, fun v => ?_⟩
    · obtain ⟨u, hu⟩ := h (y, 0)
      exact ⟨(u.1.2, u.2), congrArg Prod.fst hu⟩
    · obtain ⟨u, hu⟩ := h (0, v)
      exact ⟨u.1.2, u.2, u.1.1, congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  · rintro ⟨h1, h2⟩ ⟨y, v⟩
    obtain ⟨⟨t, x⟩, rfl⟩ := h1 y
    obtain ⟨t', x', r, hL, hD⟩ := h2 (v - D ((a t, x), 0))
    have h3 : conditionOperator L D a ((r, t + t'), x + x') =
        conditionOperator L D a ((0, t), x) + conditionOperator L D a ((r, t'), x') := by
      rw [← map_add]
      simp
    refine ⟨((r, t + t'), x + x'), h3.trans (Prod.ext ?_ ?_)⟩
    · exact (congrArg (L (a t, x) + ·) hL).trans (add_zero _)
    · exact (congrArg (D ((a t, x), 0) + ·) hD).trans (add_sub_cancel _ _)

/-- **The index**: the unknowns raise it, and the conditions lower it. -/
theorem isFredholm_conditionOperator [FiniteDimensional ℝ R] [FiniteDimensional ℝ T]
    [FiniteDimensional ℝ V] (h : (L ∘L .inr ℝ Λ X).IsFredholm) :
    (conditionOperator L D a).IsFredholm ∧ (conditionOperator L D a).toLinearMap.index =
      (L ∘L .inr ℝ Λ X).toLinearMap.index - finrank ℝ V + (finrank ℝ R + finrank ℝ T) := by
  have h1 : conditionOperator L D a ∘L .inr ℝ (R × T) X =
      (L ∘L .inr ℝ Λ X).prod (D ∘L .inl ℝ (Λ × X) R ∘L .inr ℝ Λ X) := by
    ext x <;> simp
  obtain ⟨h2, h3⟩ := isFredholm_prod h (D ∘L .inl ℝ (Λ × X) R ∘L .inr ℝ Λ X)
  rw [← h1] at h2 h3
  obtain ⟨h4, h5⟩ := isFredholm_of_comp_inr h2
  refine ⟨h4, ?_⟩
  rw [h5, h3, finrank_prod]
  push_cast
  rfl

end FurtherProofs.PropertyP
