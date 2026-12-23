/-
Stacks of sl2 foams that are made of membranes and dots.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamDegrees

/-!
# Stacks of foams made of membranes and dots

If two foams are combinations of membranes and dots, the second one on top of the first is the
product of the combinations.

* `FoamCat.Sl2.stack_mem_frameValues`, `FoamCat.Sl2.stack_mem_degreeValues`: this theorem.
-/

open GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m L : ℕ} {H H' H'' : ℤ × ℤ →₀ ℤ} {d d' : ℤ} {F F' : FreeAlgebra (SymPoly 2 ℤ) Move}
  {V : FoamBetween (web H) (web H')} {V' : FoamBetween (web H') (web H'')}

/-- The product of the combinations of two foams has the values of their stack. -/
theorem eq_value_stack_of_mul_mem (h : (F, fun A B =>
      oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        frameValues m L H H') (h' : (F', fun A B =>
      oppositeValue (((A.stack V').stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        frameValues m L H' H'') {f} (hf : (F * F', f) ∈ frameValues m L H H'') :
    f = fun A B =>
      oppositeValue (((A.stack (V.stack V')).stack B).toDecoratedFoam.polynomialValue 2 ℤ) := by
  obtain ⟨K, _, θ, φ, hθ, hφθ, h0, hX⟩ := exists_opposite_variables
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  refine HasMatrix.value_eq hθ hφθ hφ hg ?_ (frameValues_le hf)
  rw [familyMatrix_stack hφ hg]
  exact (hasMatrix_of_value_eq hφθ hφ hg (frameValues_le h) fun _ _ _ _ => rfl).mul
    (hasMatrix_of_value_eq hφθ hφ hg (frameValues_le h') fun _ _ _ _ => rfl)

/-- **A stack of two foams** is the product of their combinations. -/
theorem stack_mem_frameValues (h : (F, fun A B =>
      oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        frameValues m L H H') (h' : (F', fun A B =>
      oppositeValue (((A.stack V').stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        frameValues m L H' H'') : (F * F', fun A B =>
      oppositeValue (((A.stack (V.stack V')).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        frameValues m L H H'' := by
  obtain ⟨⟨_, f⟩, hf, rfl⟩ := mul_mem_frameFoams (Submodule.mem_map_of_mem h)
    (Submodule.mem_map_of_mem h')
  exact eq_value_stack_of_mul_mem h h' hf ▸ hf

/-- Degrees add up in products of combinations. -/
theorem exists_mul_mem_degreeValues {f f'} (h : (F, f) ∈ degreeValues m L H H' d)
    (h' : (F', f') ∈ degreeValues m L H' H'' d') :
    ∃ f'', (F * F', f'') ∈ degreeValues m L H H'' (d + d') := by
  suffices ∀ F ∈ (degreeValues m L H H' d).map (LinearMap.fst ℤ _ _),
      ∀ F' ∈ (degreeValues m L H' H'' d').map (LinearMap.fst ℤ _ _),
        F * F' ∈ (degreeValues m L H H'' (d + d')).map (LinearMap.fst ℤ _ _) by
    obtain ⟨⟨_, f''⟩, hf, rfl⟩ := this F ⟨_, h, rfl⟩ F' ⟨_, h', rfl⟩
    exact ⟨f'', hf⟩
  intro F h F' h'
  rw [degreeValues, Submodule.map_span] at h h' ⊢
  induction h, h' using Submodule.span_induction₂ with
  | mem_mem F F' h h' =>
    obtain ⟨_, ⟨l, T, e, s, k, hT, hl, hs, hd, rfl⟩, rfl⟩ := h
    obtain ⟨_, ⟨l', T', e', s', k', hT', hl', hs', hd', rfl⟩, rfl⟩ := h'
    refine Submodule.subset_span ⟨_, ⟨l ++ l', _, _, s * s', _, hT.trans hT', fun p c hp =>
      (List.mem_append.1 hp).elim (hl p c) (hl' p c), hs.mul hs', ?_, rfl⟩, ?_⟩
    · push_cast
      omega
    · simp [smul_smul, mul_comm]
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

/-- **A stack of two foams** of given degrees is the product of their combinations. -/
theorem stack_mem_degreeValues (h : (F, fun A B =>
      oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        degreeValues m L H H' d) (h' : (F', fun A B =>
      oppositeValue (((A.stack V').stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        degreeValues m L H' H'' d') : (F * F', fun A B =>
      oppositeValue (((A.stack (V.stack V')).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        degreeValues m L H H'' (d + d') := by
  obtain ⟨f, hf⟩ := exists_mul_mem_degreeValues h h'
  exact eq_value_stack_of_mul_mem (degreeValues_le_frameValues h) (degreeValues_le_frameValues h')
    (degreeValues_le_frameValues hf) ▸ hf

end FoamCat.Sl2
