import Canon.Lemmas.Khovanov.ArcAlgebra.PairSpan

/-!
# Gluing the contraction of the middle line to the other contractions

Contracting first an element of the middle arc algebra into either factor, or first the middle line
and then an element of an outer arc algebra into the stack, gives surfaces with the same
components and the same numbers of saddles, hence the same matrices.

## Main results

* `KhovanovArc.sum_composeSurfaceCoeff_middle`: the contraction is balanced, on matrices.
* `KhovanovArc.sum_composeSurfaceCoeff_left`, `KhovanovArc.sum_composeSurfaceCoeff_right`: it
  commutes with the outer contractions, on matrices.
-/

noncomputable section

open TangleB Finset EdgeProduct
open scoped Classical

namespace KhovanovArc

attribute [local instance high] pairSpanFintype

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State}

/-- A circle over the top line of the stack lies over that of the upper code. -/
theorem stackPoint_toTop (p : Point (vertical k)) :
    stackPoint D₂ D₁ (toTop (D₂.stack D₁) p) = Sum.inr (toTop D₂ p) := by
  rcases p with (x | i | i) | l
  · exact x.1.elim0
  · rfl
  · rfl
  · exact l.elim0

/-- A circle over the bottom line of the stack lies over that of the lower code. -/
theorem stackPoint_toBottom (p : Point (vertical n)) :
    stackPoint D₂ D₁ (toBottom (D₂.stack D₁) p) = Sum.inl (toBottom D₁ p) := by
  rcases p with (x | i | i) | l
  · exact x.1.elim0
  · rfl
  · rfl
  · exact l.elim0

/-- The contraction of the middle line is balanced, on matrices. -/
theorem sum_composeSurfaceCoeff_middle (hs : s = Fin.append s₂ s₁) (c : Matching n)
    (d d' : Matching m) (e : Matching k) (ℓ₂ : Circle D₂ s₂ d' e → Bool)
    (ℓᵣ : Circle (vertical m) (verticalState m) d d' → Bool) (ℓ₁ : Circle D₁ s₁ c d → Bool)
    (ℓ' : Circle (D₂.stack D₁) s c e → Bool) :
    ∑ u, rightSurfaceCoeff D₂ s₂ d d' e ℓ₂ ℓᵣ u * composeSurfaceCoeff hs u ℓ₁ ℓ' =
      ∑ u, leftSurfaceCoeff D₁ s₁ c d d' ℓᵣ ℓ₁ u * composeSurfaceCoeff hs ℓ₂ u ℓ' := by
  obtain ⟨S₁⟩ := nonempty_rightPresentation (D := D₂) s₂ d d' e
  obtain ⟨S₂⟩ := nonempty_composePresentation hs c d e
  obtain ⟨T₁⟩ := nonempty_leftPresentation (D := D₁) s₁ c d d'
  obtain ⟨T₂⟩ := nonempty_composePresentation hs c d' e
  let fs := [(closing D₂ s₂ d e, closing D₁ s₁ c d), (closing D₂ s₂ d' e, closing D₁ s₁ c d')]
  have hf : (closing D₂ s₂ d e, closing D₁ s₁ c d) ∈ fs := by simp [fs]
  have hg : (closing D₂ s₂ d' e, closing D₁ s₁ c d') ∈ fs := by simp [fs]
  simp only [rightSurfaceCoeff, leftSurfaceCoeff, composeSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_cylinder_right S₂
      (Sum.elim (upperToSpan hg hf) (lowerCircleSpan hf)) (pairToSpan hf)
      ?_ (pairToSpan_surjective hf) (eqvGen_of_pairSteps hf ?_) ℓ₁ (Sum.elim ℓ₂ ℓᵣ) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_left T₂
      (Sum.elim (upperCircleSpan hg) (lowerToSpan hf hg)) (pairToSpan hg)
      ?_ (pairToSpan_surjective hg) (eqvGen_of_pairSteps hg ?_) ℓ₂ (Sum.elim ℓᵣ ℓ₁) ℓ').symm)
  rotate_left 2
  · refine Eq.trans ?_ (surfaceCoeff_genusOfSaddles_comp (Equiv.sumAssoc _ _ _) _ _ _ _ _)
    refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ ?_
    · funext x
      rcases x with (x | x) | x <;> induction x using Quotient.inductionOn with
      | h p =>
        first
          | rfl
          | (rcases p with (y | i | i) | l
             · exact y.1.elim0
             · exact (congrArg (pairToSpan hf) (mk_middle_eq i)).symm
             · exact (congrArg (pairToSpan hf) (mk_middle_eq i)).symm
             · exact l.elim0)
    · funext γ
      rw [gluedSaddles_elim_zero', gluedSaddles_elim_zero, gluedSaddles, gluedSaddles,
        sum_bottomSaddles, sum_middleSaddles, sum_topSaddles, sum_middleSaddles, add_comm]
      refine congrArg₂ (· + ·) rfl (congrArg (· / 2)
        (congrArg Finset.card (Finset.filter_congr fun j _ => ?_)))
      exact Eq.congr_left (congrArg (pairToSpan hg) (mk_middle_eq j)).symm
    · funext x
      rcases x with (x | x) | x <;> rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · rcases pairLinked_cases hpq with h | ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩
      · exact .inl (Relation.EqvGen.rel _ _ (h _ _))
      · rcases linked_closing_cases h with h | ⟨i, rfl, rfl, -⟩ | ⟨j, rfl, rfl, h⟩
        · exact .inl (Relation.EqvGen.rel _ _ (h d' e))
        · refine .inr ?_
          rw [← mk_middle_eq, ← mk_middle_eq]
          exact .rel _ _ ⟨Sum.inr (Quotient.mk _ _), Sum.inr (Quotient.mk _ _),
            congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel
              (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inl (Sum.inr (Sum.inr (d.partner i))))
              (Or.inl (Or.inr rfl)))), rfl, rfl⟩
        · exact .inl (Relation.EqvGen.rel _ _ (h s₂ d'))
      · exact .inr (.rel _ _ ⟨Sum.inr (Quotient.mk _ u), Sum.inr (Quotient.mk _ v),
          congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel u v (Or.inl h))), rfl, rfl⟩)
    · exact .inl (Relation.EqvGen.rel _ _ hpq)
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact .inl (Relation.EqvGen.rel _ _ hpq)
    · rcases pairLinked_cases hpq with h | ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩
      · exact .inl (Relation.EqvGen.rel _ _ (h _ _))
      · exact .inr (.rel _ _ ⟨Sum.inl (Quotient.mk _ u), Sum.inl (Quotient.mk _ v),
          congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel u v (Or.inl h))), rfl, rfl⟩)
      · rcases linked_closing_cases h with h | ⟨i, rfl, rfl, h⟩ | ⟨j, rfl, rfl, -⟩
        · exact .inl (Relation.EqvGen.rel _ _ (h c d))
        · exact .inl (Relation.EqvGen.rel _ _ (h s₁ d))
        · refine .inr ?_
          rw [mk_middle_eq, mk_middle_eq]
          exact .rel _ _ ⟨Sum.inl (Quotient.mk _ _), Sum.inl (Quotient.mk _ _),
            congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel
              (Sum.inl (Sum.inr (Sum.inl j))) (Sum.inl (Sum.inr (Sum.inl (d'.partner j))))
              (Or.inl (Or.inr rfl)))), rfl, rfl⟩

/-- The contraction of the middle line commutes with the contraction at the top, on matrices. -/
theorem sum_composeSurfaceCoeff_left (hs : s = Fin.append s₂ s₁) (c : Matching n)
    (d : Matching m) (e e' : Matching k)
    (ℓₗ : Circle (vertical k) (verticalState k) e e' → Bool) (ℓ₂ : Circle D₂ s₂ d e → Bool)
    (ℓ₁ : Circle D₁ s₁ c d → Bool) (ℓ' : Circle (D₂.stack D₁) s c e' → Bool) :
    ∑ u, composeSurfaceCoeff hs ℓ₂ ℓ₁ u * leftSurfaceCoeff (D₂.stack D₁) s c e e' ℓₗ u ℓ' =
      ∑ u, leftSurfaceCoeff D₂ s₂ d e e' ℓₗ ℓ₂ u * composeSurfaceCoeff hs u ℓ₁ ℓ' := by
  obtain ⟨S₁⟩ := nonempty_composePresentation hs c d e
  obtain ⟨S₂⟩ := nonempty_leftPresentation (D := D₂.stack D₁) s c e e'
  obtain ⟨T₁⟩ := nonempty_leftPresentation (D := D₂) s₂ d e e'
  obtain ⟨T₂⟩ := nonempty_composePresentation hs c d e'
  let fs := [(closing D₂ s₂ d e, closing D₁ s₁ c d), (closing D₂ s₂ d e', closing D₁ s₁ c d)]
  have hf : (closing D₂ s₂ d e, closing D₁ s₁ c d) ∈ fs := by simp [fs]
  have hg : (closing D₂ s₂ d e', closing D₁ s₁ c d) ∈ fs := by simp [fs]
  simp only [leftSurfaceCoeff, composeSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_cylinder_left S₂
      (Sum.elim (Quotient.map (fun p => Sum.inr (toTop D₂ p)) fun p q h =>
        Quotient.exact (congrArg (upperToSpan hf hg) (Quotient.sound
          (toTop_piece D₂ s₂ d e e' h)))) (pairToSpan hf)) (stackToSpan hs hs hf hg)
      ?_ (stackToSpan_surjective hs hs hf hg) (eqvGen_of_stackSteps hs hs hf hg ?_ ?_)
      ℓₗ (Sum.elim ℓ₂ ℓ₁) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_right T₂
      (Sum.elim (upperToSpan hf hg) (lowerCircleSpan hf)) (pairToSpan hg)
      ?_ (pairToSpan_surjective hg) (eqvGen_of_pairSteps hg ?_) ℓ₁ (Sum.elim ℓₗ ℓ₂) ℓ').symm)
  rotate_left 3
  · refine Eq.trans (surfaceCoeff_genusOfSaddles_comp (Equiv.sumAssoc _ _ _) _ _ _ _ _).symm ?_
    refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ ?_
    · funext x
      rcases x with (x | x) | x <;> induction x using Quotient.inductionOn <;> rfl
    · funext γ
      rw [gluedSaddles_elim_zero, gluedSaddles_elim_zero', gluedSaddles, gluedSaddles,
        sum_middleSaddles, sum_topSaddles, sum_topSaddles, sum_middleSaddles, add_comm]
      rfl
    · funext x
      rcases x with (x | x) | x <;> rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · rcases pairLinked_cases hpq with h | ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩
      · exact .inl (Relation.EqvGen.rel _ _ (h _ _))
      · exact .inr (.rel _ _ ⟨Sum.inl (Quotient.mk _ u), Sum.inl (Quotient.mk _ v),
          congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel u v (Or.inl h))), rfl, rfl⟩)
      · exact .inl (Relation.EqvGen.rel _ _ h)
    · exact .inl (Relation.EqvGen.rel _ _ hpq)
  · rintro (x | x) <;> induction x using Quotient.inductionOn with
    | h p => first | rfl | exact congrArg (Quotient.mk _) (stackPoint_toTop p).symm
  · simp [fs]
  · intro C C' h
    exact .rel _ _ ⟨Sum.inr C, Sum.inr C', congrArg Sum.inr h, rfl, rfl⟩

/-- The contraction of the middle line commutes with the contraction at the bottom, on
matrices. -/
theorem sum_composeSurfaceCoeff_right (hs : s = Fin.append s₂ s₁) (c c' : Matching n)
    (d : Matching m) (e : Matching k) (ℓ₂ : Circle D₂ s₂ d e → Bool)
    (ℓ₁ : Circle D₁ s₁ c' d → Bool)
    (ℓᵣ : Circle (vertical n) (verticalState n) c c' → Bool)
    (ℓ' : Circle (D₂.stack D₁) s c e → Bool) :
    ∑ u, composeSurfaceCoeff hs ℓ₂ ℓ₁ u * rightSurfaceCoeff (D₂.stack D₁) s c c' e u ℓᵣ ℓ' =
      ∑ u, rightSurfaceCoeff D₁ s₁ c c' d ℓ₁ ℓᵣ u * composeSurfaceCoeff hs ℓ₂ u ℓ' := by
  obtain ⟨S₁⟩ := nonempty_composePresentation hs c' d e
  obtain ⟨S₂⟩ := nonempty_rightPresentation (D := D₂.stack D₁) s c c' e
  obtain ⟨T₁⟩ := nonempty_rightPresentation (D := D₁) s₁ c c' d
  obtain ⟨T₂⟩ := nonempty_composePresentation hs c d e
  let fs := [(closing D₂ s₂ d e, closing D₁ s₁ c' d), (closing D₂ s₂ d e, closing D₁ s₁ c d)]
  have hf : (closing D₂ s₂ d e, closing D₁ s₁ c' d) ∈ fs := by simp [fs]
  have hg : (closing D₂ s₂ d e, closing D₁ s₁ c d) ∈ fs := by simp [fs]
  simp only [rightSurfaceCoeff, composeSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_cylinder_right S₂
      (Sum.elim (pairToSpan hf) (Quotient.map (fun p => Sum.inl (toBottom D₁ p)) fun p q h =>
        Quotient.exact (congrArg (lowerToSpan hf hg) (Quotient.sound
          (toBottom_piece D₁ s₁ c c' d h))))) (stackToSpan hs hs hf hg)
      ?_ (stackToSpan_surjective hs hs hf hg) (eqvGen_of_stackSteps hs hs hf hg ?_ ?_)
      ℓᵣ (Sum.elim ℓ₂ ℓ₁) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_left T₂
      (Sum.elim (upperCircleSpan hg) (lowerToSpan hf hg)) (pairToSpan hg)
      ?_ (pairToSpan_surjective hg) (eqvGen_of_pairSteps hg ?_) ℓ₂ (Sum.elim ℓ₁ ℓᵣ) ℓ').symm)
  rotate_left 3
  · refine Eq.trans ?_ (surfaceCoeff_genusOfSaddles_comp (Equiv.sumAssoc _ _ _) _ _ _ _ _)
    refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ ?_
    · funext x
      rcases x with (x | x) | x <;> induction x using Quotient.inductionOn <;> rfl
    · funext γ
      rw [gluedSaddles_elim_zero', gluedSaddles_elim_zero, gluedSaddles, gluedSaddles,
        sum_middleSaddles, sum_bottomSaddles, sum_bottomSaddles, sum_middleSaddles, add_comm]
      rfl
    · funext x
      rcases x with (x | x) | x <;> rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · rcases pairLinked_cases hpq with h | ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩
      · exact .inl (Relation.EqvGen.rel _ _ (h _ _))
      · exact .inl (Relation.EqvGen.rel _ _ h)
      · exact .inr (.rel _ _ ⟨Sum.inr (Quotient.mk _ u), Sum.inr (Quotient.mk _ v),
          congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel u v (Or.inl h))), rfl, rfl⟩)
    · exact .inl (Relation.EqvGen.rel _ _ hpq)
  · rintro (x | x) <;> induction x using Quotient.inductionOn with
    | h p => first | rfl | exact congrArg (Quotient.mk _) (stackPoint_toBottom p).symm
  · simp [fs]
  · intro C C' h
    exact .rel _ _ ⟨Sum.inl C, Sum.inl C', congrArg Sum.inl h, rfl, rfl⟩

end KhovanovArc
