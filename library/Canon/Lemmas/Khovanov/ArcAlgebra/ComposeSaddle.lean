import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeLaws

/-!
# Saddles commute with the contraction of the middle line

A saddle at a crossing of one of two stacked diagrams and the contraction `ψ` of the middle line
commute: either order gives the surface with the saddles of the contraction and the saddle at the
crossing.

## Main results

* `KhovanovArc.sum_composeSurfaceCoeff_saddle_upper`,
  `KhovanovArc.sum_composeSurfaceCoeff_saddle_lower`: the two identities on matrices.
* `KhovanovArc.saddleMap_composeMap_left`, `KhovanovArc.saddleMap_composeMap_right`: the two
  identities on maps.
-/

noncomputable section

open TangleB Finset EdgeProduct
open scoped Classical

namespace KhovanovArc

attribute [local instance high] pairSpanFintype

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s t : (D₂.stack D₁).State}

/-- Changing the upper resolution at a crossing changes that of the stack there. -/
theorem append_update_upper (s₂ : D₂.State) (s₁ : D₁.State) (l : D₂.Crossing) :
    Fin.append (Function.update s₂ l true) s₁ =
      Function.update (Fin.append s₂ s₁) (Fin.castAdd D₁.numCrossings l) true := by
  funext i
  induction i using Fin.addCases with
  | left i => rcases eq_or_ne i l with rfl | h <;> simp [Fin.append_left, *]
  | right i => simp [Fin.append_right, Function.update_apply, Fin.ext_iff]; omega

/-- Changing the lower resolution at a crossing changes that of the stack there. -/
theorem append_update_lower (s₂ : D₂.State) (s₁ : D₁.State) (r : D₁.Crossing) :
    Fin.append s₂ (Function.update s₁ r true) =
      Function.update (Fin.append s₂ s₁) (Fin.natAdd D₂.numCrossings r) true := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [Fin.append_left, Function.update_apply, Fin.ext_iff]; omega
  | right i => rcases eq_or_ne i r with rfl | h <;> simp [Fin.append_right, *]

variable {c : Matching n} {d : Matching m} {e : Matching k}

/-- A saddle at a crossing of the upper code commutes with the contraction of the middle line, on
matrices. -/
theorem sum_composeSurfaceCoeff_saddle_upper (hs : s = Fin.append s₂ s₁) {l : D₂.Crossing}
    (hl : s₂ l = false) (ht : t = Fin.append (Function.update s₂ l true) s₁)
    (ℓ₂ : Circle D₂ s₂ d e → Bool) (ℓ₁ : Circle D₁ s₁ c d → Bool)
    (ℓ' : Circle (D₂.stack D₁) t c e → Bool) :
    ∑ u, composeSurfaceCoeff hs ℓ₂ ℓ₁ u *
        saddleSurfaceCoeff (D₂.stack D₁) s t (Fin.castAdd D₁.numCrossings l) c e u ℓ' =
      ∑ u, saddleSurfaceCoeff D₂ s₂ (Function.update s₂ l true) l d e ℓ₂ u *
        composeSurfaceCoeff ht u ℓ₁ ℓ' := by
  obtain ⟨S₁⟩ := nonempty_composePresentation hs c d e
  obtain ⟨T₁⟩ := nonempty_saddlePresentation s₂ hl d e
  obtain ⟨T₂⟩ := nonempty_composePresentation ht c d e
  have hsl : s (Fin.castAdd D₁.numCrossings l) = false := by
    rw [hs, Fin.append_left]
    exact hl
  have ht' : t = Function.update s (Fin.castAdd D₁.numCrossings l) true := by
    rw [ht, hs]
    exact append_update_upper s₂ s₁ l
  obtain ⟨S₂⟩ := ht' ▸ nonempty_saddlePresentation (D := D₂.stack D₁) s hsl c e
  let fs := [(closing D₂ s₂ d e, closing D₁ s₁ c d),
    (closing D₂ (Function.update s₂ l true) d e, closing D₁ s₁ c d)]
  have hf : (closing D₂ s₂ d e, closing D₁ s₁ c d) ∈ fs := by simp [fs]
  have hg : (closing D₂ (Function.update s₂ l true) d e, closing D₁ s₁ c d) ∈ fs := by simp [fs]
  simp only [composeSurfaceCoeff, saddleSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_comp S₂ (pairToSpan hf) (stackToSpan hs ht hf hg)
      ?_ (stackToSpan_surjective hs ht hf hg) (eqvGen_of_stackSteps hs ht hf hg ?_ ?_)
      (Sum.elim ℓ₂ ℓ₁) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_right T₂
      (Sum.elim (upperToSpan hf hg) (lowerCircleSpan hf)) (pairToSpan hg)
      ?_ (pairToSpan_surjective hg) (eqvGen_of_pairSteps hg ?_) ℓ₁ ℓ₂ ℓ').symm)
  rotate_left 3
  · refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ rfl
    · funext x
      rcases x with x | x <;> induction x using Quotient.inductionOn <;> rfl
    · funext γ
      rw [gluedSaddles_elim_zero', gluedSaddles, gluedSaddles, sum_middleSaddles,
        sum_middleSaddles, sum_saddle, sum_saddle, add_comm]
      refine congrArg₂ (· + ·) (if_congr (iff_of_eq (congrArg (· = γ) ?_)) rfl rfl) rfl
      exact congrArg (fun w => Quotient.mk (pairSpanSetoid D₂ D₁ fs) (dartPoint D₂ D₁ w))
        (PD.stackIncl_castAdd D₂ D₁ l 0)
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
  · intro x; induction x using Quotient.inductionOn; rfl
  · simp [fs]
  · intro C C' h
    exact .rel _ _ ⟨C, C', h, rfl, rfl⟩

/-- A saddle at a crossing of the lower code commutes with the contraction of the middle line, on
matrices. -/
theorem sum_composeSurfaceCoeff_saddle_lower (hs : s = Fin.append s₂ s₁) {r : D₁.Crossing}
    (hr : s₁ r = false) (ht : t = Fin.append s₂ (Function.update s₁ r true))
    (ℓ₂ : Circle D₂ s₂ d e → Bool) (ℓ₁ : Circle D₁ s₁ c d → Bool)
    (ℓ' : Circle (D₂.stack D₁) t c e → Bool) :
    ∑ u, composeSurfaceCoeff hs ℓ₂ ℓ₁ u *
        saddleSurfaceCoeff (D₂.stack D₁) s t (Fin.natAdd D₂.numCrossings r) c e u ℓ' =
      ∑ u, saddleSurfaceCoeff D₁ s₁ (Function.update s₁ r true) r c d ℓ₁ u *
        composeSurfaceCoeff ht ℓ₂ u ℓ' := by
  obtain ⟨S₁⟩ := nonempty_composePresentation hs c d e
  obtain ⟨T₁⟩ := nonempty_saddlePresentation s₁ hr c d
  obtain ⟨T₂⟩ := nonempty_composePresentation ht c d e
  have hsr : s (Fin.natAdd D₂.numCrossings r) = false := by
    rw [hs, Fin.append_right]
    exact hr
  have ht' : t = Function.update s (Fin.natAdd D₂.numCrossings r) true := by
    rw [ht, hs]
    exact append_update_lower s₂ s₁ r
  obtain ⟨S₂⟩ := ht' ▸ nonempty_saddlePresentation (D := D₂.stack D₁) s hsr c e
  let fs := [(closing D₂ s₂ d e, closing D₁ s₁ c d),
    (closing D₂ s₂ d e, closing D₁ (Function.update s₁ r true) c d)]
  have hf : (closing D₂ s₂ d e, closing D₁ s₁ c d) ∈ fs := by simp [fs]
  have hg : (closing D₂ s₂ d e, closing D₁ (Function.update s₁ r true) c d) ∈ fs := by simp [fs]
  simp only [composeSurfaceCoeff, saddleSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_comp S₂ (pairToSpan hf) (stackToSpan hs ht hf hg)
      ?_ (stackToSpan_surjective hs ht hf hg) (eqvGen_of_stackSteps hs ht hf hg ?_ ?_)
      (Sum.elim ℓ₂ ℓ₁) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_left T₂
      (Sum.elim (upperCircleSpan hf) (lowerToSpan hf hg)) (pairToSpan hg)
      ?_ (pairToSpan_surjective hg) (eqvGen_of_pairSteps hg ?_) ℓ₂ ℓ₁ ℓ').symm)
  rotate_left 3
  · refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ rfl
    · funext x
      rcases x with x | x <;> induction x using Quotient.inductionOn <;> rfl
    · funext γ
      rw [gluedSaddles_elim_zero, gluedSaddles, gluedSaddles, sum_middleSaddles,
        sum_middleSaddles, sum_saddle, sum_saddle, add_comm]
      refine congrArg₂ (· + ·) (if_congr (iff_of_eq (congrArg (· = γ) ?_)) rfl rfl) rfl
      exact congrArg (fun w => Quotient.mk (pairSpanSetoid D₂ D₁ fs) (dartPoint D₂ D₁ w))
        (PD.stackIncl_natAdd D₂ D₁ r 0)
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
  · intro x; induction x using Quotient.inductionOn; rfl
  · simp [fs]
  · intro C C' h
    exact .rel _ _ ⟨C, C', h, rfl, rfl⟩

/-- **A saddle of the upper factor.**  Khovanov's `ψ` commutes with the saddle at a crossing of
the upper diagram. -/
theorem saddleMap_composeMap_left {t₂ : D₂.State} (hs : s = Fin.append s₂ s₁)
    (ht : t = Fin.append t₂ s₁) {l : D₂.Crossing} (hl : s₂ l = false)
    (h₂ : t₂ = Function.update s₂ l true) (x : Generator D₂ s₂ → ℤ) (y : Generator D₁ s₁ → ℤ) :
    saddleMap (D₂.stack D₁) s t (Fin.castAdd D₁.numCrossings l) (composeMap hs x y) =
      composeMap ht (saddleMap D₂ s₂ t₂ l x) y := by
  subst h₂
  refine vecMul_bilinearOfCoeff' _ _ _ _ ?_ x y
  rintro ⟨⟨d', e⟩, ℓ₂⟩ ⟨⟨c, d⟩, ℓ₁⟩ ⟨⟨c', e'⟩, ℓ'⟩
  rw [sum_saddleCoeff_mul]
  by_cases hd : d' = d
  · subst hd
    rw [sum_composeCoeff_mul hs]
    by_cases hw : c' = c ∧ e' = e
    · obtain ⟨rfl, rfl⟩ := hw
      simp only [composeCoeff_self]
      exact (Finset.sum_congr rfl fun u _ => congrArg (_ * ·) (saddleCoeff_self ..)).trans
        (sum_composeSurfaceCoeff_saddle_upper hs hl ht ℓ₂ ℓ₁ ℓ')
    · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (dif_neg fun h => hw h)).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (dif_neg fun h => hw h.2)).symm
  · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (dif_neg fun h => hd h.1) _).trans
      (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (dif_neg fun h => hd h.1)).symm

/-- **A saddle of the lower factor.**  Khovanov's `ψ` commutes with the saddle at a crossing of
the lower diagram. -/
theorem saddleMap_composeMap_right {t₁ : D₁.State} (hs : s = Fin.append s₂ s₁)
    (ht : t = Fin.append s₂ t₁) {r : D₁.Crossing} (hr : s₁ r = false)
    (h₁ : t₁ = Function.update s₁ r true) (x : Generator D₂ s₂ → ℤ) (y : Generator D₁ s₁ → ℤ) :
    saddleMap (D₂.stack D₁) s t (Fin.natAdd D₂.numCrossings r) (composeMap hs x y) =
      composeMap ht x (saddleMap D₁ s₁ t₁ r y) := by
  subst h₁
  refine vecMul_bilinearOfCoeff _ _ _ _ ?_ x y
  rintro ⟨⟨d', e⟩, ℓ₂⟩ ⟨⟨c, d⟩, ℓ₁⟩ ⟨⟨c', e'⟩, ℓ'⟩
  rw [sum_saddleCoeff_mul]
  by_cases hd : d' = d
  · subst hd
    rw [sum_composeCoeff_mul hs]
    by_cases hw : c' = c ∧ e' = e
    · obtain ⟨rfl, rfl⟩ := hw
      simp only [composeCoeff_self]
      exact (Finset.sum_congr rfl fun u _ => congrArg (_ * ·) (saddleCoeff_self ..)).trans
        (sum_composeSurfaceCoeff_saddle_lower hs hr ht ℓ₂ ℓ₁ ℓ')
    · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (dif_neg fun h => hw h)).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (dif_neg fun h => hw h.2)).symm
  · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (dif_neg fun h => hd h.1) _).trans
      (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (dif_neg fun h => hd h.1)).symm

end KhovanovArc
