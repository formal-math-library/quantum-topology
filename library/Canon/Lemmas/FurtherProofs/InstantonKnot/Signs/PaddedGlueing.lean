/-
Operators which are glued from three pieces, in two orders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts

/-!
# Glueing is associative

A manifold consists of three pieces which are joined in two necks.  An operator is glued from
operators over the pieces, together with their further unknowns and equations.  It does not matter
which neck comes first, up to the order in which the further numbers are added.

## Main results

* `FurtherProofs.InstantonKnot.Pieces.IsTwoCuts.padded_glued_eq`: **glueing is associative**.
* `FurtherProofs.InstantonKnot.isInvertible_of_padded`: the sequence of further numbers does not
  matter for invertible operators.
* `FurtherProofs.InstantonKnot.Orientation.sign_eq_of_padded_eq`: it does not matter for signs.
-/

namespace FurtherProofs.InstantonKnot

open PropertyP

section

variable {E F E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂]
  [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃]
  [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)}
  {B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)} {C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)}
  {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)} {T : E →L[ℝ] F} {T₁₂ : E₁₂ →L[ℝ] F₁₂}
  {T₂₃ : E₂₃ →L[ℝ] F₂₃} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
  {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}
  {S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)}

/-- The three parts of further numbers, in both orders. -/
private theorem cons_append_append {m₁ m₂ m₃ : ℕ} (a₁ : Fin m₁ → ℝ) (a₂ : Fin m₂ → ℝ)
    (a₃ : Fin m₃ → ℝ) (y : Tail) :
    Tail.cons (m₁ + m₂ + m₃) (append (m₁ + m₂) m₃ (append m₁ m₂ (a₁, a₂), a₃), y) =
      Tail.cons (m₁ + (m₂ + m₃)) (append m₁ (m₂ + m₃) (a₁, append m₂ m₃ (a₂, a₃)), y) := by
  rw [Tail.cons_append, Tail.cons_append, Tail.cons_append, Tail.cons_append]

/-- **Glueing is associative.** -/
theorem Pieces.IsTwoCuts.padded_glued_eq (h : IsTwoCuts A B C D) :
    padded (A.glued T (together (B.glued T₁₂ (together S₁ S₂)) S₃)) =
      padded (C.glued T (together S₁ (D.glued T₂₃ (together S₂ S₃)))) := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  obtain ⟨⟨a, y⟩, rfl⟩ := (Tail.cons (p₁ + p₂ + p₃)).surjective y
  obtain ⟨⟨a, a₃⟩, rfl⟩ := (append (p₁ + p₂) p₃).surjective a
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (append p₁ p₂).surjective a
  have h1 (y : E₁₂ × E₃) := together_apply (S₁ := B.glued T₁₂ (together S₁ S₂)) (S₂ := S₃) y
    (append p₁ p₂ (a₁, a₂)) a₃
  have h2 (y : E₁ × E₂₃) := together_apply (S₁ := S₁) (S₂ := D.glued T₂₃ (together S₂ S₃)) y a₁
    (append p₂ p₃ (a₂, a₃))
  have h3 (y : E₁ × E₂) := together_apply (S₁ := S₁) (S₂ := S₂) y a₁ a₂
  have h4 (y : E₂ × E₃) := together_apply (S₁ := S₂) (S₂ := S₃) y a₂ a₃
  rw [padded_cons, cons_append_append, padded_cons, glued_apply, glued_apply, h1, h1, h2, h2]
  dsimp only
  rw [glued_apply, glued_apply, glued_apply, glued_apply]
  dsimp only
  rw [h3, h3, h4, h4]
  simp only [Prod.fst_zero, Prod.snd_zero, map_zero, zero_add]
  rw [h.glueF_glueF, cons_append_append, h.cut_fst, h.cut_snd]

end

/-- An operator is invertible if it is so with a sequence of further unknowns and equations. -/
theorem isInvertible_of_padded {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : (padded S).IsInvertible) :
    S.IsInvertible := by
  obtain ⟨e, he⟩ := hS
  have h1 (x : E) (a : Fin p → ℝ) : e (x, Tail.cons p (a, 0)) =
      ((S (x, a)).1, Tail.cons q ((S (x, a)).2, 0)) :=
    (DFunLike.congr_fun he _).trans (padded_cons S x a 0)
  let T : F × (Fin q → ℝ) →L[ℝ] E × (Fin p → ℝ) :=
    (ContinuousLinearMap.id ℝ E).prodMap (.fst ℝ (Fin p → ℝ) Tail ∘L
      ((Tail.cons p).symm : Tail →L[ℝ] _)) ∘L (e.symm : F × Tail →L[ℝ] E × Tail) ∘L
        (ContinuousLinearMap.id ℝ F).prodMap ((Tail.cons q : _ →L[ℝ] Tail) ∘L .inl ℝ _ Tail)
  refine ⟨.equivOfInverse S T (fun x => ?_) fun y => ?_, rfl⟩
  · change ((e.symm ((S x).1, Tail.cons q ((S x).2, 0))).1,
      ((Tail.cons p).symm (e.symm ((S x).1, Tail.cons q ((S x).2, 0))).2).1) = x
    rw [← h1, e.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  · obtain ⟨⟨x, y'⟩, h2⟩ := e.surjective (y.1, Tail.cons q (y.2, 0))
    obtain ⟨⟨a, t⟩, rfl⟩ := (Tail.cons p).surjective y'
    have h3 := (DFunLike.congr_fun he (x, Tail.cons p (a, t))).trans (padded_cons S x a t)
    change S ((e.symm (y.1, Tail.cons q (y.2, 0))).1,
      ((Tail.cons p).symm (e.symm (y.1, Tail.cons q (y.2, 0))).2).1) = y
    rw [← h2, e.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    have h4 := h3.symm.trans h2
    exact Prod.ext (Prod.ext_iff.1 h4).1
      (congrArg Prod.fst ((Tail.cons q).injective (Prod.ext_iff.1 h4).2))

/-- Signs only depend on the operator with a sequence of further unknowns and equations. -/
theorem Orientation.sign_eq_of_padded_eq {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    (o : Orientation D) {z : Z} {p q p' q' : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)} (h : corner S = D z) (h' : corner S' = D z)
    (hS : S.IsInvertible) (hSS' : padded S = padded S') : o.sign z S' = o.sign z S := by
  rw [o.sign_eq_mul_relSign h h' hS (isInvertible_of_padded (hSS' ▸ isInvertible_padded hS)), hSS',
    relSign_self, mul_one]

end FurtherProofs.InstantonKnot
