/-
Signs of operators with a summand that has no further unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Framing

/-!
# Summands without further unknowns and equations

Let an operator with finitely many further unknowns and equations be the direct sum of another one
and of an operator `T` without further unknowns and equations. If the direct sum is invertible, then
the summands are, and relative signs are products.

## Main definition

* `FurtherProofs.InstantonKnot.IsSumWith a b S S₁ T`: in the coordinates `a` and `b`, the operator
  `S` is the direct sum of `S₁` and `T`.

## Main results

* `FurtherProofs.InstantonKnot.IsSumWith.isInvertible`,
  `FurtherProofs.InstantonKnot.IsSumWith.le_norm`,
  `FurtherProofs.InstantonKnot.IsSumWith.sub_mem`: the summands.
* `FurtherProofs.InstantonKnot.IsSumWith.isInvertible_of_isInvertible`: the direct sum.
* `FurtherProofs.InstantonKnot.IsSumWith.sign_eq`: relative signs.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E₁ F₁ E₂ F₂ U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- In the coordinates `a` and `b`, the operator `S` is the direct sum of `S₁` and `T`. -/
def IsSumWith (a : E ≃L[ℝ] E₁ × E₂) (b : F ≃L[ℝ] F₁ × F₂) (S : E × U →L[ℝ] F × W)
    (S₁ : E₁ × U →L[ℝ] F₁ × W) (T : E₂ →L[ℝ] F₂) : Prop :=
  ∀ x : E × U, b (S x).1 = ((S₁ ((a x.1).1, x.2)).1, T (a x.1).2) ∧
    (S x).2 = (S₁ ((a x.1).1, x.2)).2

/-- The second summand is put behind the further numbers. -/
private def behind (a : E ≃L[ℝ] E₁ × E₂) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] :
    (E × U) ≃L[ℝ] (E₁ × U) × E₂ :=
  (a.prodCongr (.refl ℝ U)).trans ((ContinuousLinearEquiv.prodAssoc ℝ E₁ E₂ U).trans
    (((ContinuousLinearEquiv.refl ℝ E₁).prodCongr (.prodComm ℝ E₂ U)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ E₁ U E₂).symm))

namespace IsSumWith

variable {a : E ≃L[ℝ] E₁ × E₂} {b : F ≃L[ℝ] F₁ × F₂} {S : E × U →L[ℝ] F × W}
  {S₁ : E₁ × U →L[ℝ] F₁ × W} {T : E₂ →L[ℝ] F₂} (h : IsSumWith a b S S₁ T)
include h

private theorem eq_comp : S = ((behind b W).symm : (F₁ × W) × F₂ →L[ℝ] F × W) ∘L
    S₁.prodMap T ∘L (behind a U : E × U →L[ℝ] (E₁ × U) × E₂) :=
  ContinuousLinearMap.ext fun x => ((behind b W).symm_apply_eq.2 (Prod.ext (Prod.ext
    (congrArg Prod.fst (h x).1).symm (h x).2.symm) (congrArg Prod.snd (h x).1).symm)).symm

/-- **The summands of an invertible operator** are invertible. -/
theorem isInvertible (hS : S.IsInvertible) : S₁.IsInvertible ∧ T.IsInvertible := by
  have h1 : (S₁.prodMap T).IsInvertible := by
    rwa [h.eq_comp, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] at hS
  have h2 (z) := h1.self_apply_inverse z
  have h3 (z) := h1.inverse_apply_self z
  refine ⟨.of_inverse (g := .fst ℝ _ E₂ ∘L (S₁.prodMap T).inverse ∘L .inl ℝ _ F₂)
      (ContinuousLinearMap.ext fun y => congrArg Prod.fst (h2 (y, 0)))
      (ContinuousLinearMap.ext fun x => ?_),
    .of_inverse (g := .snd ℝ _ E₂ ∘L (S₁.prodMap T).inverse ∘L .inr ℝ _ F₂)
      (ContinuousLinearMap.ext fun y => congrArg Prod.snd (h2 (0, y)))
      (ContinuousLinearMap.ext fun x => ?_)⟩
  · simpa using congrArg Prod.fst (h3 (x, 0))
  · simpa using congrArg Prod.snd (h3 (0, x))

/-- The direct sum of invertible operators is invertible. -/
theorem isInvertible_of_isInvertible (h₁ : S₁.IsInvertible) (h₂ : T.IsInvertible) :
    S.IsInvertible := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  rw [h.eq_comp, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]
  exact ⟨e₁.prodCongr e₂, rfl⟩

/-- **The bound of the summand.** -/
theorem le_norm {κ : ℝ} (hκ : 0 ≤ κ) (hS : ∀ x, κ * ‖x‖ ≤ ‖S x‖) (x : E₁ × U) :
    (max 1 ‖(a : E →L[ℝ] E₁ × E₂)‖ * max 1 ‖(b.symm : F₁ × F₂ →L[ℝ] F)‖)⁻¹ * κ * ‖x‖ ≤ ‖S₁ x‖ := by
  set α := max 1 ‖(a : E →L[ℝ] E₁ × E₂)‖
  set β := max 1 ‖(b.symm : F₁ × F₂ →L[ℝ] F)‖
  have hα : 1 ≤ α := le_max_left _ _
  have hβ : 1 ≤ β := le_max_left _ _
  obtain ⟨h1, h2⟩ := h (a.symm (x.1, 0), x.2)
  rw [a.apply_symm_apply, map_zero] at h1
  rw [a.apply_symm_apply] at h2
  have h3 : ‖x‖ ≤ α * ‖(a.symm (x.1, 0), x.2)‖ := by
    refine max_le ?_ ?_
    · have h4 := (a : E →L[ℝ] E₁ × E₂).le_opNorm (a.symm (x.1, 0))
      rw [ContinuousLinearEquiv.coe_coe, a.apply_symm_apply] at h4
      exact ((le_max_left _ _).trans h4).trans (mul_le_mul (le_max_right _ _) (le_max_left _ _)
        (norm_nonneg _) (zero_le_one.trans hα))
    · exact (norm_snd_le (a.symm (x.1, 0), x.2)).trans (le_mul_of_one_le_left (norm_nonneg _) hα)
  have h4 : ‖S (a.symm (x.1, 0), x.2)‖ ≤ β * ‖S₁ x‖ := by
    refine max_le ?_ ?_
    · have h5 := (b.symm : F₁ × F₂ →L[ℝ] F).le_opNorm ((S₁ x).1, 0)
      rw [ContinuousLinearEquiv.coe_coe, ← h1, b.symm_apply_apply, h1] at h5
      refine h5.trans (mul_le_mul (le_max_right _ _) ?_ (norm_nonneg _) (zero_le_one.trans hβ))
      exact max_le (le_max_left _ _) (norm_zero.trans_le (norm_nonneg _))
    · rw [h2]
      exact (norm_snd_le (S₁ x)).trans (le_mul_of_one_le_left (norm_nonneg _) hβ)
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  calc κ * ‖x‖ ≤ κ * (α * ‖(a.symm (x.1, 0), x.2)‖) := mul_le_mul_of_nonneg_left h3 hκ
    _ = α * (κ * ‖(a.symm (x.1, 0), x.2)‖) := by ring
    _ ≤ α * (β * ‖S₁ x‖) := mul_le_mul_of_nonneg_left ((hS _).trans h4) (by positivity)
    _ = α * β * ‖S₁ x‖ := by ring

end IsSumWith

variable {p q p' q' : ℕ} {a : E ≃L[ℝ] E₁ × E₂} {b : F ≃L[ℝ] F₁ × F₂}
  {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)}
  {S₁ : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)}
  {S₁' : E₁ × (Fin p' → ℝ) →L[ℝ] F₁ × (Fin q' → ℝ)} {T T' : E₂ →L[ℝ] F₂}

private theorem IsSumWith.padded (h : IsSumWith a b S S₁ T) :
    IsSumWith a b (padded S) (padded S₁) T := fun x =>
  ⟨(h (x.1, ((Tail.cons p).symm x.2).1)).1,
    congrArg (fun c => Tail.cons q (c, ((Tail.cons p).symm x.2).2))
      (h (x.1, ((Tail.cons p).symm x.2).1)).2⟩

/-- The summands of comparable operators are comparable. -/
theorem IsSumWith.sub_mem (h : IsSumWith a b S S₁ T) (h' : IsSumWith a b S' S₁' T')
    (hSS' : corner S' - corner S ∈ approximable E F) :
    corner S₁' - corner S₁ ∈ approximable E₁ F₁ ∧ T' - T ∈ approximable E₂ F₂ := by
  have h1 (x : E₁ × E₂) : b ((corner S' - corner S) (a.symm x)) =
      ((corner S₁' - corner S₁) x.1, (T' - T) x.2) := by
    have h2 := (h (a.symm x, 0)).1
    have h3 := (h' (a.symm x, 0)).1
    rw [a.apply_symm_apply] at h2 h3
    exact (map_sub b _ _).trans (congrArg₂ (· - ·) h3 h2)
  constructor
  · convert comp_mem_approximable (.fst ℝ F₁ F₂ ∘L (b : F →L[ℝ] F₁ × F₂))
      (mem_approximable_comp hSS' ((a.symm : E₁ × E₂ →L[ℝ] E) ∘L .inl ℝ E₁ E₂)) using 1
    exact ContinuousLinearMap.ext fun x => (congrArg Prod.fst (h1 (x, 0))).symm
  · convert comp_mem_approximable (.snd ℝ F₁ F₂ ∘L (b : F →L[ℝ] F₁ × F₂))
      (mem_approximable_comp hSS' ((a.symm : E₁ × E₂ →L[ℝ] E) ∘L .inr ℝ E₁ E₂)) using 1
    exact ContinuousLinearMap.ext fun x => (congrArg Prod.snd (h1 (0, x))).symm

/-- **Relative signs of direct sums** are products. -/
theorem IsSumWith.sign_eq [CompleteSpace E₁] [CompleteSpace F₁] (h : IsSumWith a b S S₁ T)
    (h' : IsSumWith a b S' S₁' T') (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (hSS' : corner S' - corner S ∈ approximable E F) :
    sign S S' = sign S₁ S₁' * relSign T T' := by
  obtain ⟨h1, h2⟩ := h.isInvertible hS
  obtain ⟨h3, h4⟩ := h'.isInvertible hS'
  obtain ⟨h5, h6⟩ := h.sub_mem h' hSS'
  have h7 := padded_sub_padded_mem h1 h3 h5
  have h8 := isInvertible_padded h1
  have h9 := isInvertible_padded h3
  rw [sign, h.padded.eq_comp, h'.padded.eq_comp, relSign_comp_left ⟨_, rfl⟩,
    relSign_comp_right (h8.prodMap h2) (h9.prodMap h4) (prodMap_mem_approximable h7 h6) ⟨_, rfl⟩,
    relSign_prodMap h8 h9 h7 h2 h4 h6, sign]

end FurtherProofs.InstantonKnot
