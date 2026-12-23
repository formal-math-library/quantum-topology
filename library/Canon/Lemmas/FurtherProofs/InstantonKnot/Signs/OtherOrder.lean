/-
Signs of glued operators, with the pieces in the other order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns

/-!
# The order of the pieces

If the two pieces of a manifold change their places, the further unknowns and equations of the glued
operators are permuted.  So the signs change by the product of the parities of the two operators.

## Main definition

* `FurtherProofs.InstantonKnot.HasParity 𝒟 e`: the parity of the index of the operators in `𝒟`.

## Main results

* `FurtherProofs.InstantonKnot.IsGlueing.swap`: glueing in the other order.
* `FurtherProofs.InstantonKnot.IsGlueing.multiplies_swap`: the signs.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The parity of the number of further unknowns and equations which make the operators in `𝒟`
invertible. -/
def HasParity (𝒟 : Set (E →L[ℝ] F)) (e : ZMod 2) : Prop :=
  ∀ ⦃p q : ℕ⦄ ⦃S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)⦄, corner S ∈ 𝒟 → S.IsInvertible →
    ((p + q : ℕ) : ZMod 2) = e

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem norm_swap (x : E × F) : ‖x.swap‖ = ‖x‖ := max_comm _ _

theorem neg_one_pow_val (n : ℕ) : (-1 : ℤ) ^ (n : ZMod 2).val = (-1) ^ n := by
  rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

section Parity

variable [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} {e e' : ZMod 2}

/-- The index of the operators in a class has a parity. -/
theorem IsOperatorClass.exists_hasParity (h : IsOperatorClass 𝒟) : ∃ e, HasParity 𝒟 e := by
  obtain ⟨p, q, S, hS, i⟩ := h.exists_isInvertible
  exact ⟨(p + q : ℕ), fun _ _ _ hS' i' =>
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.modEq hS' hS i' i)⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem HasParity.unique (h : HasParity 𝒟 e) (h' : HasParity 𝒟 e') (h𝒟 : IsOperatorClass 𝒟) :
    e = e' := by
  obtain ⟨p, q, S, hS, i⟩ := h𝒟.exists_isInvertible
  exact (h hS i).symm.trans (h' hS i)

end Parity

namespace Pieces

variable {P : Pieces E F (E₁ × E₂) (F₁ × F₂)} {T : E →L[ℝ] F} {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂}
  {c ε : ℝ}

theorem IsBoundedBy.swap (h : P.IsBoundedBy c) : P.swap.IsBoundedBy c where
  norm_cut u := (norm_swap _).trans_le (h.norm_cut u)
  norm_cutF w := (norm_swap _).trans_le (h.norm_cutF w)
  norm_glue v := (h.norm_glue v.swap).trans_eq (congrArg (c * ·) (norm_swap v))
  norm_glueF w := (h.norm_glueF w.swap).trans_eq (congrArg (c * ·) (norm_swap w))

theorem IsSplit.swap (h : P.IsSplit T (T₁.prodMap T₂) ε) : P.swap.IsSplit T (T₂.prodMap T₁) ε where
  comm_cut u := (norm_swap _).trans_le (h.comm_cut u)
  comm_glue v := (h.comm_glue v.swap).trans_eq (congrArg (ε * ·) (norm_swap v))

theorem glued_swap {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} :
    P.swap.glued T (together S₂ S₁) = P.glued T (swapped S₁ S₂) := rfl

end Pieces

variable {ι : Type*} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}

theorem IsExhausting.swap {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} (h : IsExhausting l P) :
    IsExhausting l fun i => (P i).swap where
  exists_isBoundedBy := h.exists_isBoundedBy.imp fun _ hc => hc.mono fun _ hi => hi.swap
  tendsto_glueF w := (continuous_swap.tendsto _).comp (h.tendsto_glueF w.swap)
  tendsto_comp φ := by
    have h1 : Continuous fun ψ : E₁ × E₂ →L[ℝ] ℝ =>
        ψ ∘L (ContinuousLinearEquiv.prodComm ℝ E₂ E₁ : E₂ × E₁ →L[ℝ] E₁ × E₂) := by fun_prop
    exact (h1.tendsto _).comp (h.tendsto_comp
      (φ ∘L (ContinuousLinearEquiv.prodComm ℝ E₁ E₂ : E₁ × E₂ →L[ℝ] E₂ × E₁)))

variable {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}

/-- Operators are glued in the other order. -/
theorem IsGlueing.swap (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) :
    IsGlueing l (fun i => (P i).swap) 𝒟 𝒟₂ 𝒟₁ where
  isExhausting := h.isExhausting.swap
  whole := h.whole
  first := h.second
  second := h.first
  exists_isSplit h₂ h₁ hε :=
    (h.exists_isSplit h₁ h₂ hε).mono fun _ ⟨T, hT, hs⟩ => ⟨T, hT, hs.swap⟩

variable {σ : BorderFunction E F} {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {χ : ℤ}
  {e₁ e₂ : ZMod 2} [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁] [CompleteSpace F₁]
  [CompleteSpace E₂] [CompleteSpace F₂]

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
/-- The parities add up. -/
theorem IsGlueing.hasParity [l.NeBot] (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (h₁ : HasParity 𝒟₁ e₁)
    (h₂ : HasParity 𝒟₂ e₂) : HasParity 𝒟 (e₁ + e₂) := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  intro p q S hS i
  rw [← h₁ hS₁ i₁, ← h₂ hS₂ i₂, ← Nat.cast_add]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.modEq hS₁ hS₂ hS i₁ i₂ i)

/-- **The signs with the pieces in the other order.** -/
theorem IsGlueing.multiplies_swap (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hσ : Orients 𝒟 σ)
    (h₁ : HasParity 𝒟₁ e₁) (h₂ : HasParity 𝒟₂ e₂) (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) :
    Multiplies l (fun i => (P i).swap) ((-1) ^ (e₁ * e₂).val * χ) 𝒟 σ 𝒟₂ σ₂ 𝒟₁ σ₁ := by
  intro p₂ q₂ p₁ q₁ S₂ S₁ hS₂ hS₁ i₂ i₁
  have iS := isInvertible_together i₁ i₂
  have iR := isInvertible_swapped i₁ i₂
  obtain ⟨ε₁, hε₁, f₁⟩ := hχ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε₂, hε₂, f₂⟩ := h.isExhausting.exists_sign_glued_eq iR iS (by
    rw [corner_together, corner_swapped, sub_self]
    exact zero_mem _)
  obtain ⟨ε₃, hε₃, f₃⟩ := h.isExhausting.exists_isInvertible_glued iR
  obtain ⟨ε₄, hε₄, f₄⟩ := h.isExhausting.exists_isInvertible_glued iS
  simp only [corner_together, corner_swapped] at f₂ f₃ f₄
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), ?_⟩
  filter_upwards [f₁, f₂, f₃, f₄] with i g₁ g₂ g₃ g₄ T hT hs
  have hs' := hs.swap
  have k₁ := hs'.mono ((min_le_left _ _).trans (min_le_left _ _))
  have k₂ := hs'.mono ((min_le_left _ _).trans (min_le_right _ _))
  have k₃ := hs'.mono ((min_le_right _ _).trans (min_le_left _ _))
  have k₄ := hs'.mono ((min_le_right _ _).trans (min_le_right _ _))
  rw [Pieces.glued_swap, hσ.eq_mul_sign (S := (P i).glued T (together S₁ S₂))
    (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) (g₄ T k₄) (g₃ T k₃), g₁ T hT k₁,
    sign_comm (g₄ T k₄) (g₃ T k₃), g₂ T T k₂ k₂, sign_swapped_together i₁ i₂, ← h₁ hS₁ i₁,
    ← h₂ hS₂ i₂, ← Nat.cast_mul, neg_one_pow_val]
  · have h3 : (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) * (-1) ^ (p₁ * p₂ + q₁ * q₂) =
        (-1) ^ (p₂ * (p₁ + q₁)) * (-1) ^ ((p₁ + q₁) * (p₂ + q₂)) := by
      rw [← pow_add, ← pow_add, show p₂ * (p₁ + q₁) + (p₁ + q₁) * (p₂ + q₂) =
        p₁ * (p₂ + q₂) + (p₁ * p₂ + q₁ * q₂) + 2 * (p₂ * q₁) by ring]
      exact neg_one_pow_congr (Nat.add_mul_mod_self_left _ _ _).symm
    linear_combination (χ * σ₁ S₁ * σ₂ S₂) * h3
  · rw [sub_self]
    exact zero_mem _
  · rw [Pieces.corner_glued, Pieces.corner_glued, sub_self]
    exact zero_mem _

end FurtherProofs.InstantonKnot
