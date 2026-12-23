/-
Signs for classes of comparable operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniformSign

/-!
# Signs for classes of operators

Let the operators in a class differ by limits of operators of finite rank.  Then each operator of
the class with further unknowns and equations orients the whole class.  If the operators are glued
from those of two other classes, their signs are products up to a common sign, as soon as the sign
of one glued operator does not depend on the place of the cut.

## Main definitions

* `FurtherProofs.InstantonKnot.BorderFunction E F`: numbers for operators with further unknowns
  and equations.
* `FurtherProofs.InstantonKnot.IsOperatorClass 𝒟`: a class of comparable operators.
* `FurtherProofs.InstantonKnot.Orients 𝒟 σ`: the numbers `σ` are signs for the class `𝒟`.
* `FurtherProofs.InstantonKnot.IsMultiple c 𝒟 σ τ`: the signs `τ` are `c` times the signs `σ`.
* `FurtherProofs.InstantonKnot.IsGlueing`: operators of one class are glued from two others.
* `FurtherProofs.InstantonKnot.HasGluedSign`: the sign of glued operators.
* `FurtherProofs.InstantonKnot.Multiplies`: signs multiply if operators are glued.

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.exists_orients`: signs exist.
* `FurtherProofs.InstantonKnot.IsGlueing.exists_multiplies`: one pair of operators is enough.
* `FurtherProofs.InstantonKnot.IsGlueing.multiplies_swap`: the order of the pieces.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {ι : Type*}

variable (E F) in
/-- A number for each operator from `E` to `F` with finitely many further unknowns and equations. -/
structure BorderFunction where
  /-- The number of an operator. -/
  toFun {p q : ℕ} : (E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) → ℤ

instance : CoeFun (BorderFunction E F) fun _ =>
    ∀ {p q : ℕ}, (E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) → ℤ := ⟨BorderFunction.toFun⟩

/-- The operators in `𝒟` differ by limits of operators of finite rank, and with finitely many
further unknowns and equations they become invertible. -/
structure IsOperatorClass (𝒟 : Set (E →L[ℝ] F)) : Prop where
  sub_mem {T T' : E →L[ℝ] F} : T ∈ 𝒟 → T' ∈ 𝒟 → T' - T ∈ approximable E F
  exists_isInvertible : ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
    corner S ∈ 𝒟 ∧ S.IsInvertible

/-- The signs `σ` orient the operators in `𝒟`: relative signs are products. -/
structure Orients (𝒟 : Set (E →L[ℝ] F)) (σ : BorderFunction E F) : Prop where
  mul_eq_sign {p q p' q' : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)} : corner S ∈ 𝒟 → corner S' ∈ 𝒟 →
      S.IsInvertible → S'.IsInvertible → σ S * σ S' = sign S S'

/-- The signs `τ` are the multiples of the signs `σ` by `c`. -/
def IsMultiple (c : ℤ) (𝒟 : Set (E →L[ℝ] F)) (σ τ : BorderFunction E F) : Prop :=
  ∀ ⦃p q : ℕ⦄ (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S ∈ 𝒟 → S.IsInvertible →
    τ S = c * σ S

/-- Operators in `𝒟` are glued from operators in `𝒟₁` and in `𝒟₂`, at places which move away. -/
structure IsGlueing (l : Filter ι) (P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)) (𝒟 : Set (E →L[ℝ] F))
    (𝒟₁ : Set (E₁ →L[ℝ] F₁)) (𝒟₂ : Set (E₂ →L[ℝ] F₂)) : Prop where
  isExhausting : IsExhausting l P
  whole : IsOperatorClass 𝒟
  first : IsOperatorClass 𝒟₁
  second : IsOperatorClass 𝒟₂
  exists_isSplit {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} {ε : ℝ} : T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → 0 < ε →
    ∀ᶠ i in l, ∃ T ∈ 𝒟, (P i).IsSplit T (T₁.prodMap T₂) ε

/-- In the end all operators in `𝒟` which are glued from `S₁` and `S₂` have the sign `s`. -/
def HasGluedSign (l : Filter ι) (P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)) (𝒟 : Set (E →L[ℝ] F))
    (σ : BorderFunction E F) {p₁ q₁ p₂ q₂ : ℕ} (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)) (s : ℤ) : Prop :=
  ∃ ε > 0, ∀ᶠ i in l, ∀ T ∈ 𝒟, (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε →
    σ ((P i).glued T (together S₁ S₂)) = s

/-- The signs `σ` of operators in `𝒟` which are glued from operators in `𝒟₁` and `𝒟₂` are products
of the signs `σ₁` and `σ₂`, up to the order of the further unknowns and equations and up to the sign
`χ`. -/
def Multiplies (l : Filter ι) (P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)) (χ : ℤ)
    (𝒟 : Set (E →L[ℝ] F)) (σ : BorderFunction E F) (𝒟₁ : Set (E₁ →L[ℝ] F₁))
    (σ₁ : BorderFunction E₁ F₁) (𝒟₂ : Set (E₂ →L[ℝ] F₂)) (σ₂ : BorderFunction E₂ F₂) : Prop :=
  ∀ ⦃p₁ q₁ p₂ q₂ : ℕ⦄ (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)), corner S₁ ∈ 𝒟₁ → corner S₂ ∈ 𝒟₂ →
      S₁.IsInvertible → S₂.IsInvertible →
        HasGluedSign l P 𝒟 σ S₁ S₂ ((-1) ^ (p₁ * (p₂ + q₂)) * (χ * (σ₁ S₁ * σ₂ S₂)))

namespace Orients

variable {𝒟 : Set (E →L[ℝ] F)} {σ τ : BorderFunction E F} {c : ℤ} {p q p' q' : ℕ}
  {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)}

theorem mul_self (h : Orients 𝒟 σ) (hS : corner S ∈ 𝒟) (hi : S.IsInvertible) : σ S * σ S = 1 := by
  rw [h.mul_eq_sign hS hS hi hi, sign_self]

theorem eq_mul_sign (h : Orients 𝒟 σ) (hS : corner S ∈ 𝒟) (hS' : corner S' ∈ 𝒟)
    (hi : S.IsInvertible) (hi' : S'.IsInvertible) : σ S' = σ S * sign S S' := by
  rw [← h.mul_eq_sign hS hS' hi hi', ← mul_assoc, h.mul_self hS hi, one_mul]

theorem of_isMultiple (h : Orients 𝒟 σ) (hτ : IsMultiple c 𝒟 σ τ) (hc : c * c = 1) :
    Orients 𝒟 τ where
  mul_eq_sign hS hS' i i' := by
    rw [hτ _ hS i, hτ _ hS' i', mul_mul_mul_comm, hc, one_mul, h.mul_eq_sign hS hS' i i']

/-- Any two orientations of a class are multiples. -/
theorem exists_isMultiple (hσ : Orients 𝒟 σ) (hτ : Orients 𝒟 τ) (h : IsOperatorClass 𝒟) :
    ∃ c, c * c = 1 ∧ IsMultiple c 𝒟 σ τ := by
  obtain ⟨p, q, S, hS, i⟩ := h.exists_isInvertible
  have h1 := hσ.mul_self hS i
  refine ⟨σ S * τ S, ?_, fun m n S' hS' i' => ?_⟩
  · rw [mul_mul_mul_comm, h1, one_mul, hτ.mul_self hS i]
  · rw [hτ.eq_mul_sign hS hS' i i', hσ.eq_mul_sign hS hS' i i']
    linear_combination -τ S * sign S S' * h1

end Orients

theorem IsMultiple.refl (𝒟 : Set (E →L[ℝ] F)) (σ : BorderFunction E F) : IsMultiple 1 𝒟 σ σ :=
  fun _ _ _ _ _ => (one_mul _).symm

theorem neg_one_pow_congr {m n : ℕ} (h : m ≡ n [MOD 2]) : (-1 : ℤ) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

theorem neg_one_pow_mul_self (m : ℕ) : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

namespace IsOperatorClass

variable [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} {p q p' q' : ℕ}
  {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)}

/-- The signs of a class exist, and one of them may be prescribed. -/
theorem exists_orients (h : IsOperatorClass 𝒟) (hS : corner S ∈ 𝒟) (hi : S.IsInvertible) {s : ℤ}
    (hs : s * s = 1) : ∃ σ : BorderFunction E F, Orients 𝒟 σ ∧ σ S = s := by
  refine ⟨⟨fun S' => s * sign S S'⟩, ⟨fun {_ _ _ _ S₁ S₂} h₁ h₂ i₁ i₂ => ?_⟩, ?_⟩
  · change s * sign S S₁ * (s * sign S S₂) = _
    rw [mul_mul_mul_comm, hs, one_mul, sign_comm hi i₁ (h.sub_mem hS h₁),
      sign_mul_sign i₁ hi i₂ (h.sub_mem h₁ hS) (h.sub_mem hS h₂)]
  · change s * sign S S = s
    rw [sign_self, mul_one]

/-- The parity of the number of unknowns and equations. -/
theorem modEq (h : IsOperatorClass 𝒟) (hS : corner S ∈ 𝒟) (hS' : corner S' ∈ 𝒟)
    (hi : S.IsInvertible) (hi' : S'.IsInvertible) : p + q ≡ p' + q' [MOD 2] := by
  have h1 := add_eq_add hi hi' (h.sub_mem hS hS')
  rw [Nat.ModEq]
  omega

end IsOperatorClass

section Glueing

variable {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟 : Set (E →L[ℝ] F)}
  {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F}
  {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {χ χ' s : ℤ} {p₁ q₁ p₂ q₂ : ℕ}
  {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)} {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}

/-- Signs which multiply do so with one common sign. -/
theorem IsGlueing.multiplies_unique [l.NeBot] (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hχ' : Multiplies l P χ' 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) : χ = χ' := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  obtain ⟨ε, hε, h1⟩ := hχ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε', hε', h2⟩ := hχ' S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨i, h1, h2, T, hT, h3⟩ := (h1.and (h2.and
    (h.exists_isSplit hS₁ hS₂ (lt_min hε hε')))).exists
  have h4 := (h1 T hT (h3.mono (min_le_left _ _))).symm.trans (h2 T hT (h3.mono (min_le_right _ _)))
  have e₁ := hσ₁.mul_self hS₁ i₁
  have e₂ := hσ₂.mul_self hS₂ i₂
  have e₃ := neg_one_pow_mul_self (p₁ * (p₂ + q₂))
  linear_combination (-1) ^ (p₁ * (p₂ + q₂)) * σ₁ S₁ * σ₂ S₂ * h4 - (χ - χ') *
    ((-1) ^ (p₁ * (p₂ + q₂)) * (-1) ^ (p₁ * (p₂ + q₂)) * (σ₁ S₁ * σ₁ S₁) * e₂ +
      (-1) ^ (p₁ * (p₂ + q₂)) * (-1) ^ (p₁ * (p₂ + q₂)) * e₁ + e₃)

variable [CompleteSpace E] [CompleteSpace F]

/-- An operator which is glued from two others, of the given sign. -/
theorem IsGlueing.exists_glued [l.NeBot] (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hS₁ : corner S₁ ∈ 𝒟₁)
    (hS₂ : corner S₂ ∈ 𝒟₂) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
    (hs : HasGluedSign l P 𝒟 σ S₁ S₂ s) :
    ∃ S : E × (Fin (p₁ + p₂) → ℝ) →L[ℝ] F × (Fin (q₁ + q₂) → ℝ),
      corner S ∈ 𝒟 ∧ S.IsInvertible ∧ σ S = s := by
  obtain ⟨ε, hε, h1⟩ := hs
  obtain ⟨ε', hε', h2⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  obtain ⟨i, h1, h2, T, hT, h3⟩ := (h1.and (h2.and
    (h.exists_isSplit hS₁ hS₂ (lt_min hε hε')))).exists
  refine ⟨_, by rwa [Pieces.corner_glued], h2 T ?_, h1 T hT (h3.mono (min_le_left _ _))⟩
  rw [corner_together]
  exact h3.mono (min_le_right _ _)

/-- The parities of the numbers of unknowns and equations add up. -/
theorem IsGlueing.modEq [l.NeBot] (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS₁ : corner S₁ ∈ 𝒟₁) (hS₂ : corner S₂ ∈ 𝒟₂)
    (hS : corner S ∈ 𝒟) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) (i : S.IsInvertible) :
    p + q ≡ p₁ + q₁ + (p₂ + q₂) [MOD 2] := by
  obtain ⟨S', h1, h2, -⟩ := h.exists_glued (σ := ⟨fun _ => 0⟩) hS₁ hS₂ i₁ i₂
    ⟨1, one_pos, .of_forall fun _ _ _ _ => rfl⟩
  rw [add_add_add_comm]
  exact h.whole.modEq hS h1 i h2

/-- Signs which multiply also do so if they are changed by common factors. -/
theorem IsGlueing.multiplies_of_isMultiple {τ : BorderFunction E F} {τ₁ : BorderFunction E₁ F₁}
    {τ₂ : BorderFunction E₂ F₂} {c c₁ c₂ : ℤ} (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hτ : IsMultiple c 𝒟 σ τ)
    (hτ₁ : IsMultiple c₁ 𝒟₁ σ₁ τ₁) (hτ₂ : IsMultiple c₂ 𝒟₂ σ₂ τ₂) (hc₁ : c₁ * c₁ = 1)
    (hc₂ : c₂ * c₂ = 1) : Multiplies l P (c * (c₁ * c₂) * χ) 𝒟 τ 𝒟₁ τ₁ 𝒟₂ τ₂ := by
  intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε, hε, e⟩ := hχ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε', hε', e'⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  rw [corner_together] at e'
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  filter_upwards [e, e'] with i f f' T hT s
  rw [hτ _ (by rwa [Pieces.corner_glued]) (f' T (s.mono (min_le_right _ _))),
    f T hT (s.mono (min_le_left _ _)), hτ₁ S₁ hS₁ i₁, hτ₂ S₂ hS₂ i₂]
  linear_combination -((-1) ^ (p₁ * (p₂ + q₂)) * c * χ * σ₁ S₁ * σ₂ S₂) * (c₂ * c₂ * hc₁ + hc₂)

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- **One pair of operators is enough** to see that the signs multiply. -/
theorem IsGlueing.multiplies_of_pair (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hσ : Orients 𝒟 σ)
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) (hS₁ : corner S₁ ∈ 𝒟₁) (hS₂ : corner S₂ ∈ 𝒟₂)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
    (hs : HasGluedSign l P 𝒟 σ S₁ S₂ ((-1) ^ (p₁ * (p₂ + q₂)) * (χ * (σ₁ S₁ * σ₂ S₂)))) :
    Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  intro m₁ n₁ m₂ n₂ R₁ R₂ hR₁ hR₂ j₁ j₂
  have iS := isInvertible_together i₁ i₂
  have iR := isInvertible_together j₁ j₂
  have hRS : corner (E := E₁ × E₂) (F := F₁ × F₂) (together R₁ R₂) -
      corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) ∈
        approximable (E₁ × E₂) (F₁ × F₂) := by
    rw [corner_together, corner_together]
    exact prodMap_mem_approximable (h.first.sub_mem hS₁ hR₁) (h.second.sub_mem hS₂ hR₂)
  obtain ⟨ε₀, hε₀, e₀⟩ := hs
  obtain ⟨ε₁, hε₁, e₁⟩ := h.isExhausting.exists_sign_glued_eq iS iR hRS
  obtain ⟨ε₂, hε₂, e₂⟩ := h.isExhausting.exists_isInvertible_glued iS
  obtain ⟨ε₃, hε₃, e₃⟩ := h.isExhausting.exists_isInvertible_glued iR
  simp only [corner_together] at e₁ e₂ e₃
  refine ⟨min ε₁ ε₃, lt_min hε₁ hε₃, ?_⟩
  filter_upwards [e₀, e₁, e₂, e₃, h.exists_isSplit hS₁ hS₂ (lt_min hε₀ (lt_min hε₁ hε₂))] with i f₀
    f₁ f₂ f₃ ⟨T₀, hT₀, s₀⟩ T hT s
  have k₀ := s₀.mono (min_le_left _ _)
  have k₁ := s₀.mono ((min_le_right _ _).trans (min_le_left _ _))
  have k₂ := s₀.mono ((min_le_right _ _).trans (min_le_right _ _))
  have hpar := h.second.modEq hS₂ hR₂ i₂ j₂
  rw [hσ.eq_mul_sign (S := (P i).glued T₀ (together S₁ S₂)) (by rwa [Pieces.corner_glued])
    (by rwa [Pieces.corner_glued]) (f₂ T₀ k₂) (f₃ T (s.mono (min_le_right _ _))), f₀ T₀ hT₀ k₀,
    f₁ T₀ T k₁ (s.mono (min_le_left _ _)) (h.whole.sub_mem hT₀ hT), sign_together i₁ j₁ i₂ j₂
      (h.first.sub_mem hS₁ hR₁) (h.second.sub_mem hS₂ hR₂), hσ₁.eq_mul_sign hS₁ hR₁ i₁ j₁,
    hσ₂.eq_mul_sign hS₂ hR₂ i₂ j₂]
  have h3 : (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) * (-1) ^ ((p₁ + m₁) * (p₂ + q₂)) =
      (-1) ^ (m₁ * (m₂ + n₂)) := by
    rw [← pow_add, show p₁ * (p₂ + q₂) + (p₁ + m₁) * (p₂ + q₂) =
      m₁ * (p₂ + q₂) + 2 * (p₁ * (p₂ + q₂)) by ring]
    exact neg_one_pow_congr ((Nat.add_mul_mod_self_left _ _ _).trans (hpar.mul_left m₁))
  linear_combination (χ * σ₁ S₁ * σ₂ S₂ * sign S₁ R₁ * sign S₂ R₂) * h3

/-- **The signs multiply** up to one common sign, as soon as the sign of one glued operator does not
depend on the place of the cut. -/
theorem IsGlueing.exists_multiplies [l.NeBot] (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hσ : Orients 𝒟 σ)
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) (hS₁ : corner S₁ ∈ 𝒟₁) (hS₂ : corner S₂ ∈ 𝒟₂)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) (hs : HasGluedSign l P 𝒟 σ S₁ S₂ s) :
    ∃ χ, χ * χ = 1 ∧ Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  obtain ⟨S, hS, i, rfl⟩ := h.exists_glued hS₁ hS₂ i₁ i₂ hs
  have e := hσ.mul_self hS i
  have e₁ := hσ₁.mul_self hS₁ i₁
  have e₂ := hσ₂.mul_self hS₂ i₂
  have e₃ := neg_one_pow_mul_self (p₁ * (p₂ + q₂))
  refine ⟨(-1) ^ (p₁ * (p₂ + q₂)) * σ S * (σ₁ S₁ * σ₂ S₂), ?_,
    h.multiplies_of_pair hσ hσ₁ hσ₂ hS₁ hS₂ i₁ i₂ ?_⟩
  · linear_combination (σ S * σ S * (σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * e₃ +
      ((σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * e + (σ₂ S₂ * σ₂ S₂) * e₁ + e₂
  · convert hs using 1
    linear_combination (σ S * (σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * e₃ +
      (σ S * (σ₂ S₂ * σ₂ S₂)) * e₁ + σ S * e₂

end Glueing

end FurtherProofs.InstantonKnot
