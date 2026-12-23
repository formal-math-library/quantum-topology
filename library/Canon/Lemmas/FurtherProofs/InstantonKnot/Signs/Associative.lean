/-
Signs of operators which are glued from three pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns

/-!
# Glueing is associative

A manifold is cut at two places.  The operators over the whole are glued from those over the first
two pieces and the last one, and also from those over the first piece and the last two.  So there
are four classes of glued operators, and four signs which compare orientations of a class with those
of its pieces.  Three of these signs determine the fourth one.

## Main definition

* `FurtherProofs.InstantonKnot.IsTriple`: operators are glued from three pieces in two ways.

## Main results

* `FurtherProofs.InstantonKnot.IsTriple.mul_mul_eq`: **glueing is associative**.
* `FurtherProofs.InstantonKnot.IsTriple.exists_multiplies_later`: signs which multiply on the last
  two pieces also do so on the whole.
* `FurtherProofs.InstantonKnot.IsTriple.eventually_multiplies_last`: the converse.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι} {E F E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂] [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂]
  [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃] [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- The operators in `𝒟` are glued from those in `𝒟₁`, `𝒟₂` and `𝒟₃`, in two ways. -/
structure IsTriple (l : Filter ι) (A : ι → Pieces E F (E₁₂ × E₃) (F₁₂ × F₃))
    (B : ι → Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)) (C : ι → Pieces E F (E₁ × E₂₃) (F₁ × F₂₃))
    (D : ι → ι → Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)) (𝒟 : Set (E →L[ℝ] F))
    (𝒟₁₂ : Set (E₁₂ →L[ℝ] F₁₂)) (𝒟₂₃ : Set (E₂₃ →L[ℝ] F₂₃)) (𝒟₁ : Set (E₁ →L[ℝ] F₁))
    (𝒟₂ : Set (E₂ →L[ℝ] F₂)) (𝒟₃ : Set (E₃ →L[ℝ] F₃)) : Prop where
  later : IsGlueing l A 𝒟 𝒟₁₂ 𝒟₃
  first : IsGlueing l B 𝒟₁₂ 𝒟₁ 𝒟₂
  earlier : IsGlueing l C 𝒟 𝒟₁ 𝒟₂₃
  last : ∀ᶠ a in l, IsGlueing l (D a) 𝒟₂₃ 𝒟₂ 𝒟₃
  exists_isBoundedBy : ∃ c, ∀ᶠ a in l, ∀ᶠ b in l, (D a b).IsBoundedBy c
  eventually_isTwoCuts : ∀ᶠ a in l, ∀ᶠ b in l, Pieces.IsTwoCuts (A b) (B a) (C a) (D a b)
  exists_agreeNear : ∃ V ∈ 𝒟₂₃, ∃ T ∈ 𝒟₂, ∃ (L : E₂ →L[ℝ] F₂) (L' : E₃ →L[ℝ] F₃),
    AgreeNear l B T L ∧ ∀ ε > 0, ∀ᶠ a in l, ∀ᶠ b in l, (D a b).IsSplit V (L.prodMap L') ε

namespace IsTriple

variable {A : ι → Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)} {B : ι → Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)}
  {C : ι → Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)} {D : ι → ι → Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)}
  {𝒟 : Set (E →L[ℝ] F)} {𝒟₁₂ : Set (E₁₂ →L[ℝ] F₁₂)} {𝒟₂₃ : Set (E₂₃ →L[ℝ] F₂₃)}
  {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {𝒟₃ : Set (E₃ →L[ℝ] F₃)}

theorem isExhaustingTwice (h : IsTriple l A B C D 𝒟 𝒟₁₂ 𝒟₂₃ 𝒟₁ 𝒟₂ 𝒟₃) :
    IsExhaustingTwice l A B C D where
  later := h.later.isExhausting
  first := h.first.isExhausting
  earlier := h.earlier.isExhausting
  last := h.last.mono fun _ ha => ha.isExhausting
  exists_isBoundedBy := h.exists_isBoundedBy
  eventually_isTwoCuts := h.eventually_isTwoCuts

variable {σ : BorderFunction E F} {σ₁₂ : BorderFunction E₁₂ F₁₂} {σ₂₃ : BorderFunction E₂₃ F₂₃}
  {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {σ₃ : BorderFunction E₃ F₃}
  {p₁ q₁ p₂ q₂ p₃ q₃ p q : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}
  {S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)}
  {V : E₂₃ × (Fin p → ℝ) →L[ℝ] F₂₃ × (Fin q → ℝ)} [CompleteSpace E] [CompleteSpace F]
  [CompleteSpace E₁₂] [CompleteSpace F₁₂] [CompleteSpace E₂₃] [CompleteSpace F₂₃]
  [CompleteSpace E₁]

/-- At an early place `a` there is an operator over the first two pieces with the given signs.  If
it is glued at a late place `b`, the sign is that of an operator over the last two pieces. -/
private theorem exists_glued (h : IsTriple l A B C D 𝒟 𝒟₁₂ 𝒟₂₃ 𝒟₁ 𝒟₂ 𝒟₃)
    (hσ : Orients 𝒟 σ) (hσ₂₃ : Orients 𝒟₂₃ σ₂₃) (hS₁ : corner S₁ ∈ 𝒟₁) (hS₂ : corner S₂ ∈ 𝒟₂)
    (hV : corner V ∈ 𝒟₂₃) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) (i₃ : S₃.IsInvertible)
    (i : V.IsInvertible) : ∃ ε₀ > 0, ∀ ε > 0, ∀ᶠ a in l,
      ∃ T₁₂ ∈ 𝒟₁₂, ∃ T' ∈ 𝒟, (B a).IsSplit T₁₂ ((corner S₁).prodMap (corner S₂)) ε ∧
        (C a).IsSplit T' ((corner S₁).prodMap (corner V)) ε ∧
        ((B a).glued T₁₂ (together S₁ S₂)).IsInvertible ∧
        ((C a).glued T' (together S₁ V)).IsInvertible ∧ ∃ ε₁ > 0, ∀ᶠ b in l, ∀ T ∈ 𝒟, ∀ T₂₃ ∈ 𝒟₂₃,
          (A b).IsSplit T (T₁₂.prodMap (corner S₃)) ε₁ →
          (D a b).IsSplit T₂₃ ((corner S₂).prodMap (corner S₃)) ε₀ →
            σ ((C a).glued T' (together S₁ V)) *
              σ ((A b).glued T (together ((B a).glued T₁₂ (together S₁ S₂)) S₃)) =
                σ₂₃ V * σ₂₃ ((D a b).glued T₂₃ (together S₂ S₃)) := by
  obtain ⟨V₀, hV₀, T₀, hT₀, L, L', hL, hL'⟩ := h.exists_agreeNear
  obtain ⟨ε₀, hε₀, e₀⟩ := h.isExhaustingTwice.exists_sign_glued_eq i₁ i₂ i₃ i hL'
    (h.earlier.isExhausting.agreeNear (h.earlier.second.sub_mem hV₀ hV))
    ((h.first.isExhausting.agreeNear (h.first.second.sub_mem hT₀ hS₂)).trans hL)
  obtain ⟨ε₂, hε₂, e₂⟩ := h.first.isExhausting.exists_isInvertible_glued
    (isInvertible_together i₁ i₂)
  obtain ⟨ε₃, hε₃, e₃⟩ := h.earlier.isExhausting.exists_isInvertible_glued
    (isInvertible_together i₁ i)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  filter_upwards [e₀, e₂, e₃, h.first.exists_isSplit hS₁ hS₂ (lt_min hε (lt_min hε₀ hε₂)),
    h.earlier.exists_isSplit hS₁ hV (lt_min hε (lt_min hε₀ hε₃))] with a f₀ f₂ f₃ ⟨T₁₂, hT₁₂, s₁₂⟩
    ⟨T', hT', s'⟩
  rw [corner_together] at f₂ f₃
  have j₂ := f₂ T₁₂ (s₁₂.mono ((min_le_right _ _).trans (min_le_right _ _)))
  have j₃ := f₃ T' (s'.mono ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ε₄, hε₄, e₄⟩ := h.later.isExhausting.exists_isInvertible_glued
    (isInvertible_together j₂ i₃)
  rw [corner_together, Pieces.corner_glued] at e₄
  refine ⟨T₁₂, hT₁₂, T', hT', s₁₂.mono (min_le_left _ _), s'.mono (min_le_left _ _), j₂, j₃,
    min ε₀ ε₄, lt_min hε₀ hε₄, ?_⟩
  filter_upwards [f₀ T₁₂ T' (s₁₂.mono ((min_le_right _ _).trans (min_le_left _ _)))
    (s'.mono ((min_le_right _ _).trans (min_le_left _ _))), e₄] with b g₀ g₄ T hT T₂₃ hT₂₃ sT s₂₃
  obtain ⟨k₁, k₂⟩ := g₀ T T₂₃ (sT.mono (min_le_left _ _)) s₂₃ (h.later.whole.sub_mem hT' hT)
    (h.earlier.second.sub_mem hV hT₂₃)
  rw [hσ.mul_eq_sign (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) j₃
    (g₄ T (sT.mono (min_le_right _ _))), k₂,
    hσ₂₃.mul_eq_sign hV (by rwa [Pieces.corner_glued]) i k₁]

variable {χA χB χC χD : ℤ}

/-- The signs of the numbers of unknowns. -/
private theorem neg_one_pow_mul {p₁ p₂ m₂ m₃ m : ℕ} (h : m ≡ m₂ + m₃ [MOD 2]) :
    (-1 : ℤ) ^ (p₁ * m) * (-1) ^ ((p₁ + p₂) * m₃) * (-1) ^ (p₁ * m₂) = (-1) ^ (p₂ * m₃) := by
  have h1 := neg_one_pow_congr (h.mul_left p₁)
  rw [h1, ← pow_add, ← pow_add, show p₁ * (m₂ + m₃) + (p₁ + p₂) * m₃ + p₁ * m₂ =
    p₂ * m₃ + 2 * (p₁ * (m₂ + m₃)) by ring]
  exact neg_one_pow_congr (Nat.add_mul_mod_self_left _ _ _)

/-- **Glueing is associative**: the signs of the four ways to glue two pieces. -/
theorem mul_mul_eq [l.NeBot] (h : IsTriple l A B C D 𝒟 𝒟₁₂ 𝒟₂₃ 𝒟₁ 𝒟₂ 𝒟₃) (hσ : Orients 𝒟 σ)
    (hσ₂₃ : Orients 𝒟₂₃ σ₂₃) (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) (hσ₃ : Orients 𝒟₃ σ₃)
    (hA : Multiplies l A χA 𝒟 σ 𝒟₁₂ σ₁₂ 𝒟₃ σ₃) (hB : Multiplies l B χB 𝒟₁₂ σ₁₂ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hC : Multiplies l C χC 𝒟 σ 𝒟₁ σ₁ 𝒟₂₃ σ₂₃)
    (hD : ∃ᶠ a in l, Multiplies l (D a) χD 𝒟₂₃ σ₂₃ 𝒟₂ σ₂ 𝒟₃ σ₃) : χA * χB * χC = χD := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.first.second.exists_isInvertible
  obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := h.later.second.exists_isInvertible
  obtain ⟨p, q, V, hV, i⟩ := h.earlier.second.exists_isInvertible
  obtain ⟨ε₀, hε₀, e₀⟩ := h.exists_glued hσ hσ₂₃ hS₁ hS₂ hV i₁ i₂ i₃ i
  obtain ⟨εB, hεB, eB⟩ := hB S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨εC, hεC, eC⟩ := hC S₁ V hS₁ hV i₁ i
  obtain ⟨a, hDa, ⟨T₁₂, hT₁₂, T', hT', s₁₂, s', j₂, j₃, ε₁, hε₁, e₁⟩, fB, fC, hL⟩ :=
    (hD.and_eventually ((e₀ _ (lt_min hεB hεC)).and (eB.and (eC.and h.last)))).exists
  replace fB := fB T₁₂ hT₁₂ (s₁₂.mono (min_le_left _ _))
  replace fC := fC T' hT' (s'.mono (min_le_right _ _))
  have hX : corner ((B a).glued T₁₂ (together S₁ S₂)) = T₁₂ := Pieces.corner_glued
  generalize (B a).glued T₁₂ (together S₁ S₂) = X at *
  subst hX
  obtain ⟨εA, hεA, eA⟩ := hA X S₃ hT₁₂ hS₃ j₂ i₃
  obtain ⟨εD, hεD, eD⟩ := hDa S₂ S₃ hS₂ hS₃ i₂ i₃
  obtain ⟨b, f₁, fA, fD, ⟨T, hT, sT⟩, T₂₃, hT₂₃, s₂₃⟩ := (e₁.and (eA.and (eD.and
    ((h.later.exists_isSplit hT₁₂ hS₃ (lt_min hε₁ hεA)).and
      (hL.exists_isSplit hS₂ hS₃ (lt_min hε₀ hεD)))))).exists
  replace f₁ := f₁ T hT T₂₃ hT₂₃ (sT.mono (min_le_left _ _)) (s₂₃.mono (min_le_left _ _))
  rw [fC, fA T hT (sT.mono (min_le_right _ _)), fD T₂₃ hT₂₃ (s₂₃.mono (min_le_right _ _)), fB] at f₁
  have h1 := neg_one_pow_mul (p₁ := p₁) (p₂ := p₂) (hL.modEq hS₂ hS₃ hV i₂ i₃ i)
  have k₁ := hσ₁.mul_self hS₁ i₁
  have k₂ := hσ₂.mul_self hS₂ i₂
  have k₃ := hσ₃.mul_self hS₃ i₃
  have k := hσ₂₃.mul_self hV i
  have h2 := neg_one_pow_mul_self (p₂ * (p₃ + q₃))
  generalize (-1 : ℤ) ^ (p₂ * (p₃ + q₃)) = d at *
  generalize σ₁ S₁ = s, σ₂ S₂ = t, σ₃ S₃ = u, σ₂₃ V = v at *
  linear_combination (d * v * t * u) * f₁ -
    χA * χB * χC * (d * s ^ 2 * v ^ 2 * t ^ 2 * u ^ 2 * h1 + s ^ 2 * v ^ 2 * t ^ 2 * u ^ 2 * h2 +
      v ^ 2 * t ^ 2 * u ^ 2 * k₁ + t ^ 2 * u ^ 2 * k + u ^ 2 * k₂ + k₃) +
    χD * (v ^ 2 * t ^ 2 * u ^ 2 * h2 + t ^ 2 * u ^ 2 * k + u ^ 2 * k₂ + k₃)

variable [CompleteSpace E₃] [CompleteSpace F₃]

/-- **The signs on the whole**: if the sign of one operator which is glued from the last two pieces
does not depend on the place of the cut, then the signs multiply if the last piece is glued to the
whole. -/
theorem exists_multiplies_later [l.NeBot] (h : IsTriple l A B C D 𝒟 𝒟₁₂ 𝒟₂₃ 𝒟₁ 𝒟₂ 𝒟₃)
    (hσ : Orients 𝒟 σ) (hσ₁₂ : Orients 𝒟₁₂ σ₁₂) (hσ₂₃ : Orients 𝒟₂₃ σ₂₃) (hσ₃ : Orients 𝒟₃ σ₃)
    (hS₂ : corner S₂ ∈ 𝒟₂) (hS₃ : corner S₃ ∈ 𝒟₃) (i₂ : S₂.IsInvertible) (i₃ : S₃.IsInvertible)
    (hD : ∃ᶠ a in l, ∃ s, HasGluedSign l (D a) 𝒟₂₃ σ₂₃ S₂ S₃ s) :
    ∃ χ, χ * χ = 1 ∧ Multiplies l A χ 𝒟 σ 𝒟₁₂ σ₁₂ 𝒟₃ σ₃ := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.first.exists_isInvertible
  obtain ⟨p, q, V, hV, i⟩ := h.earlier.second.exists_isInvertible
  obtain ⟨ε₀, hε₀, e₀⟩ := h.exists_glued hσ hσ₂₃ hS₁ hS₂ hV i₁ i₂ i₃ i
  obtain ⟨a, ⟨s, εD, hεD, eD⟩, ⟨T₁₂, hT₁₂, T', hT', -, -, j₂, j₃, ε₁, hε₁, e₁⟩, hL⟩ :=
    (hD.and_eventually ((e₀ 1 one_pos).and h.last)).exists
  have hX : corner ((B a).glued T₁₂ (together S₁ S₂)) = T₁₂ := Pieces.corner_glued
  have hY := hσ.mul_self (S := (C a).glued T' (together S₁ V)) (by rwa [Pieces.corner_glued]) j₃
  generalize (B a).glued T₁₂ (together S₁ S₂) = X at *
  generalize σ ((C a).glued T' (together S₁ V)) = c at *
  subst hX
  refine h.later.exists_multiplies hσ hσ₁₂ hσ₃ hT₁₂ hS₃ j₂ i₃ (s := c * (σ₂₃ V * s)) ⟨ε₁, hε₁, ?_⟩
  filter_upwards [e₁, eD, hL.exists_isSplit hS₂ hS₃ (lt_min hε₀ hεD)] with b f₁ fD
    ⟨T₂₃, hT₂₃, s₂₃⟩ T hT sT
  rw [← fD T₂₃ hT₂₃ (s₂₃.mono (min_le_right _ _)),
    ← f₁ T hT T₂₃ hT₂₃ sT (s₂₃.mono (min_le_left _ _)), ← mul_assoc, hY, one_mul]

/-- **The signs on the last two pieces** are determined by the other three signs. -/
theorem eventually_multiplies_last [l.NeBot] [CompleteSpace E₂] [CompleteSpace F₂]
    (h : IsTriple l A B C D 𝒟 𝒟₁₂ 𝒟₂₃ 𝒟₁ 𝒟₂ 𝒟₃)
    (hσ : Orients 𝒟 σ) (hσ₂₃ : Orients 𝒟₂₃ σ₂₃) (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂)
    (hσ₃ : Orients 𝒟₃ σ₃) (hA : Multiplies l A χA 𝒟 σ 𝒟₁₂ σ₁₂ 𝒟₃ σ₃)
    (hB : Multiplies l B χB 𝒟₁₂ σ₁₂ 𝒟₁ σ₁ 𝒟₂ σ₂) (hC : Multiplies l C χC 𝒟 σ 𝒟₁ σ₁ 𝒟₂₃ σ₂₃) :
    ∀ᶠ a in l, Multiplies l (D a) (χA * χB * χC) 𝒟₂₃ σ₂₃ 𝒟₂ σ₂ 𝒟₃ σ₃ := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.first.second.exists_isInvertible
  obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := h.later.second.exists_isInvertible
  obtain ⟨p, q, V, hV, i⟩ := h.earlier.second.exists_isInvertible
  obtain ⟨ε₀, hε₀, e₀⟩ := h.exists_glued hσ hσ₂₃ hS₁ hS₂ hV i₁ i₂ i₃ i
  obtain ⟨εB, hεB, eB⟩ := hB S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨εC, hεC, eC⟩ := hC S₁ V hS₁ hV i₁ i
  filter_upwards [e₀ _ (lt_min hεB hεC), eB, eC, h.last] with a
    ⟨T₁₂, hT₁₂, T', hT', s₁₂, s', j₂, j₃, ε₁, hε₁, e₁⟩ fB fC hL
  replace fB := fB T₁₂ hT₁₂ (s₁₂.mono (min_le_left _ _))
  replace fC := fC T' hT' (s'.mono (min_le_right _ _))
  have hX : corner ((B a).glued T₁₂ (together S₁ S₂)) = T₁₂ := Pieces.corner_glued
  generalize (B a).glued T₁₂ (together S₁ S₂) = X at *
  subst hX
  obtain ⟨εA, hεA, eA⟩ := hA X S₃ hT₁₂ hS₃ j₂ i₃
  refine hL.multiplies_of_pair hσ₂₃ hσ₂ hσ₃ hS₂ hS₃ i₂ i₃ ⟨ε₀, hε₀, ?_⟩
  filter_upwards [e₁, eA, h.later.exists_isSplit hT₁₂ hS₃ (lt_min hε₁ hεA)] with b f₁ fA ⟨T, hT, sT⟩
    T₂₃ hT₂₃ s₂₃
  replace f₁ := f₁ T hT T₂₃ hT₂₃ (sT.mono (min_le_left _ _)) s₂₃
  rw [fC, fA T hT (sT.mono (min_le_right _ _)), fB] at f₁
  have h1 := neg_one_pow_mul (p₁ := p₁) (p₂ := p₂) (hL.modEq hS₂ hS₃ hV i₂ i₃ i)
  have k₁ := hσ₁.mul_self hS₁ i₁
  have k := hσ₂₃.mul_self hV i
  generalize σ₁ S₁ = s, σ₂ S₂ = t, σ₃ S₃ = u, σ₂₃ V = v at *
  generalize σ₂₃ ((D a b).glued T₂₃ (together S₂ S₃)) = w at *
  linear_combination -v * f₁ + χA * χB * χC * t * u * (s ^ 2 * v ^ 2 * h1 +
    (-1) ^ (p₂ * (p₃ + q₃)) * (v ^ 2 * k₁ + k)) - w * k

end IsTriple

end FurtherProofs.InstantonKnot
