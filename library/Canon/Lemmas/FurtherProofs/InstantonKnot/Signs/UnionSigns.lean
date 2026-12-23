/-
Signs of operators which are glued over manifolds that change.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Sums

/-!
# Signs over manifolds which change

Two manifolds are joined along longer and longer necks.  The signs of operators over the unions are
products of signs over the halves, up to a sign which depends on the union.

## Main definitions

* `FurtherProofs.InstantonKnot.IsGlueingAlong`: operators are glued over manifolds which change.
* `FurtherProofs.InstantonKnot.MultipliesAlong`: their signs multiply.

## Main results

* `FurtherProofs.InstantonKnot.IsGlueingAlong.exists_multipliesAlong`: the signs multiply up to
  signs which only depend on the manifolds.
* `FurtherProofs.InstantonKnot.MultipliesAlong.swap`: the order of the halves.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

/-- Operators in `𝒟 i` over manifolds which change are glued from operators in `𝒟₁` and `𝒟₂`. -/
structure IsGlueingAlong (l : Filter ι) (P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂))
    (𝒟 : ∀ i, Set (E i →L[ℝ] F i)) (𝒟₁ : Set (E₁ →L[ℝ] F₁)) (𝒟₂ : Set (E₂ →L[ℝ] F₂)) : Prop where
  isExhausting : IsExhausting l P
  whole (i : ι) : IsOperatorClass (𝒟 i)
  first : IsOperatorClass 𝒟₁
  second : IsOperatorClass 𝒟₂
  exists_isSplit {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} {ε : ℝ} : T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → 0 < ε →
    ∀ᶠ i in l, ∃ T ∈ 𝒟 i, (P i).IsSplit T (T₁.prodMap T₂) ε

/-- The signs `σ i` of operators which are glued over manifolds that change are products of the
signs `σ₁` and `σ₂` over the halves, up to the order of the further unknowns and equations and up to
the signs `χ i`. -/
structure MultipliesAlong (l : Filter ι) (P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂))
    (χ : ι → ℤ) (𝒟 : ∀ i, Set (E i →L[ℝ] F i)) (σ : ∀ i, BorderFunction (E i) (F i))
    (𝒟₁ : Set (E₁ →L[ℝ] F₁)) (σ₁ : BorderFunction E₁ F₁) (𝒟₂ : Set (E₂ →L[ℝ] F₂))
    (σ₂ : BorderFunction E₂ F₂) : Prop extends IsGlueingAlong l P 𝒟 𝒟₁ 𝒟₂ where
  orients (i : ι) : Orients (𝒟 i) (σ i)
  orients_first : Orients 𝒟₁ σ₁
  orients_second : Orients 𝒟₂ σ₂
  exists_eq ⦃p₁ q₁ p₂ q₂ : ℕ⦄ {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} : corner S₁ ∈ 𝒟₁ → corner S₂ ∈ 𝒟₂ →
      S₁.IsInvertible → S₂.IsInvertible → ∃ ε > 0, ∀ᶠ i in l, ∀ T ∈ 𝒟 i,
        (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε → σ i ((P i).glued T (together S₁ S₂)) =
          (-1) ^ (p₁ * (p₂ + q₂)) * (χ i * (σ₁ S₁ * σ₂ S₂))

variable {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → ℤ}
  {𝒟 : ∀ i, Set (E i →L[ℝ] F i)} {σ : ∀ i, BorderFunction (E i) (F i)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {σ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ : BorderFunction E₂ F₂}

theorem MultipliesAlong.hasGluedSigns (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (h₁ : corner S₁ ∈ 𝒟₁) (h₂ : corner S₂ ∈ 𝒟₂)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) :
    HasGluedSigns l P 𝒟 σ S₁ S₂ fun i => (-1) ^ (p₁ * (p₂ + q₂)) * (χ i * (σ₁ S₁ * σ₂ S₂)) :=
  ⟨h.exists_eq h₁ h₂ i₁ i₂, h.exists_isSplit h₁ h₂⟩

/-- A fixed manifold. -/
theorem IsGlueing.multipliesAlong {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ : ℤ}
    {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hσ : Orients 𝒟 σ)
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) :
    MultipliesAlong l P (fun _ => χ) (fun _ => 𝒟) (fun _ => σ) 𝒟₁ σ₁ 𝒟₂ σ₂ where
  __ := h
  whole _ := h.whole
  orients _ := hσ
  orients_first := hσ₁
  orients_second := hσ₂
  exists_eq _ _ _ _ _ _ h₁ h₂ i₁ i₂ := hχ _ _ h₁ h₂ i₁ i₂

theorem MultipliesAlong.congr {χ' : ι → ℤ} (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hχ : χ =ᶠ[l] χ') : MultipliesAlong l P χ' 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ where
  __ := h
  exists_eq _ _ _ _ _ _ h₁ h₂ i₁ i₂ := by
    obtain ⟨ε, hε, h3⟩ := h.exists_eq h₁ h₂ i₁ i₂
    exact ⟨ε, hε, (h3.and hχ).mono fun i hi T hT hs => hi.2 ▸ hi.1 T hT hs⟩

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] [CompleteSpace E₁] [CompleteSpace F₁]
  [CompleteSpace E₂] [CompleteSpace F₂]

namespace IsGlueingAlong

/-- **One pair of operators is enough** to see that the signs multiply. -/
theorem multipliesAlong_of_pair (h : IsGlueingAlong l P 𝒟 𝒟₁ 𝒟₂)
    (hσ : ∀ i, Orients (𝒟 i) (σ i)) (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) {p₁ q₁ p₂ q₂ : ℕ}
    {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (hS₁ : corner S₁ ∈ 𝒟₁) (hS₂ : corner S₂ ∈ 𝒟₂)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hs : ∀ᶠ i in l, ∀ T ∈ 𝒟 i, (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε₀ →
      σ i ((P i).glued T (together S₁ S₂)) =
        (-1) ^ (p₁ * (p₂ + q₂)) * (χ i * (σ₁ S₁ * σ₂ S₂))) :
    MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  refine ⟨h, hσ, hσ₁, hσ₂, fun m₁ n₁ m₂ n₂ R₁ R₂ hR₁ hR₂ j₁ j₂ => ?_⟩
  have iS := isInvertible_together i₁ i₂
  have iR := isInvertible_together j₁ j₂
  have hRS : corner (E := E₁ × E₂) (F := F₁ × F₂) (together R₁ R₂) -
      corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) ∈
        approximable (E₁ × E₂) (F₁ × F₂) := by
    rw [corner_together, corner_together]
    exact prodMap_mem_approximable (h.first.sub_mem hS₁ hR₁) (h.second.sub_mem hS₂ hR₂)
  obtain ⟨ε₁, hε₁, e₁⟩ := h.isExhausting.exists_sign_glued_eq iS iR hRS
  obtain ⟨ε₂, hε₂, e₂⟩ := h.isExhausting.exists_isInvertible_glued iS
  obtain ⟨ε₃, hε₃, e₃⟩ := h.isExhausting.exists_isInvertible_glued iR
  simp only [corner_together] at e₁ e₂ e₃
  refine ⟨min ε₁ ε₃, lt_min hε₁ hε₃, ?_⟩
  filter_upwards [hs, e₁, e₂, e₃, h.exists_isSplit hS₁ hS₂ (lt_min hε₀ (lt_min hε₁ hε₂))] with i f₀
    f₁ f₂ f₃ ⟨T₀, hT₀, s₀⟩ T hT s
  have k₀ := s₀.mono (min_le_left _ _)
  have k₁ := s₀.mono ((min_le_right _ _).trans (min_le_left _ _))
  have k₂ := s₀.mono ((min_le_right _ _).trans (min_le_right _ _))
  have hpar := h.second.modEq hS₂ hR₂ i₂ j₂
  rw [(hσ i).eq_mul_sign (S := (P i).glued T₀ (together S₁ S₂)) (by rwa [Pieces.corner_glued])
    (by rwa [Pieces.corner_glued]) (f₂ T₀ k₂) (f₃ T (s.mono (min_le_right _ _))), f₀ T₀ hT₀ k₀,
    f₁ T₀ T k₁ (s.mono (min_le_left _ _)) ((h.whole i).sub_mem hT₀ hT), sign_together i₁ j₁ i₂ j₂
      (h.first.sub_mem hS₁ hR₁) (h.second.sub_mem hS₂ hR₂), hσ₁.eq_mul_sign hS₁ hR₁ i₁ j₁,
    hσ₂.eq_mul_sign hS₂ hR₂ i₂ j₂]
  have h3 : (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) * (-1) ^ ((p₁ + m₁) * (p₂ + q₂)) =
      (-1) ^ (m₁ * (m₂ + n₂)) := by
    rw [← pow_add, show p₁ * (p₂ + q₂) + (p₁ + m₁) * (p₂ + q₂) =
      m₁ * (p₂ + q₂) + 2 * (p₁ * (p₂ + q₂)) by ring]
    exact neg_one_pow_congr ((Nat.add_mul_mod_self_left _ _ _).trans (hpar.mul_left m₁))
  linear_combination (χ i * σ₁ S₁ * σ₂ S₂ * sign S₁ R₁ * sign S₂ R₂) * h3

/-- **The signs multiply** up to signs which only depend on the manifolds. -/
theorem exists_multipliesAlong (h : IsGlueingAlong l P 𝒟 𝒟₁ 𝒟₂) (hσ : ∀ i, Orients (𝒟 i) (σ i))
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) :
    ∃ χ : ι → ℤ, (∀ i, χ i * χ i = 1) ∧ MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  have iS := isInvertible_together i₁ i₂
  obtain ⟨δ₁, hδ₁, f₁⟩ := h.isExhausting.exists_sign_glued_eq iS iS
    (by simp only [sub_self, zero_mem])
  obtain ⟨δ₂, hδ₂, f₂⟩ := h.isExhausting.exists_isInvertible_glued iS
  rw [corner_together] at f₁ f₂
  let Q (i : ι) (T : E i →L[ℝ] F i) : Prop := T ∈ 𝒟 i ∧
    (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) (min δ₁ δ₂) ∧
      ((P i).glued T (together S₁ S₂)).IsInvertible
  have h1 (i : ι) : ∃ s : ℤ, s * s = 1 ∧
      ((∃ T, Q i T) → ∃ T, Q i T ∧ σ i ((P i).glued T (together S₁ S₂)) = s) := by
    by_cases h2 : ∃ T, Q i T
    · obtain ⟨T, hT⟩ := h2
      exact ⟨_, (hσ i).mul_self (by rw [Pieces.corner_glued]; exact hT.1) hT.2.2,
        fun _ => ⟨T, hT, rfl⟩⟩
    · exact ⟨1, one_mul 1, fun h3 => (h2 h3).elim⟩
  choose s hs hs' using h1
  have e₁ := hσ₁.mul_self hS₁ i₁
  have e₂ := hσ₂.mul_self hS₂ i₂
  have e₃ := neg_one_pow_mul_self (p₁ * (p₂ + q₂))
  refine ⟨fun i => (-1) ^ (p₁ * (p₂ + q₂)) * s i * (σ₁ S₁ * σ₂ S₂), fun i => ?_,
    h.multipliesAlong_of_pair hσ hσ₁ hσ₂ hS₁ hS₂ i₁ i₂ (lt_min hδ₁ hδ₂) ?_⟩
  · linear_combination (s i * s i * (σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * e₃ +
      ((σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * hs i + (σ₂ S₂ * σ₂ S₂) * e₁ + e₂
  · filter_upwards [f₁, f₂] with i g₁ g₂ T hT k
    have j := g₂ T (k.mono (min_le_right _ _))
    obtain ⟨T₀, ⟨hT₀, k₀, j₀⟩, e⟩ := hs' i ⟨T, hT, k, j⟩
    rw [(hσ i).eq_mul_sign (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) j₀ j, e,
      g₁ T₀ T (k₀.mono (min_le_left _ _)) (k.mono (min_le_left _ _)) ((h.whole i).sub_mem hT₀ hT),
      sign_self]
    linear_combination -(s i * (σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * e₃ -
      (s i * (σ₂ S₂ * σ₂ S₂)) * e₁ - s i * e₂

end IsGlueingAlong

namespace MultipliesAlong

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
/-- In the end there are glued operators, and their signs are known. -/
theorem eventually_exists (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) {p₁ q₁ p₂ q₂ : ℕ}
    {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (h₁ : corner S₁ ∈ 𝒟₁) (h₂ : corner S₂ ∈ 𝒟₂)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (P i).IsFar (together S₁ S₂) ε ∧ ∃ T ∈ 𝒟 i,
      (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε ∧
        ((P i).glued T (together S₁ S₂)).IsInvertible ∧ σ i ((P i).glued T (together S₁ S₂)) =
          (-1) ^ (p₁ * (p₂ + q₂)) * (χ i * (σ₁ S₁ * σ₂ S₂)) := by
  obtain ⟨δ, hδ, f⟩ := h.exists_eq h₁ h₂ i₁ i₂
  obtain ⟨δ', hδ', f'⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  rw [corner_together] at f'
  filter_upwards [f, f', h.isExhausting.eventually_isFar (together S₁ S₂) hε,
    h.exists_isSplit h₁ h₂ (lt_min hε (lt_min hδ hδ'))] with i g g' k ⟨T, hT, s⟩
  exact ⟨k, T, hT, s.mono (min_le_left _ _), g' T (s.mono ((min_le_right _ _).trans
    (min_le_right _ _))), g T hT (s.mono ((min_le_right _ _).trans (min_le_left _ _)))⟩

/-- **The halves in the other order.** -/
theorem swap (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) {e₁ e₂ : ZMod 2} (h₁ : HasParity 𝒟₁ e₁)
    (h₂ : HasParity 𝒟₂ e₂) : MultipliesAlong l (fun i => (P i).swap)
      (fun i => (-1) ^ (e₁ * e₂).val * χ i) 𝒟 σ 𝒟₂ σ₂ 𝒟₁ σ₁ where
  isExhausting := h.isExhausting.swap
  whole := h.whole
  first := h.second
  second := h.first
  exists_isSplit hT₂ hT₁ hε :=
    (h.exists_isSplit hT₁ hT₂ hε).mono fun _ ⟨T, hT, hs⟩ => ⟨T, hT, hs.swap⟩
  orients := h.orients
  orients_first := h.orients_second
  orients_second := h.orients_first
  exists_eq p₂ q₂ p₁ q₁ S₂ S₁ hS₂ hS₁ i₂ i₁ := by
    have iS := isInvertible_together i₁ i₂
    have iR := isInvertible_swapped i₁ i₂
    obtain ⟨ε₁, hε₁, f₁⟩ := h.exists_eq hS₁ hS₂ i₁ i₂
    obtain ⟨ε₂, hε₂, f₂⟩ := h.isExhausting.exists_sign_glued_eq iR iS
      (by simp only [corner_together, corner_swapped, sub_self, zero_mem])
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
    rw [Pieces.glued_swap, (h.orients i).eq_mul_sign (S := (P i).glued T (together S₁ S₂))
      (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) (g₄ T k₄) (g₃ T k₃), g₁ T hT k₁,
      sign_comm (g₄ T k₄) (g₃ T k₃), g₂ T T k₂ k₂, sign_swapped_together i₁ i₂, ← h₁ hS₁ i₁,
      ← h₂ hS₂ i₂, ← Nat.cast_mul, neg_one_pow_val]
    · have h3 : (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) * (-1) ^ (p₁ * p₂ + q₁ * q₂) =
          (-1) ^ (p₂ * (p₁ + q₁)) * (-1) ^ ((p₁ + q₁) * (p₂ + q₂)) := by
        rw [← pow_add, ← pow_add, show p₂ * (p₁ + q₁) + (p₁ + q₁) * (p₂ + q₂) =
          p₁ * (p₂ + q₂) + (p₁ * p₂ + q₁ * q₂) + 2 * (p₂ * q₁) by ring]
        exact neg_one_pow_congr (Nat.add_mul_mod_self_left _ _ _).symm
      linear_combination (χ i * σ₁ S₁ * σ₂ S₂) * h3
    · simp only [sub_self, zero_mem]
    · simp only [Pieces.corner_glued, sub_self, zero_mem]

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
/-- The signs `χ i` are unique in the end. -/
theorem eventuallyEq {χ' : ι → ℤ} (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (h' : MultipliesAlong l P χ' 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) : χ =ᶠ[l] χ' := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  obtain ⟨ε, hε, f⟩ := h'.exists_eq hS₁ hS₂ i₁ i₂
  have h₁ := left_ne_zero_of_mul_eq_one (h.orients_first.mul_self hS₁ i₁)
  have h₂ := left_ne_zero_of_mul_eq_one (h.orients_second.mul_self hS₂ i₂)
  filter_upwards [f, h.eventually_exists hS₁ hS₂ i₁ i₂ hε] with i g ⟨_, T, hT, s, _, e⟩
  exact mul_right_cancel₀ (mul_ne_zero h₁ h₂) (mul_left_cancel₀ (pow_ne_zero _ (by norm_num))
    (e.symm.trans (g T hT s)))

end MultipliesAlong

end FurtherProofs.InstantonKnot
