/-
Signs for all operators which are comparable with those of a class.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNecks

/-!
# Classes with all comparable operators

A class of comparable operators becomes larger if we add all operators which differ from one of its
own by a limit of operators of finite rank.  The larger class has the same signs, and if the
operators of a class are glued from those of two others, the same is true of the larger classes.

## Main definition

* `FurtherProofs.InstantonKnot.hull 𝒟`: the operators which are comparable with one in `𝒟`.

## Main results

* `FurtherProofs.InstantonKnot.Orients.exists_hull`: the signs of a class give signs of its hull.
* `FurtherProofs.InstantonKnot.IsGlueing.hull`: operators of the hulls can be glued.
* `FurtherProofs.InstantonKnot.IsGlueing.multiplies_hull`: **signs which multiply do so on the
  hulls**.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {𝒟 : Set (E →L[ℝ] F)} {σ σ' : BorderFunction E F}

/-- The operators which differ from an operator in `𝒟` by a limit of operators of finite rank. -/
def hull (𝒟 : Set (E →L[ℝ] F)) : Set (E →L[ℝ] F) := {T | ∃ T₀ ∈ 𝒟, T - T₀ ∈ approximable E F}

theorem subset_hull (𝒟 : Set (E →L[ℝ] F)) : 𝒟 ⊆ hull 𝒟 := fun T hT =>
  ⟨T, hT, self_mem_comparable T⟩

protected theorem IsOperatorClass.hull (h : IsOperatorClass 𝒟) : IsOperatorClass (hull 𝒟) where
  sub_mem := by
    rintro T T' ⟨T₀, h₀, hT⟩ ⟨T₁, h₁, hT'⟩
    have h1 := _root_.sub_mem (add_mem hT' (h.sub_mem h₀ h₁)) hT
    rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at h1
  exists_isInvertible := by
    obtain ⟨p, q, S, hS, i⟩ := h.exists_isInvertible
    exact ⟨p, q, S, subset_hull 𝒟 hS, i⟩

variable [CompleteSpace E] [CompleteSpace F]

/-- **The signs of a class** give signs of its hull. -/
theorem Orients.exists_hull (hσ : Orients 𝒟 σ) (h : IsOperatorClass 𝒟) :
    ∃ σ', Orients (hull 𝒟) σ' ∧ IsMultiple 1 𝒟 σ σ' := by
  obtain ⟨p, q, S, hS, i⟩ := h.exists_isInvertible
  obtain ⟨σ', hσ', h1⟩ := h.hull.exists_orients (subset_hull 𝒟 hS) i (hσ.mul_self hS i)
  refine ⟨σ', hσ', fun m n S' hS' i' => ?_⟩
  rw [hσ'.eq_mul_sign (subset_hull 𝒟 hS) (subset_hull 𝒟 hS') i i', h1,
    hσ.eq_mul_sign hS hS' i i', one_mul]

namespace IsGlueing

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {ι : Type*} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₁ σ₁' : BorderFunction E₁ F₁}
  {σ₂ σ₂' : BorderFunction E₂ F₂} {χ : ℤ}

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Operators of the hulls can be glued** if those of the classes can. -/
protected theorem hull (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) :
    IsGlueing l P (hull 𝒟) (hull 𝒟₁) (hull 𝒟₂) where
  isExhausting := h.isExhausting
  whole := h.whole.hull
  first := h.first.hull
  second := h.second.hull
  exists_isSplit := by
    rintro T₁ T₂ ε ⟨A₁, hA₁, h₁⟩ ⟨A₂, hA₂, h₂⟩ hε
    have hC := prodMap_mem_approximable h₁ h₂
    filter_upwards [h.exists_isSplit hA₁ hA₂ (half_pos hε),
      h.isExhausting.isSplitting_of_mem_approximable hC _ (half_pos hε)] with i ⟨T, hT, h3⟩ h4
    have h5 := h3.add h4
    rw [add_halves] at h5
    refine ⟨_, ⟨T, hT, ?_⟩, by convert h5 using 1; ext <;> simp⟩
    rw [add_sub_cancel_left]
    exact comp_mem_approximable _ (mem_approximable_comp hC _)

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- **Signs which multiply do so on the hulls.** -/
theorem multiplies_hull (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hσ : Orients (hull 𝒟) σ') (hσ₁ : Orients (hull 𝒟₁) σ₁') (hσ₂ : Orients (hull 𝒟₂) σ₂')
    (e : IsMultiple 1 𝒟 σ σ') (e₁ : IsMultiple 1 𝒟₁ σ₁ σ₁') (e₂ : IsMultiple 1 𝒟₂ σ₂ σ₂') :
    Multiplies l P χ (hull 𝒟) σ' (hull 𝒟₁) σ₁' (hull 𝒟₂) σ₂' := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  have iS := isInvertible_together i₁ i₂
  refine h.hull.multiplies_of_pair hσ hσ₁ hσ₂ (subset_hull 𝒟₁ hS₁) (subset_hull 𝒟₂ hS₂) i₁ i₂ ?_
  obtain ⟨ε₀, hε₀, e₀⟩ := h.multiplies_of_isMultiple hχ e e₁ e₂ (one_mul 1) (one_mul 1) S₁ S₂ hS₁
    hS₂ i₁ i₂
  obtain ⟨ε₁, hε₁, e₁⟩ := h.isExhausting.exists_sign_glued_eq iS iS (by
    rw [sub_self]
    exact zero_mem _)
  obtain ⟨ε₂, hε₂, e₂⟩ := h.isExhausting.exists_isInvertible_glued iS
  simp only [corner_together] at e₁ e₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [e₀, e₁, e₂, h.exists_isSplit hS₁ hS₂ (lt_min hε₀ (lt_min hε₁ hε₂))] with i f₀ f₁
    f₂ ⟨T₀, hT₀, s₀⟩ T hT s
  have k₁ := s₀.mono (min_le_right _ _)
  have h1 := f₀ T₀ hT₀ (s₀.mono (min_le_left _ _))
  simp only [one_mul] at h1
  rw [hσ.eq_mul_sign (S := (P i).glued T₀ (together S₁ S₂))
    (by rw [Pieces.corner_glued]; exact subset_hull 𝒟 hT₀) (by rwa [Pieces.corner_glued])
    (f₂ T₀ (k₁.mono (min_le_right _ _))) (f₂ T (s.mono (min_le_right _ _))), h1,
    f₁ T₀ T (k₁.mono (min_le_left _ _)) (s.mono (min_le_left _ _))
      (h.whole.hull.sub_mem (subset_hull 𝒟 hT₀) hT), sign_self, mul_one]

end IsGlueing

end FurtherProofs.InstantonKnot
