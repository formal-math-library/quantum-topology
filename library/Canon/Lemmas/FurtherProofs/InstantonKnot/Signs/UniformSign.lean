/-
Relative signs of glued operators, uniformly for all operators which almost split.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts

/-!
# Relative signs of glued operators

As the places of the cuts move away, all operators which split up to a fixed error become invertible
with the further unknowns and equations of an invertible operator on the pieces, and their relative
signs are those on the pieces.  The same holds for operators which are glued from three pieces.

## Main definitions

* `FurtherProofs.InstantonKnot.AgreeNear l P S T`: two operators over the second half agree near
  the place where the manifold is cut.
* `FurtherProofs.InstantonKnot.IsExhaustingTwice l A B C D`: a manifold is cut at two places, and
  both move away.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.eventually_isFar`: further unknowns and equations live
  far from the cuts.
* `FurtherProofs.InstantonKnot.IsExhausting.exists_isInvertible_glued`: glued operators are
  invertible.
* `FurtherProofs.InstantonKnot.IsExhausting.exists_sign_glued_eq`: their relative signs.
* `FurtherProofs.InstantonKnot.IsExhaustingTwice.exists_sign_glued_eq`: operators which are glued
  from three pieces.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P : ∀ i, Pieces (E i) (F i) E' F'} {p q p' q' : ℕ}
  {S : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)} {S' : E' × (Fin p' → ℝ) →L[ℝ] F' × (Fin q' → ℝ)}

/-- Finitely many further unknowns and equations live far from the cuts in the end. -/
theorem IsExhausting.eventually_isFar (hP : IsExhausting l P)
    (S : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, (P i).IsFar S δ := by
  filter_upwards [hP.eventually_norm_cutF_le (K := .fst ℝ F' (Fin q → ℝ) ∘L S ∘L .inr ℝ E' _)
    (mem_approximable_of_finiteDimensional _ (.inl inferInstance)) hδ,
    hP.eventually_norm_cut_le (K := .snd ℝ F' (Fin q → ℝ) ∘L S ∘L .inl ℝ E' _)
      (mem_approximable_of_finiteDimensional _ (.inr inferInstance)) hδ] with i h1 h2
  exact ⟨h1, h2⟩

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]

/-- **Glued operators are invertible.** -/
theorem IsExhausting.exists_isInvertible_glued (hP : IsExhausting l P) (hS : S.IsInvertible) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ T, (P i).IsSplit T (corner S) ε → ((P i).glued T S).IsInvertible := by
  obtain ⟨c, hc⟩ := exists_isInvertibleBy hS
  obtain ⟨k, hk1, hck, hk⟩ := hP.exists_one_le c
  have hε : 0 < 1 / (4 * k ^ 2) := by positivity
  refine ⟨_, hε, ?_⟩
  filter_upwards [hk, hP.eventually_isFar S hε] with i hi hf T hT
  have h1 := hT.glued hf.norm_cutF_le hf.norm_cut_le hε.le hε.le
  exact (h1.isInvertibleBy (hi.extend hk1) (hc.mono hck) hk1 (by positivity)
    (by field_simp; norm_num)).isInvertible

/-- **Relative signs of glued operators** are those on the pieces. -/
theorem IsExhausting.exists_sign_glued_eq [CompleteSpace E'] [CompleteSpace F']
    (hP : IsExhausting l P) (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : corner S' - corner S ∈ approximable E' F') :
    ∃ ε > 0, ∀ᶠ i in l, ∀ T T', (P i).IsSplit T (corner S) ε → (P i).IsSplit T' (corner S') ε →
      T' - T ∈ approximable (E i) (F i) →
        sign ((P i).glued T S) ((P i).glued T' S') = sign S S' := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hP.exists_isInvertible_glued hS
  obtain ⟨ε₂, hε₂, h₂⟩ := hP.exists_isInvertible_glued hS'
  obtain ⟨c, hc⟩ := exists_isInvertibleBy hS
  obtain ⟨c', hc'⟩ := exists_isInvertibleBy hS'
  have hK := padded_sub_padded_mem hS hS' h
  obtain ⟨k, hk1, hck, hk⟩ := hP.exists_one_le (max c (max c' ‖padded S' - padded S‖))
  have hc1 := (hc.mono ((le_max_left _ _).trans hck)).padded hk1
  have hc2 := (hc'.mono ((le_max_left _ _).trans ((le_max_right _ _).trans hck))).padded hk1
  have hc3 := (le_max_right _ _).trans ((le_max_right _ _).trans hck)
  have hε : 0 < 1 / (200 * k ^ 12) := by positivity
  have hε' : 2 * (1 / (200 * k ^ 12)) = 1 / (100 * k ^ 12) := by field_simp; norm_num
  refine ⟨min (min ε₁ ε₂) (1 / (200 * k ^ 12)), lt_min (lt_min hε₁ hε₂) hε, ?_⟩
  filter_upwards [hk, h₁, h₂, hP.eventually_isFar S hε, hP.eventually_isFar S' hε,
    (hP.extend (U := Tail) (W := Tail)).eventually_norm_cut_le hK
      (by positivity : 0 < 1 / (100 * k ^ 12))] with i hi g g' f f' hl T T' hT hT' hTT'
  have e {m n : ℕ} {R : E' × (Fin m → ℝ) →L[ℝ] F' × (Fin n → ℝ)} {A : E i →L[ℝ] F i}
      (h : (P i).IsSplit A (corner R) (min (min ε₁ ε₂) (1 / (200 * k ^ 12))))
      (hf : (P i).IsFar R (1 / (200 * k ^ 12))) :
      ((P i).extend Tail Tail).IsSplit (padded ((P i).glued A R)) (padded R)
        (1 / (100 * k ^ 12)) := by
    have hf' := hf.padded hε.le
    rw [Pieces.padded_glued, ← hε', two_mul]
    exact Pieces.IsSplit.glued (by
      rw [corner_padded]
      exact h.mono (min_le_right _ _)) hf'.norm_cutF_le hf'.norm_cut_le hε.le hε.le
  refine Pieces.relSign_eq (e hT f) (e hT' f') (hi.extend hk1) hc1.isInvertible hc2.isInvertible hk1
    hc1.norm_inverse_le hc2.norm_inverse_le (padded_sub_padded_mem
      (g T (hT.mono ((min_le_left _ _).trans (min_le_left _ _))))
      (g' T' (hT'.mono ((min_le_left _ _).trans (min_le_right _ _)))) ?_) hK
    (ContinuousLinearMap.le_of_opNorm_le _ hc3) hl (by positivity) (by field_simp; norm_num)
  rwa [Pieces.corner_glued, Pieces.corner_glued]

section TwoCuts

variable {ι : Type*} {l : Filter ι} {E F E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂] [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂]
  [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃] [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- The operators `S` and `T` over the second half agree near the place of the cut. -/
def AgreeNear (l : Filter ι) (P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)) (S T : E₂ →L[ℝ] F₂) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∀ v, ‖S ((P i).mixing v) - T ((P i).mixing v)‖ ≤ ε * ‖v‖

theorem AgreeNear.trans {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {R S T : E₂ →L[ℝ] F₂}
    (h : AgreeNear l P R S) (h' : AgreeNear l P S T) : AgreeNear l P R T := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i h1 h2 v
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h1 v) (h2 v)).trans_eq
    (by ring))

/-- Limits of operators of finite rank do not see the place of the cut. -/
theorem IsExhausting.agreeNear {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} (hP : IsExhausting l P)
    {S T : E₂ →L[ℝ] F₂} (h : S - T ∈ approximable E₂ F₂) : AgreeNear l P S T := fun ε hε => by
  filter_upwards [hP.eventually_norm_cut_le (mem_approximable_comp h (.snd ℝ E₁ E₂)) hε] with i hi v
  convert hi v using 2
  simp only [Pieces.mixing, map_sub, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd']
  abel

variable {A : ι → Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)} {B : ι → Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)}
  {C : ι → Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)} {D : ι → ι → Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)}
  {p₁ q₁ p₂ q₂ p₃ q₃ p q : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}
  {S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)}
  {V : E₂₃ × (Fin p → ℝ) →L[ℝ] F₂₃ × (Fin q → ℝ)} {L : E₂₃ →L[ℝ] F₂₃} {L₂ : E₂ →L[ℝ] F₂}
  {L₃ : E₃ →L[ℝ] F₃}

/-- The manifold is cut at an early place `a` and at a later place `b`: the places of all cuts move
away, first the later ones. -/
structure IsExhaustingTwice (l : Filter ι) (A : ι → Pieces E F (E₁₂ × E₃) (F₁₂ × F₃))
    (B : ι → Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)) (C : ι → Pieces E F (E₁ × E₂₃) (F₁ × F₂₃))
    (D : ι → ι → Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)) : Prop where
  later : IsExhausting l A
  first : IsExhausting l B
  earlier : IsExhausting l C
  last : ∀ᶠ a in l, IsExhausting l (D a)
  exists_isBoundedBy : ∃ c, ∀ᶠ a in l, ∀ᶠ b in l, (D a b).IsBoundedBy c
  eventually_isTwoCuts : ∀ᶠ a in l, ∀ᶠ b in l, Pieces.IsTwoCuts (A b) (B a) (C a) (D a b)

/-- **The sign of operators which are glued from three pieces**, relative to operators which are
glued from the first piece and a fixed operator over the rest. -/
theorem IsExhaustingTwice.exists_sign_glued_eq [CompleteSpace E] [CompleteSpace F]
    [CompleteSpace E₁₂] [CompleteSpace F₁₂] [CompleteSpace E₁] [CompleteSpace E₂₃]
    [CompleteSpace F₂₃] (h : IsExhaustingTwice l A B C D) (i₁ : S₁.IsInvertible)
    (i₂ : S₂.IsInvertible) (i₃ : S₃.IsInvertible) (i : V.IsInvertible)
    (hL : ∀ ε > 0, ∀ᶠ a in l, ∀ᶠ b in l, (D a b).IsSplit L (L₂.prodMap L₃) ε)
    (hV : AgreeNear l C (corner V) L) (hS₂ : AgreeNear l B (corner S₂) L₂) :
    ∃ ε > 0, ∀ᶠ a in l, ∀ T₁₂ T', (B a).IsSplit T₁₂ ((corner S₁).prodMap (corner S₂)) ε →
      (C a).IsSplit T' ((corner S₁).prodMap (corner V)) ε → ∀ᶠ b in l, ∀ T T₂₃,
        (A b).IsSplit T (T₁₂.prodMap (corner S₃)) ε →
        (D a b).IsSplit T₂₃ ((corner S₂).prodMap (corner S₃)) ε → T - T' ∈ approximable E F →
        T₂₃ - corner V ∈ approximable E₂₃ F₂₃ →
          ((D a b).glued T₂₃ (together S₂ S₃)).IsInvertible ∧
            sign ((C a).glued T' (together S₁ V))
              ((A b).glued T (together ((B a).glued T₁₂ (together S₁ S₂)) S₃)) =
                sign V ((D a b).glued T₂₃ (together S₂ S₃)) := by
  obtain ⟨c₁, hc₁⟩ := exists_isInvertibleBy i₁
  obtain ⟨c₂, hc₂⟩ := exists_isInvertibleBy i₂
  obtain ⟨c₃, hc₃⟩ := exists_isInvertibleBy i₃
  obtain ⟨c₄, hc₄⟩ := exists_isInvertibleBy i
  obtain ⟨c₅, hc₅⟩ := h.exists_isBoundedBy
  obtain ⟨c₆, hc₆⟩ := h.first.exists_isBoundedBy
  obtain ⟨c₇, hc₇⟩ := h.earlier.exists_isBoundedBy
  obtain ⟨c, hc1, hmax, hc⟩ :=
    h.later.exists_one_le (max (max c₁ c₂) (max (max c₃ c₄) (max c₅ (max c₆ c₇))))
  simp only [max_le_iff] at hmax
  obtain ⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩, m₅, m₆, m₇⟩ := hmax
  have hε : 0 < 1 / (10 ^ 10 * c ^ 39) := by positivity
  refine ⟨_, hε, ?_⟩
  filter_upwards [hc₅, hc₆, hc₇, h.eventually_isTwoCuts, h.last,
    h.first.eventually_isFar (together S₁ S₂) hε, h.earlier.eventually_isFar (together S₁ V) hε,
    hL _ hε, hV _ hε, hS₂ _ hε] with a bD bB bC cut hD f₁₂ f hLa hVa hS₂a T₁₂ T' s₁₂ s'
  filter_upwards [hc, bD, cut, hLa, hD.eventually_isFar (together S₂ S₃) hε,
    h.later.eventually_isFar (together ((B a).glued T₁₂ (together S₁ S₂)) S₃) hε] with b bA bD' cut'
    hLb f₂₃ f₃ T T₂₃ sT s₂₃ hT hT₂₃
  refine ⟨(s₂₃.isInvertibleBy_together f₂₃ (bD'.mono m₅) (hc₂.mono m₂) (hc₃.mono m₃) hc1 hε.le
    (by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith [pow_le_pow_right₀ hc1 (show 2 ≤ 39 by norm_num), pow_nonneg (zero_le_one.trans hc1)
        39])).isInvertible, ?_⟩
  exact cut'.sign_glued bA (bB.mono m₆) (bC.mono m₇) (bD'.mono m₅) hc1 hε.le
    (by field_simp; norm_num) s₁₂ sT s₂₃ s' f₃ f₁₂ f f₂₃ hLb hVa hS₂a (hc₁.mono m₁) (hc₂.mono m₂)
    (hc₃.mono m₃) (hc₄.mono m₄) hT hT₂₃

end TwoCuts

end FurtherProofs.InstantonKnot
