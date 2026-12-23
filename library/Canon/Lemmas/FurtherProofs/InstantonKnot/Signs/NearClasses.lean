/-
Signs of classes of operators which are near to each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# Signs of near classes of operators

Let the operators of a class be glued in two ways, each time from two pieces, and let those of
another class be glued in the same two ways from near pieces.  Then the relative sign of the glued
operators is the same in both classes.  No path of classes from one to the other is needed.

## Main definition

* `FurtherProofs.InstantonKnot.HasGluedRelSign`: the relative sign of operators which are glued in
  two ways.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.exists_isInvertible_glued_near`: operators which are
  glued from near pieces are invertible.
* `FurtherProofs.InstantonKnot.IsExhausting.exists_glued_rel_sign_eq`: **relative signs in near
  classes** agree.
* `FurtherProofs.InstantonKnot.IsGlueing.hasGluedRelSign`: relative signs are read from signs.
-/

open Filter Topology
open private isSplit_smul isSplit_zero from
  Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι} {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {P : ι → Pieces E F E' F'} {p q : ℕ} {S : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)}

/-- **Operators which are glued from near pieces** are invertible. -/
theorem IsExhausting.exists_isInvertible_glued_near (hP : IsExhausting l P) (hS : S.IsInvertible) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ S', ‖S' - S‖ ≤ ε → ∀ T, (P i).IsSplit T (corner S') ε →
      ((P i).glued T S').IsInvertible := by
  obtain ⟨c, hc⟩ := exists_isInvertibleBy hS
  obtain ⟨k, hk1, hck, hk⟩ := hP.exists_one_le c
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hε : 0 < 1 / (8 * k ^ 4) := by positivity
  refine ⟨_, hε, ?_⟩
  filter_upwards [hk, hP.eventually_isFar S hε] with i hi hf S' hS' T hT
  generalize he : 1 / (8 * k ^ 4) = ε at hε hf hS' hT
  have hb := hi.extend (U := Fin p → ℝ) (W := Fin q → ℝ) hk1
  have h1 : ‖corner S - corner S'‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x => ?_
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ ((norm_sub_rev _ _).trans_le hS') (x, 0)
    have h3 : ‖((x, 0) : E' × (Fin p → ℝ))‖ = ‖x‖ := by simp
    exact (norm_fst_le ((S - S') (x, 0))).trans (h3 ▸ h2)
  have h2 := hT.add (isSplit_zero hi hk0.le (corner S - corner S'))
  rw [add_zero, add_sub_cancel] at h2
  have h3 := h2.glued hf.norm_cutF_le hf.norm_cut_le (by positivity) hε.le
  have h4 (x : E × (Fin p → ℝ)) :
      ‖((P i).glued T S' - (P i).glued T S) x‖ ≤ k * (ε * ‖x‖) := by
    have h5 : ((P i).glued T S' - (P i).glued T S) x =
        ((P i).glueF ((S' - S) (0, x.2)).1, ((S' - S) ((P i).cut x.1, x.2)).2) := by
      refine Prod.ext ?_ rfl
      change T x.1 + (P i).glueF (S' (0, x.2)).1 - (T x.1 + (P i).glueF (S (0, x.2)).1) =
        (P i).glueF ((S' (0, x.2)).1 - (S (0, x.2)).1)
      rw [map_sub, add_sub_add_left_eq_sub]
    have h6 : ‖((0, x.2) : E' × (Fin p → ℝ))‖ ≤ ‖x‖ := by simpa using norm_snd_le x
    have h7 := ContinuousLinearMap.le_of_opNorm_le _ hS'
    rw [h5]
    refine max_le ((hi.norm_glueF _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans
      ((h7 _).trans (mul_le_mul_of_nonneg_left h6 hε.le))) hk0.le))
        ((norm_snd_le ((S' - S) ((P i).cut x.1, x.2))).trans ((h7 _).trans ?_))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb.norm_cut x) hε.le
  have h5 : ((P i).extend (Fin p → ℝ) (Fin q → ℝ)).IsSplit
      ((P i).glued T S' - (P i).glued T S) 0 (k * (k * ε)) := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [zero_apply, zero_sub, norm_neg, mul_assoc, mul_assoc]
      exact (hb.norm_cutF _).trans (mul_le_mul_of_nonneg_left (h4 x) hk0.le)
    · rw [zero_apply, map_zero, sub_zero, mul_assoc, mul_assoc, mul_left_comm k ε]
      exact (h4 _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb.norm_glue x)
        hε.le) hk0.le)
  have h6 := h3.add h5
  rw [add_sub_cancel, add_zero] at h6
  refine (h6.isInvertibleBy hb (hc.mono hck) hk1 (by positivity) ?_).isInvertible
  have h7 : k ^ 4 * ε = 1 / 8 := by
    rw [← he]
    field_simp
  have h8 := mul_le_mul_of_nonneg_left h1 hk0.le
  have h9 := mul_le_mul_of_nonneg_right hk1 hε.le
  have h10 := mul_le_mul_of_nonneg_right hk1 (mul_nonneg hk0.le hε.le)
  have h11 : ε + k * ‖corner S - corner S'‖ + ε + k * (k * ε) ≤ 4 * (k * (k * ε)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h11 (by positivity : 0 ≤ 2 * k ^ 2)]

/-- Operators between two operators which are glued from near pieces are glued from near pieces,
too. -/
private theorem exists_isInvertible_segment (hP : IsExhausting l P) (hS : S.IsInvertible) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ S', ‖S' - S‖ ≤ ε → ∀ T T', (P i).IsSplit T (corner S) ε →
      (P i).IsSplit T' (corner S') ε →
        ∀ A ∈ segment ℝ ((P i).glued T S) ((P i).glued T' S'), A.IsInvertible := by
  obtain ⟨ε, hε, e⟩ := hP.exists_isInvertible_glued_near hS
  refine ⟨ε, hε, e.mono fun i hi S' hS' T T' hT hT' A hA => ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hA
  have h1 : a • (P i).glued T S + b • (P i).glued T' S' =
      (P i).glued (a • T + b • T') (a • S + b • S') := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ rfl
    change a • (T x.1 + (P i).glueF (S (0, x.2)).1) + b • (T' x.1 + (P i).glueF (S' (0, x.2)).1) =
      a • T x.1 + b • T' x.1 + (P i).glueF (a • (S (0, x.2)).1 + b • (S' (0, x.2)).1)
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm]
  have h2 := (isSplit_smul hT ha).add (isSplit_smul hT' hb)
  rw [← add_mul, hab, one_mul] at h2
  rw [h1]
  refine hi _ ?_ _ h2
  have h3 : a • S + b • S' - S = b • (S' - S) := by
    obtain rfl := eq_sub_of_add_eq hab
    module
  rw [h3, norm_smul, Real.norm_of_nonneg hb]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hS'

variable {E'' F'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F'']
  [NormedSpace ℝ F''] {Q : ι → Pieces E F E'' F''} {m n : ℕ}
  {R : E'' × (Fin m → ℝ) →L[ℝ] F'' × (Fin n → ℝ)}

/-- In the end operators in `𝒟` which are glued in two ways, from `S` and from `R`, have the
relative sign `c`. -/
def HasGluedRelSign (l : Filter ι) (P : ι → Pieces E F E' F') (Q : ι → Pieces E F E'' F'')
    (𝒟 : Set (E →L[ℝ] F)) (S : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ))
    (R : E'' × (Fin m → ℝ) →L[ℝ] F'' × (Fin n → ℝ)) (c : ℤ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∃ T ∈ 𝒟, ∃ U ∈ 𝒟, (P i).IsSplit T (corner S) ε ∧
    (Q i).IsSplit U (corner R) ε ∧ sign ((P i).glued T S) ((Q i).glued U R) = c

/-- **Relative signs in near classes** agree. -/
theorem IsExhausting.exists_glued_rel_sign_eq [l.NeBot] (hP : IsExhausting l P)
    (hQ : IsExhausting l Q) (hS : S.IsInvertible) (hR : R.IsInvertible) :
    ∃ ε > 0, ∀ ⦃S' R'⦄, ‖S' - S‖ ≤ ε → ‖R' - R‖ ≤ ε → ∀ ⦃𝒟 𝒟' c c'⦄, IsOperatorClass 𝒟 →
      IsOperatorClass 𝒟' → HasGluedRelSign l P Q 𝒟 S R c →
        HasGluedRelSign l P Q 𝒟' S' R' c' → c = c' := by
  obtain ⟨ε, hε, e⟩ := exists_isInvertible_segment hP hS
  obtain ⟨δ, hδ, d⟩ := exists_isInvertible_segment hQ hR
  have h1 := min_le_left ε δ
  have h2 := min_le_right ε δ
  refine ⟨min ε δ, lt_min hε hδ, fun S' R' hS' hR' 𝒟 𝒟' c c' h𝒟 h𝒟' h h' => ?_⟩
  obtain ⟨i, e, d, ⟨T, hT, U, hU, sT, sU, rfl⟩, T', hT', U', hU', sT', sU', rfl⟩ :=
    (e.and (d.and ((h _ (lt_min hε hδ)).and (h' _ (lt_min hε hδ))))).exists
  refine sign_eq_of_segment (e S' (hS'.trans h1) T T' (sT.mono h1) (sT'.mono h1))
    (d R' (hR'.trans h2) U U' (sU.mono h2) (sU'.mono h2)) ?_ ?_
  · rw [Pieces.corner_glued, Pieces.corner_glued]
    exact h𝒟.sub_mem hT hU
  · rw [Pieces.corner_glued, Pieces.corner_glued]
    exact h𝒟'.sub_mem hT' hU'

/-- **The relative sign** of operators which are glued in two ways is read from their signs. -/
theorem IsGlueing.hasGluedRelSign {E₁ F₁ E₂ F₂ E₃ F₃ E₄ F₄ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup E₄]
    [NormedSpace ℝ E₄] [NormedAddCommGroup F₄] [NormedSpace ℝ F₄]
    {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {Q : ι → Pieces E F (E₃ × E₄) (F₃ × F₄)}
    {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
    {𝒟₃ : Set (E₃ →L[ℝ] F₃)} {𝒟₄ : Set (E₄ →L[ℝ] F₄)} {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ}
    {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}
    {S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)}
    {S₄ : E₄ × (Fin p₄ → ℝ) →L[ℝ] F₄ × (Fin q₄ → ℝ)} {σ : BorderFunction E F} {s r : ℤ}
    (hP : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hQ : IsGlueing l Q 𝒟 𝒟₃ 𝒟₄) (hσ : Orients 𝒟 σ)
    (h₁ : corner S₁ ∈ 𝒟₁) (h₂ : corner S₂ ∈ 𝒟₂) (h₃ : corner S₃ ∈ 𝒟₃) (h₄ : corner S₄ ∈ 𝒟₄)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) (i₃ : S₃.IsInvertible) (i₄ : S₄.IsInvertible)
    (hs : HasGluedSign l P 𝒟 σ S₁ S₂ s) (hr : HasGluedSign l Q 𝒟 σ S₃ S₄ r) :
    HasGluedRelSign l P Q 𝒟 (together S₁ S₂) (together S₃ S₄) (s * r) := by
  intro ε hε
  obtain ⟨ε₁, hε₁, e₁⟩ := hP.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  obtain ⟨ε₂, hε₂, e₂⟩ := hQ.isExhausting.exists_isInvertible_glued (isInvertible_together i₃ i₄)
  obtain ⟨ε₃, hε₃, e₃⟩ := hs
  obtain ⟨ε₄, hε₄, e₄⟩ := hr
  rw [corner_together] at e₁ e₂
  filter_upwards [e₁, e₂, e₃, e₄, hP.exists_isSplit h₁ h₂ (lt_min hε (lt_min hε₁ hε₃)),
    hQ.exists_isSplit h₃ h₄ (lt_min hε (lt_min hε₂ hε₄))] with i e₁ e₂ e₃ e₄ ⟨T, hT, sT⟩ ⟨U, hU, sU⟩
  refine ⟨T, hT, U, hU, ?_, ?_, ?_⟩
  · rw [corner_together]
    exact sT.mono (min_le_left _ _)
  · rw [corner_together]
    exact sU.mono (min_le_left _ _)
  · rw [← e₃ T hT (sT.mono ((min_le_right _ _).trans (min_le_right _ _))),
      ← e₄ U hU (sU.mono ((min_le_right _ _).trans (min_le_right _ _)))]
    exact (hσ.mul_eq_sign (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued])
      (e₁ T (sT.mono ((min_le_right _ _).trans (min_le_left _ _))))
      (e₂ U (sU.mono ((min_le_right _ _).trans (min_le_left _ _))))).symm

end FurtherProofs.InstantonKnot
