import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.CollarMatch

/-!
# Diffeomorphisms that are the identity near both ends
-/

open Set Function Topology HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  {N : Set V} {L H : V →L[ℝ] ℝ} {a b δ : ℝ}

/-- **Matching at both ends.**  Two embeddings of a manifold with corners have the same image near
the lowest and the highest slice, and they are equal on these.  After a diffeomorphism they are
equal near them. -/
theorem exists_diffeomorph_eq_near_ends [NeZero m] (hN : IsSubmanifold (m + 1) N) (hδ : 0 < δ)
    (hab : a + δ < b - δ)
    (hH : ∀ y ∈ N, H y ∈ Icc a (a + δ) ∪ Icc (b - δ) b → ∃ v ∈ tangentSpace N y, H v = 1)
    (hL : ∀ y ∈ N, L y = 0 → H y ∈ Icc a (a + δ) ∪ Icc (b - δ) b →
      ∃ v ∈ tangentSpace N y, H v = 0 ∧ L v = 1)
    {W : Bordism.CornerPiece} [CompactSpace W.carrier] (hW : Module.finrank ℝ W.vectorSpace = m + 1)
    {j j' : W.carrier → V} (hj : ContMDiff W.modelWithCorners 𝓘(ℝ, V) ∞ j) (hji : Injective j)
    (hjd : ∀ x, Injective (mfderiv W.modelWithCorners 𝓘(ℝ, V) j x))
    (hj' : ContMDiff W.modelWithCorners 𝓘(ℝ, V) ∞ j') (hji' : Injective j')
    (hjd' : ∀ x, Injective (mfderiv W.modelWithCorners 𝓘(ℝ, V) j' x))
    (hjr : ∀ y, H y ∈ Iic (a + δ) ∪ Ici (b - δ) →
      (y ∈ range j ↔ y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a b))
    (hjr' : ∀ y, H y ∈ Iic (a + δ) ∪ Ici (b - δ) → (y ∈ range j' ↔ y ∈ range j))
    (hend : ∀ w, H (j w) = a ∨ H (j w) = b → j' w = j w) :
    ∃ (e : W.carrier ≃ₘ^∞⟮W.modelWithCorners, W.modelWithCorners⟯ W.carrier) (δ' : ℝ), 0 < δ' ∧
      W.orientation.Preserves W.orientation e ∧
        ∀ w, H (j w) < a + δ' ∨ b - δ' < H (j w) → j' (e w) = j w := by
  have hjN (w : W.carrier) (hw : H (j w) ∈ Iic (a + δ) ∪ Ici (b - δ)) := (hjr _ hw).1 ⟨w, rfl⟩
  -- the lower end
  have hr₁ : range j ∩ {y | H y ≤ a + δ} = {y | y ∈ N ∧ 0 ≤ L y ∧ H y ∈ Icc a (a + δ)} := by
    ext y
    refine ⟨fun h => ?_, fun h => ⟨(hjr y (Or.inl h.2.2.2)).2 ⟨h.1, h.2.1, h.2.2.1, ?_⟩, h.2.2.2⟩⟩
    · obtain ⟨h₁, h₂, h₃⟩ := (hjr y (Or.inl h.2)).1 h.1
      exact ⟨h₁, h₂, h₃.1, h.2⟩
    · linarith [h.2.2.2]
  have hr₁' : range j' ∩ {y | H y ≤ a + δ} = range j ∩ {y | H y ≤ a + δ} :=
    Set.ext fun y => and_congr_left fun h => hjr' y (Or.inl h)
  have hrefl : W.orientation.Preserves W.orientation
      (Diffeomorph.refl W.modelWithCorners W.carrier ∞) := W.orientation.preservesAt_id
  obtain ⟨e₁, δ₁, hδ₁, he₁, hj₁, hfar₁⟩ := exists_diffeomorph_eq_near_face hN hδ
    (fun y hy h => hH y hy (Or.inl h)) (fun y hy h0 h => hL y hy h0 (Or.inl h)) hW hW hj hji hjd
    hr₁ hj' hji' hjd' (hr₁'.trans hr₁) (Diffeomorph.refl _ _ _) hrefl
    fun w hw => hend w (Or.inl hw)
  -- the upper end
  have hr₂ : range j ∩ {y | (-H) y ≤ -b + δ} =
      {y | y ∈ N ∧ 0 ≤ L y ∧ (-H) y ∈ Icc (-b) (-b + δ)} := by
    ext y
    have hy : (-H) y = -H y := rfl
    simp only [mem_inter_iff, mem_ofPred_eq, hy, mem_Icc, neg_le_neg_iff]
    refine ⟨fun h => ?_, fun h => ⟨(hjr y (Or.inr (mem_Ici.2 ?_))).2 ⟨h.1, h.2.1, ?_, h.2.2.1⟩,
      h.2.2.2⟩⟩
    · obtain ⟨h₁, h₂, h₃⟩ := (hjr y (Or.inr (mem_Ici.2 (by linarith [h.2])))).1 h.1
      exact ⟨h₁, h₂, h₃.2, h.2⟩
    · linarith [h.2.2.2]
    · linarith [h.2.2.2]
  have hr₂' : range j' ∩ {y | (-H) y ≤ -b + δ} = range j ∩ {y | (-H) y ≤ -b + δ} :=
    Set.ext fun y => and_congr_left fun h => hjr' y (Or.inr (mem_Ici.2 (by
      have h₁ : -H y ≤ -b + δ := h
      linarith)))
  have hb {y : V} (h : (-H) y ∈ Icc (-b) (-b + δ)) : H y ∈ Icc (b - δ) b := by
    have h₁ : -b ≤ -H y := h.1
    have h₂ : -H y ≤ -b + δ := h.2
    constructor <;> linarith
  obtain ⟨e₂, δ₂, hδ₂, he₂, hj₂, hfar₂⟩ := exists_diffeomorph_eq_near_face (H := -H) (a := -b) hN hδ
    (fun y hy h => by
      obtain ⟨v, hv, hv'⟩ := hH y hy (Or.inr (hb h))
      exact ⟨-v, neg_mem hv, by simp [hv']⟩)
    (fun y hy h0 h => by
      obtain ⟨v, hv, hv', hv''⟩ := hL y hy h0 (Or.inr (hb h))
      exact ⟨v, hv, by simp [hv'], hv''⟩) hW hW hj hji hjd hr₂ hj' hji' hjd' (hr₂'.trans hr₂) e₁ he₁
    fun w hw => by
      have hw' : H (j w) = b := neg_injective hw
      have h₁ := hend w (Or.inr hw')
      refine (congrArg j' (hfar₁ w ?_)).trans h₁
      change a + δ ≤ H (j' w)
      rw [h₁, hw']
      linarith
  refine ⟨e₂, min (min δ₁ δ₂) δ, lt_min (lt_min hδ₁ hδ₂) hδ, he₂, fun w hw => ?_⟩
  have h₁ := (min_le_left (min δ₁ δ₂) δ).trans (min_le_left δ₁ δ₂)
  have h₂ := (min_le_left (min δ₁ δ₂) δ).trans (min_le_right δ₁ δ₂)
  have h₃ := min_le_right (min δ₁ δ₂) δ
  rcases hw with hw | hw
  · have h₄ := hj₁ w (by linarith)
    refine (congrArg j' (hfar₂ w ?_)).trans h₄
    change -b + δ ≤ -H (j' (e₁ w))
    rw [h₄]
    linarith
  · refine hj₂ w ?_
    change -H (j w) ≤ -b + δ₂
    linarith

end FurtherNotions
