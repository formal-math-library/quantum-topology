/-
Configurations of chords without marks on a string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Config
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.EndFeet
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Configurations without marks

The diagram of a configuration of chords without marks on a string picture, at strictly
decreasing heights, is the chord diagram of its word, seen on the strands and the extra strand
(`StringPicture.cfgClass_eq_emb_ofFeet`).  More generally, the Kontsevich integral with marks,
seen through a linear functional, is the value of the functional on the image of the term of the
Kontsevich integral of the picture under a linear map as soon as the diagram of every
configuration with these marks is the image of the chord diagram of its word
(`StringPicture.markedFn_eq_apply_term`, `StringPicture.markedValue_eq_apply_term`): this is how
its values for marks at the ends of the strings are computed.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest stringLinkIntegral

namespace StringPicture

variable {m d : ℕ} (N : StringPicture m)

/-- The diagram of a configuration of chords between different edges, at strictly decreasing
heights and without marks, is the chord diagram of the word of the chords. -/
theorem cfgClass_eq_emb_ofFeet {w : Fin d → Fin N.c × Fin N.c} (hw : ∀ j, (w j).1 ≠ (w j).2)
    {τ : Fin d → ℝ} (hτ : StrictAnti τ) (μ : Fin 0 → Fin N.c × ℝ) :
    N.cfgClass w τ μ = emb ℂ m (ofFeet (N.wordFeet w)) := by
  have hkeylt : ∀ (j j' : Fin d) (b b' : Bool),
      N.cfgKey w τ μ (Sum.inl j, b) < N.cfgKey w τ μ (Sum.inl j', b') ↔
        N.footEdge w (j, b) < N.footEdge w (j', b') ∨
          N.footEdge w (j, b) = N.footEdge w (j', b') ∧
            if N.up (N.footEdge w (j, b)) then j' < j else j < j' := by
    intro j j' b b'
    change N.edgeKey (N.footEdge w (j, b)) (τ j) 0 < N.edgeKey (N.footEdge w (j', b')) (τ j') 0 ↔ _
    unfold edgeKey
    rw [Prod.Lex.toLex_lt_toLex]
    dsimp only
    rw [Fin.val_fin_lt, Fin.val_inj]
    refine or_congr_right (and_congr_right fun he => ?_)
    rw [← he, Prod.Lex.toLex_lt_toLex]
    dsimp only
    simp only [lt_self_iff_false, and_false, or_false]
    split_ifs
    · exact hτ.lt_iff_gt
    · rw [neg_lt_neg_iff]
      exact hτ.lt_iff_gt
  unfold cfgClass
  refine keyedClass_eq_emb_ofFeet_wordFeet N hw
    (Equiv.prodCongr (Equiv.sumEmpty (Fin d) (Fin 0)) (Equiv.refl Bool)) ?_ ?_ ?_ ?_
  · rintro ⟨j | a, b⟩
    · rfl
    · exact a.elim0
  · rintro ⟨j | a, b⟩ ⟨j' | a', b'⟩ hs hk
    · have h1 : ¬ N.cfgKey w τ μ (Sum.inl j, b) < N.cfgKey w τ μ (Sum.inl j', b') := by
        rw [hk]
        exact lt_irrefl _
      have h2 : ¬ N.cfgKey w τ μ (Sum.inl j', b') < N.cfgKey w τ μ (Sum.inl j, b) := by
        rw [hk]
        exact lt_irrefl _
      rw [hkeylt] at h1 h2
      have he : N.footEdge w (j, b) = N.footEdge w (j', b') := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact h1 (Or.inl h)
        · exact h2 (Or.inl h)
      have hj : j = j' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · by_cases hu : N.up (N.footEdge w (j, b))
          · exact h2 (Or.inr ⟨he.symm, by rw [← he, if_pos hu]; exact h⟩)
          · exact h1 (Or.inr ⟨he, by rw [if_neg hu]; exact h⟩)
        · by_cases hu : N.up (N.footEdge w (j, b))
          · exact h1 (Or.inr ⟨he, by rw [if_pos hu]; exact h⟩)
          · exact h2 (Or.inr ⟨he.symm, by rw [← he, if_neg hu]; exact h⟩)
      subst hj
      have hb : b = b' := by
        by_contra hne
        cases b <;> cases b' <;> first
          | exact hne rfl
          | exact hw j he
          | exact hw j he.symm
      rw [hb]
    · exact a'.elim0
    · exact a.elim0
    · exact a.elim0
  · rintro ⟨j | a, b⟩
    · rfl
    · exact a.elim0
  · rintro ⟨j | a, b⟩ ⟨j' | a', b'⟩ _ hk
    · exact (hkeylt j j' b b').mp hk
    · exact a'.elim0
    · exact a.elim0
    · exact a.elim0

/-- If the diagram of every configuration with the family `μ` of marks, chords between edges
`e < f` alive at their strictly decreasing heights, is the image of the chord diagram of its
word under a linear map `Φ`, then the Kontsevich integral with the marks `μ`, seen through a
linear functional, is the value of the functional on the image under `Φ` of the term of the
Kontsevich integral of the picture. -/
theorem markedFn_eq_apply_term {n : ℕ} (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d : ℕ)
    (μ : Fin n → Fin N.c × ℝ)
    (Φ : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] TangleSpace ℂ (starKinds m))
    (h : ∀ (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ), (∀ j, (w j).1 < (w j).2) →
      StrictAnti τ → (∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)) →
        N.cfgClass w τ μ = Φ (ofFeet (N.wordFeet w))) :
    N.markedFn ℓ d μ = ℓ (Φ (N.term d)) := by
  unfold markedFn term
  rw [map_smul, map_smul, smul_eq_mul, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · rw [map_smul, map_smul, smul_eq_mul, mul_assoc]
    congr 1
    have h' : ∀ τ ∈ {τ : Fin d → ℝ | StrictAnti τ},
        N.wordIntegrand w τ * ℓ (N.cfgClass w τ μ)
          = N.wordIntegrand w τ * ℓ (Φ (ofFeet (N.wordFeet w))) := by
      intro τ hτ
      by_cases ha : ∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)
      · rw [h w τ hw hτ ha]
      · have h0 : N.wordIntegrand w τ = 0 := by
          classical
          obtain ⟨j, hj⟩ := not_forall.mp ha
          unfold Picture.wordIntegrand
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
        rw [h0, zero_mul, zero_mul]
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_strictAnti d) h',
      MeasureTheory.integral_mul_const]
    rfl
  · rw [map_zero, map_zero]

/-- The list form of `markedFn_eq_apply_term`. -/
theorem markedValue_eq_apply_term (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d : ℕ)
    (μ : List (Fin N.c × ℝ))
    (Φ : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] TangleSpace ℂ (starKinds m))
    (h : ∀ (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ), (∀ j, (w j).1 < (w j).2) →
      StrictAnti τ → (∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)) →
        N.cfgClass w τ μ.get = Φ (ofFeet (N.wordFeet w))) :
    N.markedValue ℓ d μ = ℓ (Φ (N.term d)) :=
  N.markedFn_eq_apply_term ℓ d μ.get Φ h

end StringPicture

end Milnor

end Kontsevich

end
