import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Total
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelMaps

/-!
# The maps of the letters of a coloured diagram

For all levels of all letters of a coloured diagram, the weight filtration has a piece, and every
letter has maps between the pieces that change its level by one. The maps of two letters commute.

## Main definitions

* `FurtherNotions.WebsterWilliamson.levelTwist m σ I`: the twist of a piece.
* `FurtherNotions.WebsterWilliamson.levelImage k F ℓ hκ σ I`: the pieces.
* `FurtherNotions.WebsterWilliamson.letterArrow`: the maps.

## Main results

* `FurtherNotions.WebsterWilliamson.sum_letterArrow_comm`: the maps of two letters commute.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack Web

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {ι : Type} {m : ι → ℕ}

section Steps

variable {σ : ι → ℤˣ} {s t : ι} {n : Fin (m t)} {n' : Fin (m s)}

/-- The levels determine the column that a letter gains or loses. -/
theorem IsStep.unique {n' : Fin (m t)} {A B : ι → ℕ} (h : IsStep σ t n A B)
    (h' : IsStep σ t n' A B) : n = n' := by
  refine Fin.ext ?_
  have := h.eq_or
  have := h'.eq_or
  grind

/-- The levels of two letters can be changed in the other order. -/
theorem IsStep.swap {A B B' L : ι → ℕ} (h : IsStep σ t n A B) (h' : IsStep σ s n' B L) (hst : s ≠ t)
    (h₁ : B' s = L s) (h₂ : ∀ r ≠ s, B' r = A r) : IsStep σ s n' A B' ∧ IsStep σ t n B' L := by
  refine ⟨⟨?_, fun r hr ↦ (h₂ r hr).symm⟩, ⟨?_, fun r hr ↦ ?_⟩⟩
  · rw [h₁, h.eq_of_ne s hst]
    exact h'.eq_or
  · rw [h₂ t hst.symm, ← h'.eq_of_ne t hst.symm]
    exact h.eq_or
  · obtain rfl | hrs := eq_or_ne r s
    · exact h₁
    · rw [h₂ r hrs, h.eq_of_ne r hr, h'.eq_of_ne r hrs]

variable [DecidableEq ι]

/-- The change of the levels as a vector. -/
theorem IsStep.eq_add_single {A B : ι → ℕ} (h : IsStep σ t n A B) :
    (fun s ↦ (B s : ℤ)) = (fun s ↦ (A s : ℤ)) + Pi.single t (σ t : ℤ) := by
  funext s
  obtain rfl | hs := eq_or_ne s t
  · obtain ⟨h, hA, hB⟩ | ⟨h, hA, hB⟩ := h.eq_or <;> simp [h, hA, hB]
  · simp [hs, h.eq_of_ne s hs]

variable [Fintype ι]

variable (σ m) in
/-- The twist of a level. -/
def levelTwist (I : ι → ℕ) : ℤ :=
  ∑ t, if σ t = 1 then -((I t).choose 2 : ℤ) else I t * (m t - 1) - (I t).choose 2

/-- The change of the twist is the exponent of the last power of the Chern class. -/
theorem levelTwist_add {A B : ι → ℕ} (h : IsStep σ t n A B) :
    levelTwist m σ B + stepDegree σ n = levelTwist m σ A := by
  rw [levelTwist, levelTwist, ← Finset.sum_erase_add _ _ (Finset.mem_univ t),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ t), add_assoc]
  refine congrArg₂ _ (Finset.sum_congr rfl fun s hs ↦ ?_) ?_
  · rw [h.eq_of_ne s (Finset.ne_of_mem_erase hs)]
  · obtain ⟨hσ, hA, hB⟩ | ⟨hσ, hA, hB⟩ := h.eq_or
    · rw [stepDegree, if_pos hσ, if_pos hσ, if_pos hσ, hA, hB, Nat.choose_succ_succ',
        Nat.choose_one_right]
      push_cast
      ring
    · have h₁ : σ t ≠ 1 := by simp [hσ]
      obtain h₂ | h₂ := stepDegree_eq (σ := σ) n
      · exact (h₁ h₂.1).elim
      · rw [if_neg h₁, if_neg h₁, hA, hB, Nat.choose_succ_succ', Nat.choose_one_right]
        have : (m t : ℤ) = stepDegree σ n + 1 + n := by exact_mod_cast h₂.2.symm
        rw [this]
        push_cast
        ring

end Steps

section Family

variable [Fintype ι] [DecidableEq ι] {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {W : Web N}
  {κ : ∀ t, W.Corner (m t)} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) (σ : ι → ℤˣ)

variable (k F ℓ) in
/-- The piece of the weight filtration for levels of all letters. -/
def levelImage (A : ι → ℕ) : Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) :=
  (kernelOver k hκ σ A).image F ℓ (levelTwist m σ A)

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] [Finite W.Vertex] [Finite W.Edge]
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)

open scoped Classical in
/-- The maps of a letter between the pieces of the weight filtration. -/
def letterArrow (t : ι) (A B : ι → ℕ) : levelImage k F ℓ hκ σ A ⟶ levelImage k F ℓ hκ σ B :=
  if h : ∃ n : Fin (m t), IsStep σ t n A B then
    stepArrow c hκ hs hN h.choose_spec (levelTwist_add h.choose_spec) else 0

variable {σ} {s t : ι} {A B : ι → ℕ}

/-- The maps of a letter for neighbouring levels. -/
theorem letterArrow_eq {n : Fin (m t)} (h : IsStep σ t n A B) :
    letterArrow hκ σ c hs hN t A B = stepArrow c hκ hs hN h (levelTwist_add h) := by
  have h' : ∃ n : Fin (m t), IsStep σ t n A B := ⟨n, h⟩
  obtain rfl : n = h'.choose := h.unique h'.choose_spec
  exact dif_pos h'

/-- The maps of a letter for other levels are zero. -/
theorem letterArrow_eq_zero (h : ¬ ∃ n : Fin (m t), IsStep σ t n A B) :
    letterArrow hκ σ c hs hN t A B = 0 :=
  dif_neg h

/-- The maps of a letter change its level by one. -/
theorem letterArrow_eq_zero_of_ne
    (h : (fun s ↦ (B s : ℤ)) ≠ (fun s ↦ (A s : ℤ)) + Pi.single t (σ t : ℤ)) :
    letterArrow hκ σ c hs hN t A B = 0 :=
  letterArrow_eq_zero hκ c hs hN fun ⟨_, h'⟩ ↦ h h'.eq_add_single

/-- The levels change by one, if the composite of two maps is not zero. -/
theorem exists_isStep_of_comp_ne_zero {L : ι → ℕ}
    (h : letterArrow hκ σ c hs hN t A L ≫ letterArrow hκ σ c hs hN s L B ≠ 0) :
    (∃ n : Fin (m t), IsStep σ t n A L) ∧ ∃ n : Fin (m s), IsStep σ s n L B := by
  refine ⟨not_not.1 fun h' ↦ h ?_, not_not.1 fun h' ↦ h ?_⟩
  · rw [letterArrow_eq_zero hκ c hs hN h', zero_comp]
  · rw [letterArrow_eq_zero hκ c hs hN h', comp_zero]

variable {M : ι → ℕ} {I J : ∀ t, Fin (M t + 1)}

/-- Only one product of maps of two letters is not zero. -/
theorem sum_letterArrow_comp (hst : s ≠ t) :
    ∑ L : ∀ t, Fin (M t + 1), letterArrow hκ σ c hs hN t (fun r ↦ I r) (fun r ↦ L r) ≫
        letterArrow hκ σ c hs hN s (fun r ↦ L r) (fun r ↦ J r) =
      letterArrow hκ σ c hs hN t (fun r ↦ I r) (fun r ↦ Function.update I t (J t) r) ≫
        letterArrow hκ σ c hs hN s (fun r ↦ Function.update I t (J t) r) (fun r ↦ J r) := by
  refine Finset.sum_eq_single _ (fun L _ hL ↦ ?_) (by simp)
  by_contra h
  obtain ⟨⟨n, hn⟩, n', hn'⟩ := exists_isStep_of_comp_ne_zero hκ c hs hN h
  refine hL (funext fun r ↦ Fin.ext ?_)
  obtain rfl | hr := eq_or_ne r t
  · simpa using hn'.eq_of_ne r hst.symm
  · simpa [hr] using (hn.eq_of_ne r hr).symm

/-- The maps of two letters commute. -/
theorem sum_letterArrow_comm (t s : ι) (I J : ∀ t, Fin (M t + 1)) :
    ∑ L : ∀ t, Fin (M t + 1), letterArrow hκ σ c hs hN t (fun r ↦ I r) (fun r ↦ L r) ≫
        letterArrow hκ σ c hs hN s (fun r ↦ L r) (fun r ↦ J r) =
      ∑ L : ∀ t, Fin (M t + 1), letterArrow hκ σ c hs hN s (fun r ↦ I r) (fun r ↦ L r) ≫
        letterArrow hκ σ c hs hN t (fun r ↦ L r) (fun r ↦ J r) := by
  obtain rfl | hst := eq_or_ne s t
  · rfl
  rw [sum_letterArrow_comp hκ c hs hN hst, sum_letterArrow_comp hκ c hs hN hst.symm]
  have key {t s : ι} (hst : s ≠ t)
      (h : letterArrow hκ σ c hs hN t (fun r ↦ I r) (fun r ↦ Function.update I t (J t) r) ≫
        letterArrow hκ σ c hs hN s (fun r ↦ Function.update I t (J t) r) (fun r ↦ J r) ≠ 0) :
      letterArrow hκ σ c hs hN t (fun r ↦ I r) (fun r ↦ Function.update I t (J t) r) ≫
        letterArrow hκ σ c hs hN s (fun r ↦ Function.update I t (J t) r) (fun r ↦ J r) =
      letterArrow hκ σ c hs hN s (fun r ↦ I r) (fun r ↦ Function.update I s (J s) r) ≫
        letterArrow hκ σ c hs hN t (fun r ↦ Function.update I s (J s) r) (fun r ↦ J r) := by
    obtain ⟨⟨n, hn⟩, n', hn'⟩ := exists_isStep_of_comp_ne_zero hκ c hs hN h
    obtain ⟨h₁, h₂⟩ := hn.swap hn' hst (B' := fun r ↦ Function.update I s (J s) r) (by simp)
      fun r hr ↦ by simp [hr]
    rw [letterArrow_eq hκ c hs hN hn, letterArrow_eq hκ c hs hN hn', letterArrow_eq hκ c hs hN h₁,
      letterArrow_eq hκ c hs hN h₂]
    exact stepArrow_comp_stepArrow c hκ hs hN hst hn hn' h₁ h₂ _ _ _ _
  by_cases h : letterArrow hκ σ c hs hN t (fun r ↦ I r) (fun r ↦ Function.update I t (J t) r) ≫
      letterArrow hκ σ c hs hN s (fun r ↦ Function.update I t (J t) r) (fun r ↦ J r) = 0
  · by_cases h' : letterArrow hκ σ c hs hN s (fun r ↦ I r) (fun r ↦ Function.update I s (J s) r) ≫
        letterArrow hκ σ c hs hN t (fun r ↦ Function.update I s (J s) r) (fun r ↦ J r) = 0
    · rw [h, h']
    · exact (key hst.symm h').symm
  · exact key hst h

end Family

end FurtherNotions.WebsterWilliamson
