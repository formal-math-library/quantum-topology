import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.GradedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.ExactLevels

/-!
# The maps of a letter with supports on the maps for all twists

Let a letter have the sign `-1`. Its maps go from each level to the one below. Consider the maps
from an object to the pieces of the weight filtration for all twists. If they form a system of
classes with support, then the sequence of the composites with the maps of the letter is exact.

## Main definition

* `FurtherNotions.WebsterWilliamson.levelStep`: the composites with the maps of the letter.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_comp_stepArrow_eq`: exactness at the levels below the
  largest one.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_comp_stepArrow_eq_zero`: exactness at the largest level.
-/

universe w

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web WebsterWilliamson.Schur
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open ClosedOver

section Step

variable {ι : Type} [DecidableEq ι] {m : ι → ℕ} {σ : ι → ℤˣ} {t : ι} (hσ : σ t = -1)

include hσ

/-- A letter with the sign `-1` goes from each level to the one below. -/
theorem isStep_update (A : ι → ℕ) (n : Fin (m t)) :
    IsStep σ t n (Function.update A t (n + 1)) (Function.update A t n) :=
  ⟨.inr ⟨hσ, Function.update_self .., Function.update_self ..⟩,
    fun s hs ↦ by rw [Function.update_of_ne hs, Function.update_of_ne hs]⟩

omit [DecidableEq ι] in
/-- The levels before and after a change. -/
theorem IsStep.add_one_eq {n : Fin (m t)} {A B : ι → ℕ} (h : IsStep σ t n A B) :
    A t = n + 1 ∧ B t = n :=
  (h.eq_or.resolve_left fun h ↦ by simp [hσ] at h).2

/-- All changes of the level have this form. -/
theorem IsStep.exists_update_eq {n : Fin (m t)} {A B : ι → ℕ} (h : IsStep σ t n A B) :
    ∃ L ≤ A, Function.update L t (n + 1) = A ∧ Function.update L t n = B := by
  obtain ⟨h₁, h₂⟩ := h.add_one_eq hσ
  have h₃ : Function.update B t (n + 1) = A := funext fun s ↦ by
    obtain rfl | hs := eq_or_ne s t
    · rw [h₁, Function.update_self]
    · rw [h.eq_of_ne s hs, Function.update_of_ne hs]
  exact ⟨B, h₃ ▸ le_update_self_iff.2 (by omega), h₃, by rw [← h₂, Function.update_eq_self]⟩

end Step

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] {W : Web N} [Finite W.Vertex] [Finite W.Edge]
  {ι : Type} [DecidableEq ι] {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)
  {σ : ι → ℤˣ} {t : ι} (hσ : σ t = -1)
  (X : Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))) (A : ι → ℕ)

/-- The composites with the maps of a letter, for all twists. -/
def levelStep (n : ℕ) : Maps F ℓ X (kernelOver k hκ σ (Function.update A t (n + 1))) →+
    Maps F ℓ X (kernelOver k hκ σ (Function.update A t n)) :=
  if hn : n < m t then .mk' (fun u b ↦ u (b + stepDegree σ (⟨n, hn⟩ : Fin (m t))) ≫
    stepArrow c hκ hs hN (isStep_update hσ A ⟨n, hn⟩) rfl) fun _ _ ↦
      funext fun _ ↦ Preadditive.add_comp .. else 0

variable {X A} {n : Fin (m t)} {b b' : ℤ} (e : b' + stepDegree σ n = b)

theorem levelStep_apply (u : Maps F ℓ X (kernelOver k hκ σ (Function.update A t (n + 1)))) :
    levelStep c hκ hs hN hσ X A n u b' = u b ≫ stepArrow c hκ hs hN (isStep_update hσ A n) e := by
  subst e
  rw [levelStep, dif_pos n.isLt]
  rfl

/-- The composites of a map for a single twist. -/
theorem levelStep_single (u : X ⟶ (kernelOver k hκ σ (Function.update A t (n + 1))).image F ℓ b)
    (h : ∀ {b' : ℤ} (e : b' + stepDegree σ n = b),
      u ≫ stepArrow c hκ hs hN (isStep_update hσ A n) e = 0) :
    levelStep c hκ hs hN hσ X A n (Pi.single b u) = 0 := by
  funext b'
  rw [levelStep_apply c hκ hs hN hσ rfl]
  obtain rfl | hb := eq_or_ne (b' + (stepDegree σ n : ℤ)) b
  · rw [Pi.single_eq_same]
    exact h rfl
  · rw [Pi.single_eq_of_ne hb, Limits.zero_comp]
    rfl

variable {S N' M₀ : Type*} [CommRing S] [AddCommGroup N'] [Module S N'] [AddCommGroup M₀] {ρ : ℕ}
  {x : ℕ → S} {G : M₀ →+ N'} {Q : ℕ → AddSubgroup N'}
  {φ : ∀ n, Maps F ℓ X (kernelOver k hκ σ (Function.update A t n)) →+ N'}
  (h : IsLevelSystem (m t) ρ x G Q φ (levelStep c hκ hs hN hσ X A))

include h

/-- A map that the next map of the letter kills comes from the level before. -/
theorem exists_comp_stepArrow_eq (hρ : ρ < m t)
    (u : X ⟶ (kernelOver k hκ σ (Function.update A t n)).image F ℓ b')
    (hu : ∀ {C : ι → ℕ} {n' : Fin (m t)} (h' : IsStep σ t n' (Function.update A t n) C) {b'' : ℤ}
      (e' : b'' + stepDegree σ n' = b'), u ≫ stepArrow c hκ hs hN h' e' = 0) :
    ∃ v, v ≫ stepArrow c hκ hs hN (isStep_update hσ A n) e = u := by
  obtain ⟨v, hv⟩ : ∃ v, levelStep c hκ hs hN hσ X A n v = Pi.single b' u := by
    obtain ⟨_ | n, hn⟩ := n
    · exact h.surjective hρ _
    · exact h.exact hρ hn (levelStep_single (n := ⟨n, by omega⟩) c hκ hs hN hσ u fun e' ↦ hu _ e')
  exact ⟨v b, by rw [← levelStep_apply c hκ hs hN hσ e, hv, Pi.single_eq_same]⟩

/-- The map of the letter from the largest level is injective. -/
theorem eq_zero_of_comp_stepArrow_eq_zero (hn : (n : ℕ) + 1 = m t)
    (u : X ⟶ (kernelOver k hκ σ (Function.update A t (n + 1))).image F ℓ b)
    (hu : u ≫ stepArrow c hκ hs hN (isStep_update hσ A n) e = 0) : u = 0 := by
  have := h.injective_last hn ((levelStep_single c hκ hs hN hσ u fun {b''} e' ↦ by
    obtain rfl := add_right_cancel (e.trans e'.symm)
    exact hu).trans (map_zero _).symm)
  simpa using congrFun this b

end FurtherNotions.WebsterWilliamson
