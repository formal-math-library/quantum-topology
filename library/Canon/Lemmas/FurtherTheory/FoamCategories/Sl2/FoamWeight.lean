/-
Weights of combinations of diagrams of sl2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Weights of diagrams of foams

A function on placed elementary foams extends to combinations of diagrams, a diagram weighing the
product of its foams. Weights are no invariants of foams; they tell combinations of diagrams apart.

* `FurtherTheory.BarNatan.weight f`: the weight that extends `f`.
* `FurtherTheory.BarNatan.count S`: the sum of the coefficients of the diagrams that are made of
  elementary foams in `S`.
* `FurtherTheory.BarNatan.Kills S`, `FurtherTheory.BarNatan.Omits S k`: relations of combinations
  of diagrams by what they count, and when they pass to larger diagrams.
-/

open PresentedBicategory FoamCat.Sl2

noncomputable section

namespace FurtherTheory.BarNatan

variable {m : ℕ}

/-- The weight of combinations of diagrams in which an elementary foam `p` with the rungs `u` above
and `v` below it weighs `f u p v`. -/
def weight (f : List (Rung m) → (Σ s t, Piece m s t) → List (Rung m) → ℤ) : Cell m →ₐ[ℤ] ℤ :=
  FreeAlgebra.lift ℤ fun l => f l.1 l.2.1.1.2 l.2.2

open scoped Classical in
/-- The sum of the coefficients of the diagrams all of whose elementary foams lie in `S`. -/
def count (S : List (Σ s t, Piece m s t)) : Cell m →ₐ[ℤ] ℤ :=
  weight fun _ p _ => if p ∈ S then 1 else 0

variable {x : Option (Labels m)} {u v lo hi : List (Rung m)} {p : Piece m lo hi}

/-- A placed elementary foam weighs what is given if it exists. -/
theorem weight_foamCell (f : List (Rung m) → (Σ s t, Piece m s t) → List (Rung m) → ℤ)
    {ℓ : Labels m} (hv : wordAct Rung.act v x = some ℓ) (hp : p.IsFoam ℓ) :
    weight f (foamCell x u p v) = f u ⟨_, _, p⟩ v := by
  unfold foamCell
  rw [hv]
  dsimp only
  rw [dif_pos hp]
  exact FreeAlgebra.lift_ι_apply _ _

/-- A placed elementary foam weighs what is given or nothing. -/
theorem weight_foamCell_eq_or (f : List (Rung m) → (Σ s t, Piece m s t) → List (Rung m) → ℤ)
    (x : Option (Labels m)) (u : List (Rung m)) (p : Piece m lo hi) (v : List (Rung m)) :
    weight f (foamCell x u p v) = f u ⟨_, _, p⟩ v ∨ weight f (foamCell x u p v) = 0 := by
  unfold foamCell
  rcases wordAct Rung.act v x with _ | ℓ
  · exact Or.inr (map_zero _)
  · dsimp only
    split_ifs
    · exact Or.inl (FreeAlgebra.lift_ι_apply _ _)
    · exact Or.inr (map_zero _)

/-- An elementary foam in `S` that exists counts `1`. -/
theorem count_foamCell {S : List (Σ s t, Piece m s t)} {ℓ : Labels m}
    (hv : wordAct Rung.act v x = some ℓ) (hp : p.IsFoam ℓ) (hS : ⟨_, _, p⟩ ∈ S) :
    count S (foamCell x u p v) = 1 :=
  (weight_foamCell _ hv hp).trans (if_pos hS)

/-- An elementary foam outside `S` counts `0`. -/
theorem count_foamCell_of_notMem {S : List (Σ s t, Piece m s t)} (hS : ⟨_, _, p⟩ ∉ S) :
    count S (foamCell x u p v) = 0 :=
  (weight_foamCell_eq_or _ x u p v).elim (fun h => h.trans (if_neg hS)) id

/-- An elementary foam counts `0` or `1`. -/
theorem count_foamCell_eq_or (S : List (Σ s t, Piece m s t)) (x : Option (Labels m))
    (u : List (Rung m)) (p : Piece m lo hi) (v : List (Rung m)) :
    count S (foamCell x u p v) = 0 ∨ count S (foamCell x u p v) = 1 := by
  by_cases hS : ⟨_, _, p⟩ ∈ S
  · exact (weight_foamCell_eq_or _ x u p v).symm.imp id fun h => h.trans (if_pos hS)
  · exact Or.inl (count_foamCell_of_notMem hS)

/-- Rungs written around diagrams do not change what is counted. -/
theorem count_whisk (S : List (Σ s t, Piece m s t)) (p q : List (Rung m)) (ρ : Cell m) :
    count S (whisk ℤ p q ρ) = count S ρ := by
  have h : (count S).comp (whisk (G := Gen m) ℤ p q) = count S := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [count, weight, whisk]
  exact congrArg (fun k : Cell m →ₐ[ℤ] ℤ => k ρ) h

/-- What is put for `0` counts `0`. -/
def Kills (S : List (Σ s t, Piece m s t)) (ρ ρ' : Cell m) : Prop :=
  ρ' = 0 → count S ρ = 0

/-- Nothing is put for what counts in the ratio `k` to it. -/
def Omits (S : List (Σ s t, Piece m s t)) (k : ℤ) (ρ ρ' : Cell m) : Prop :=
  count S ρ' ≠ 0 → count S ρ ≠ k * count S ρ'

variable {S : List (Σ s t, Piece m s t)} {k : ℤ} {ρ ρ' : Cell m}

/-- `Kills` passes to larger diagrams if `ρ` counts `0`, or `ρ'` does not. -/
theorem Kills.insert (h : count S ρ = 0 ∨ count S ρ' ≠ 0) (p q : List (Rung m)) (α β : Cell m) :
    Kills S (α * whisk ℤ p q ρ * β) (α * whisk ℤ p q ρ' * β) := by
  intro h₀
  have h₁ := congrArg (count S) h₀
  simp only [map_mul, count_whisk, map_zero, mul_eq_zero] at h₁ ⊢
  tauto

/-- `Omits` passes to larger diagrams. -/
theorem Omits.insert (h : Omits S k ρ ρ') (p q : List (Rung m)) (α β : Cell m) :
    Omits S k (α * whisk ℤ p q ρ * β) (α * whisk ℤ p q ρ' * β) := by
  intro h₀ h₁
  simp only [map_mul, count_whisk] at h₀ h₁
  have hα : count S α ≠ 0 := fun e => h₀ (by rw [e]; ring)
  have hβ : count S β ≠ 0 := fun e => h₀ (by rw [e]; ring)
  refine h (fun e => h₀ (by rw [e]; ring)) (mul_left_cancel₀ hα (mul_right_cancel₀ hβ ?_))
  linear_combination h₁

end FurtherTheory.BarNatan

end
