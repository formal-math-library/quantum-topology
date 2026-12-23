/-
The empty rectangles of a grid diagram through the `O` of one column: conditions and exponents.
-/
import Canon.Lemmas.Grid.CountOpHomotopy

/-!
# Rectangles through the `O` of one column

Let `G` be a grid diagram and `p` one of its columns.  An empty rectangle contains the `O` of the
column `p` at most once, so a count of empty rectangles is the sum of the count of the rectangles
without that `O` and of the variable `U_p` times the count of the rectangles through that `O`, with
`U_p` left out of their weight.  This file has the condition on 2-chains that selects the second
kind of rectangle (`Grid.Diagram.ThroughCond`: prescribed multiplicities at the `X`s, multiplicity
`1` at the `O` of `p`), the exponent vector without the variable of `p`
(`Grid.Diagram.reducedExponent`), and their behaviour on sums of two chains and on the thin annuli
(`Grid.Diagram.throughCond_add_zero`, `Grid.Diagram.throughCond_add_single`,
`Grid.Diagram.throughCond_hAnnulus`, `Grid.Diagram.throughCond_vAnnulus`).

These are the combinatorial inputs of the expansion of the signed counting operators in the
variable of one column, behind the invariance of grid homology under stabilization, where `p` is
the new column.
-/

open Finset

namespace Grid

variable {n : ℕ}

namespace Diagram

variable (G : Diagram n)

/-- A 2-chain on the grid has multiplicities `v` at the `X`s and multiplicity `1` at the `O` of
the column `p`. -/
def ThroughCond (p : Fin n) (v : Fin n → ℤ) (ch : Fin n × Fin n → ℤ) : Prop :=
  (fun i => ch (i, G.X i)) = v ∧ ch (p, G.O p) = 1

instance (p : Fin n) (v : Fin n → ℤ) : DecidablePred (G.ThroughCond p v) := fun ch => by
  unfold ThroughCond
  infer_instance

/-- The exponent vector of a 2-chain with the exponent of the variable of the column `p` set to
zero. -/
def reducedExponent (p : Fin n) (ch : Fin n × Fin n → ℤ) : Fin n → ℕ :=
  Function.update (G.chainExponent ch) p 0

variable {G}

/-- A 2-chain without the `O` of the column `p` has the same exponent vector with and without the
variable of `p`. -/
theorem chainExponent_eq_reducedExponent {p : Fin n} {v : Fin n → ℤ} {ch : Fin n × Fin n → ℤ}
    (h : G.ChainCond {p} v ch) : G.chainExponent ch = G.reducedExponent p ch := by
  funext i
  unfold reducedExponent
  by_cases hi : i = p
  · subst hi
    rw [Function.update_self, chainExponent, h.2 i (Finset.mem_singleton_self i)]
    rfl
  · rw [Function.update_of_ne hi]

/-- The exponent vector of a 2-chain through the `O` of the column `p`, with multiplicity `1`
there, is its reduced exponent vector plus the unit vector of `p`. -/
theorem chainExponent_eq_reducedExponent_add {p : Fin n} {v : Fin n → ℤ}
    {ch : Fin n × Fin n → ℤ} (h : G.ThroughCond p v ch) :
    G.chainExponent ch = G.reducedExponent p ch + Pi.single p 1 := by
  funext i
  unfold reducedExponent
  by_cases hi : i = p
  · subst hi
    rw [Pi.add_apply, Function.update_self, Pi.single_eq_same, chainExponent, h.2]
    rfl
  · rw [Pi.add_apply, Function.update_of_ne hi, Pi.single_eq_of_ne hi, add_zero]

/-- The reduced exponent vector is additive on chains with multiplicities `0` or `1`. -/
theorem reducedExponent_add {p : Fin n} {ch₁ ch₂ : Fin n × Fin n → ℤ}
    (h₁ : ∀ q, ch₁ q = 0 ∨ ch₁ q = 1) (h₂ : ∀ q, ch₂ q = 0 ∨ ch₂ q = 1) :
    G.reducedExponent p (ch₁ + ch₂) = G.reducedExponent p ch₁ + G.reducedExponent p ch₂ := by
  funext i
  unfold reducedExponent
  by_cases hi : i = p
  · subst hi
    rw [Pi.add_apply, Function.update_self, Function.update_self, Function.update_self]
  · rw [Pi.add_apply, Function.update_of_ne hi, Function.update_of_ne hi,
      Function.update_of_ne hi, chainExponent_add h₁ h₂, Pi.add_apply]

variable (G)

/-- A chain with multiplicities `0` or `1` cannot both contain and avoid the `O` of `p`. -/
theorem not_chainCond_of_throughCond {p : Fin n} {v w : Fin n → ℤ} {ch : Fin n × Fin n → ℤ}
    (h : G.ThroughCond p v ch) : ¬ G.ChainCond {p} w ch := fun h' => by
  have h1 := h.2
  rw [h'.2 p (Finset.mem_singleton_self p)] at h1
  exact zero_ne_one h1

/-- The sum of two chains with multiplicities `0` or `1` has no `X` and contains the `O` of `p`
once exactly when one of them contains it and both have no `X`. -/
theorem throughCond_add_zero {p : Fin n} {ch₁ ch₂ : Fin n × Fin n → ℤ}
    (h₁ : ∀ q, ch₁ q = 0 ∨ ch₁ q = 1) (h₂ : ∀ q, ch₂ q = 0 ∨ ch₂ q = 1) :
    G.ThroughCond p 0 (ch₁ + ch₂) ↔
      (G.ThroughCond p 0 ch₁ ∧ G.ChainCond {p} 0 ch₂) ∨
        (G.ChainCond {p} 0 ch₁ ∧ G.ThroughCond p 0 ch₂) := by
  have hX : (fun i => (ch₁ + ch₂) (i, G.X i)) = 0 ↔
      (fun i => ch₁ (i, G.X i)) = 0 ∧ (fun i => ch₂ (i, G.X i)) = 0 := by
    have h := chainCond_add_zero (G := G) (Z := ∅) h₁ h₂
    simpa only [ChainCond, Finset.notMem_empty, false_imp_iff, implies_true, and_true] using h
  have hO : (ch₁ + ch₂) (p, G.O p) = ch₁ (p, G.O p) + ch₂ (p, G.O p) := rfl
  have hs : ∀ ch : Fin n × Fin n → ℤ,
      (∀ i ∈ ({p} : Finset (Fin n)), ch (i, G.O i) = 0) ↔ ch (p, G.O p) = 0 := fun ch => by
    simp only [Finset.mem_singleton, forall_eq]
  unfold ThroughCond ChainCond
  rw [hX, hO, hs, hs]
  have e1 := h₁ (p, G.O p)
  have e2 := h₂ (p, G.O p)
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hO⟩
    rcases e1 with e1 | e1
    · exact Or.inr ⟨⟨hx1, e1⟩, hx2, by omega⟩
    · exact Or.inl ⟨⟨hx1, e1⟩, hx2, by omega⟩
  · rintro (⟨⟨hx1, hO1⟩, hx2, hO2⟩ | ⟨⟨hx1, hO1⟩, hx2, hO2⟩)
    · exact ⟨⟨hx1, hx2⟩, by omega⟩
    · exact ⟨⟨hx1, hx2⟩, by omega⟩

/-- The sum of two chains with multiplicities `0` or `1` contains exactly the `X` of the column
`c` and the `O` of `p` once exactly when one of them contains that `X`, one of them contains that
`O`, and they contain nothing else of the kind. -/
theorem throughCond_add_single {p : Fin n} {ch₁ ch₂ : Fin n × Fin n → ℤ}
    (h₁ : ∀ q, ch₁ q = 0 ∨ ch₁ q = 1) (h₂ : ∀ q, ch₂ q = 0 ∨ ch₂ q = 1) (c : Fin n) :
    G.ThroughCond p (Pi.single c 1) (ch₁ + ch₂) ↔
      (G.ThroughCond p (Pi.single c 1) ch₁ ∧ G.ChainCond {p} 0 ch₂) ∨
        (G.ChainCond {p} 0 ch₁ ∧ G.ThroughCond p (Pi.single c 1) ch₂) ∨
          (G.ChainCond {p} (Pi.single c 1) ch₁ ∧ G.ThroughCond p 0 ch₂) ∨
            (G.ThroughCond p 0 ch₁ ∧ G.ChainCond {p} (Pi.single c 1) ch₂) := by
  have hX : (fun i => (ch₁ + ch₂) (i, G.X i)) = Pi.single c 1 ↔
      ((fun i => ch₁ (i, G.X i)) = Pi.single c 1 ∧ (fun i => ch₂ (i, G.X i)) = 0) ∨
        ((fun i => ch₁ (i, G.X i)) = 0 ∧ (fun i => ch₂ (i, G.X i)) = Pi.single c 1) := by
    have h := chainCond_add_single (G := G) (Z := ∅) h₁ h₂ c
    simpa only [ChainCond, Finset.notMem_empty, false_imp_iff, implies_true, and_true] using h
  have hO : (ch₁ + ch₂) (p, G.O p) = ch₁ (p, G.O p) + ch₂ (p, G.O p) := rfl
  have hs : ∀ ch : Fin n × Fin n → ℤ,
      (∀ i ∈ ({p} : Finset (Fin n)), ch (i, G.O i) = 0) ↔ ch (p, G.O p) = 0 := fun ch => by
    simp only [Finset.mem_singleton, forall_eq]
  unfold ThroughCond ChainCond
  rw [hX, hO, hs, hs]
  have e1 := h₁ (p, G.O p)
  have e2 := h₂ (p, G.O p)
  constructor
  · rintro ⟨⟨hx1, hx2⟩ | ⟨hx1, hx2⟩, hO⟩
    · rcases e1 with e1 | e1
      · exact Or.inr (Or.inr (Or.inl ⟨⟨hx1, e1⟩, hx2, by omega⟩))
      · exact Or.inl ⟨⟨hx1, e1⟩, hx2, by omega⟩
    · rcases e1 with e1 | e1
      · exact Or.inr (Or.inl ⟨⟨hx1, e1⟩, hx2, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨⟨hx1, e1⟩, hx2, by omega⟩))
  · rintro (⟨⟨hx1, hO1⟩, hx2, hO2⟩ | ⟨⟨hx1, hO1⟩, hx2, hO2⟩ | ⟨⟨hx1, hO1⟩, hx2, hO2⟩ |
      ⟨⟨hx1, hO1⟩, hx2, hO2⟩)
    · exact ⟨Or.inl ⟨hx1, hx2⟩, by omega⟩
    · exact ⟨Or.inr ⟨hx1, hx2⟩, by omega⟩
    · exact ⟨Or.inl ⟨hx1, hx2⟩, by omega⟩
    · exact ⟨Or.inr ⟨hx1, hx2⟩, by omega⟩

/-- The row above the horizontal circle `i` contains the `X` and the `O` of that row only. -/
theorem throughCond_hAnnulus (hn : 2 ≤ n) (p : Fin n) (v : Fin n → ℤ) (i : Fin n) :
    G.ThroughCond p v (hAnnulus i (finRotate n i)) ↔
      v = Pi.single (G.X.symm i) 1 ∧ G.O p = i := by
  unfold ThroughCond
  simp only [hAnnulus_finRotate_apply hn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h1]
      funext j
      rw [Pi.single_apply]
      exact if_congr (Equiv.eq_symm_apply G.X).symm rfl rfl
    · by_contra h
      rw [if_neg h] at h2
      exact zero_ne_one h2
  · rintro ⟨rfl, h2⟩
    refine ⟨?_, by rw [if_pos h2]⟩
    funext j
    rw [Pi.single_apply]
    exact if_congr (Equiv.eq_symm_apply G.X).symm rfl rfl

/-- The column to the right of the vertical circle `i` contains the `X` and the `O` of that
column only. -/
theorem throughCond_vAnnulus (hn : 2 ≤ n) (p : Fin n) (v : Fin n → ℤ) (i : Fin n) :
    G.ThroughCond p v (vAnnulus i (finRotate n i)) ↔ v = Pi.single i 1 ∧ p = i := by
  unfold ThroughCond
  simp only [vAnnulus_finRotate_apply hn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h1]
      funext j
      rw [Pi.single_apply]
    · by_contra h
      rw [if_neg h] at h2
      exact zero_ne_one h2
  · rintro ⟨rfl, h2⟩
    refine ⟨?_, by rw [if_pos h2]⟩
    funext j
    rw [Pi.single_apply]

end Diagram

end Grid
