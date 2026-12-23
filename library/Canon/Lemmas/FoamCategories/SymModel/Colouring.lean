/-
Colourings of label sequences by pigments, and the weights of the two sides of a vertex.
-/
import Canon.Lemmas.FoamCategories.SymModel.PathState
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Colourings of label sequences

A colouring of a sequence of labels by `n` pigments gives every label `a` a set of `a` pigments.
At a merge the thick edge carries the disjoint union of the two thin ones, so a colouring passes
a vertex exactly when those two sets are disjoint; this is why a label beyond `n` has no
colouring.

* `FoamCat.SymModel.Colours`: colourings of a sequence, as lists.
* `FoamCat.SymModel.MergeStep`, `FoamCat.SymModel.SplitStep`: passing a vertex.
* `FoamCat.SymModel.discriminant`: the product of the differences of two sets of pigments.
-/

namespace FoamCat.SymModel

variable {n : ℕ}

/-- A colouring of the sequence `l`: a list of sets of pigments, of the sizes `l`. -/
def Colours (l : List ℕ) (c : List (Finset (Fin n))) : Prop :=
  c.map Finset.card = l

/-- Two disjoint sets at the places `p`, `p + 1`, neither empty, are replaced by their union. -/
def MergeStep (p : ℕ) (c c' : List (Finset (Fin n))) : Prop :=
  ∃ pre A B post, pre.length = p ∧ Disjoint A B ∧ (0 < A.card ∧ 0 < B.card) ∧
    c = pre ++ [A, B] ++ post ∧ c' = pre ++ [A ∪ B] ++ post

/-- A set at the place `p` is replaced by a part of size `a` and the rest, neither empty. -/
def SplitStep (p a : ℕ) (c c' : List (Finset (Fin n))) : Prop :=
  ∃ pre A B post, pre.length = p ∧ Disjoint A B ∧ 0 < a ∧ A.card = a ∧ 0 < B.card ∧
    c = pre ++ [A ∪ B] ++ post ∧ c' = pre ++ [A, B] ++ post

section Discriminant

variable {C : Type*} [CommRing C] (x : Fin n → C)

/-- The product of the differences of the pigments of `A` and of `B`. -/
def discriminant (A B : Finset (Fin n)) : C :=
  ∏ i ∈ A, ∏ j ∈ B, (x i - x j)

/-- The discriminant of a union on the left. -/
theorem discriminant_union_left {A B : Finset (Fin n)} (h : Disjoint A B) (D : Finset (Fin n)) :
    discriminant x (A ∪ B) D = discriminant x A D * discriminant x B D :=
  Finset.prod_union h

/-- The discriminant of a union on the right. -/
theorem discriminant_union_right {A B : Finset (Fin n)} (h : Disjoint A B) (D : Finset (Fin n)) :
    discriminant x D (A ∪ B) = discriminant x D A * discriminant x D B := by
  simp only [discriminant, Finset.prod_union h, Finset.prod_mul_distrib]

/-- Exchanging the two sets costs the sign `(-1) ^ (|A| |B|)`. -/
theorem discriminant_swap (A B : Finset (Fin n)) :
    discriminant x B A = (-1) ^ (A.card * B.card) * discriminant x A B := by
  rw [discriminant, discriminant, Finset.prod_comm, pow_mul', ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

/-- Distinct pigments have non-zero discriminants. -/
theorem discriminant_ne_zero [IsDomain C] (hx : Function.Injective x) {A B : Finset (Fin n)}
    (h : Disjoint A B) : discriminant x A B ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hi => Finset.prod_ne_zero_iff.2 fun _ hj =>
    sub_ne_zero.2 fun e => Finset.disjoint_left.1 h hi (hx e ▸ hj)

/-- Sets sharing a pigment have discriminant zero. -/
theorem discriminant_eq_zero {A B : Finset (Fin n)} (h : ¬ Disjoint A B) :
    discriminant x A B = 0 := by
  obtain ⟨i, hA, hB⟩ := Finset.not_disjoint_iff.1 h
  exact Finset.prod_eq_zero hA (Finset.prod_eq_zero hB (sub_self _))

end Discriminant

end FoamCat.SymModel
