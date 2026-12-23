/-
Permutations of coloured variables as diagrams of strands, and the divided difference of a block.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Crossing
import Canon.Lemmas.QuantumGroup.Positivity.Operators.DemazureBlock
import Canon.Lemmas.QuantumGroup.Positivity.Operators.FormExpansion
import Canon.Published3.KLR.PermutationDiagram
import Canon.Published3.NilHecke.PermutationOperator

/-!
# Operators between words and diagrams of strands

The operators between words of coloured variables in `QuantumGroup.PositivityRoute` are indexed by
permutations: their layouts are the diagrams with the fewest crossings, their degrees are those of
the diagrams, and the longest divided difference of a block of variables is the divided difference
operator of the longest permutation of these variables.

## Main results

* `Published3.Links.PositivityOperators.isLayout_iff_isMinimalDiagram`
* `Published3.Links.PositivityOperators.permDegree_eq_diagramDegree`
* `Published3.Links.PositivityOperators.blockLong_mul_rename`
-/

noncomputable section

open MvPolynomial MvPolynomial.Schubert QuantumGroup QuantumGroup.PositivityRoute KLRAlgebra

namespace Published3.Links.PositivityOperators

/-- **The layouts** of coloured variables are the diagrams with the fewest crossings. -/
theorem isLayout_iff_isMinimalDiagram {n : ℕ} {J : Type*} [LinearOrder J] {c : Fin (n + 1) → J}
    {p : Equiv.Perm (Fin (n + 1))} : Young.IsLayout c p ↔ KLR.IsMinimalDiagram c p :=
  forall₂_congr fun _ _ => imp.swap

/-- **The degree** of a permutation of variables that are placed in two words is the degree of the
diagram from the places in the first word to those in the second. -/
theorem permDegree_eq_diagramDegree {I X : Type*} [Fintype X] (C : CartanDatum I) {n : ℕ}
    (c : X → I) (p p' : X ≃ Fin n) (u : Equiv.Perm X) :
    permDegree C c p p' u =
      KLR.diagramDegree C.pairing (c ∘ p.symm) (p.symm.trans (u.trans p')) := by
  rw [permDegree, KLR.diagramDegree, Finset.sum_filter, Fintype.sum_prod_type, ← p.sum_comp]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => ?_)
  rw [← p.sum_comp]
  simp

section Block

variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ] {n : ℕ}

/-- The divided differences of a block act on the polynomials in the variables of the block. -/
theorem blockCross_rename (g : Fin n ↪ σ) (a : ℕ) (f : MvPolynomial (Fin n) R) :
    blockCross g a (rename g f) = rename g (blockCross (.refl _) a f) := by
  by_cases h : a + 1 < n
  · rw [blockCross_apply g h, blockCross_apply _ h]
    refine Soergel.demazure_eq_of_mul_eq (block_ne g _ _ (Nat.lt_succ_self a).ne) ?_
    have e := congrArg (rename g) (Soergel.demazure_spec (⟨a, by omega⟩ : Fin n) ⟨a + 1, h⟩ f)
    rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename] at e
    rw [rename_rename]
    refine e.trans (congrArg (fun s => rename g f - rename s f) (funext fun z => ?_))
    exact g.injective.map_swap _ _ _
  · simp [blockCross, h]

/-- The longest divided difference of a block acts on the polynomials in the variables of the
block. -/
theorem nilLong_blockCross_rename (g : Fin n ↪ σ) (m : ℕ) (f : MvPolynomial (Fin n) R) :
    nilLong (blockCross g) m (rename g f) =
      rename g (nilLong (blockCross (.refl _)) m f) := by
  have hc : ∀ j f, nilCyc (blockCross g) j (rename g f) =
      rename g (nilCyc (blockCross (k := R) (.refl _)) j f) := fun j f => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [nilCyc_succ, nilCyc_succ, Module.End.mul_apply, ih, blockCross_rename]
      rfl
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [nilLong_succ, nilLong_succ, Module.End.mul_apply, hc, ih]
    rfl

variable [IsDomain R]

/-- The longest divided difference of all variables is a product of as many divided differences as
there are pairs of variables. -/
theorem exists_word (m : ℕ) (hm : m ≤ n + 1) : ∃ l : List (Fin n), l.length = m.choose 2 ∧
    nilLong (blockCross (k := R) (.refl (Fin (n + 1)))) m = (l.map (divDiff R)).prod := by
  have hc : ∀ j ≤ n, ∃ l : List (Fin n), l.length = j ∧
      nilCyc (blockCross (k := R) (.refl (Fin (n + 1)))) j = (l.map (divDiff R)).prod := by
    intro j hj
    induction j with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ j ih =>
      obtain ⟨l, h, e⟩ := ih (by omega)
      refine ⟨⟨j, by omega⟩ :: l, by rw [List.length_cons, h], ?_⟩
      rw [nilCyc_succ, e, List.map_cons, List.prod_cons]
      refine congrArg (· * _) (LinearMap.ext fun f => ?_)
      rw [blockCross_apply _ (by omega), Young.divDiff_eq_demazure]
      rfl
  induction m with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ m ih =>
    obtain ⟨l, h, e⟩ := ih (by omega)
    obtain ⟨l', h', e'⟩ := hc m (by omega)
    refine ⟨l ++ l', ?_, ?_⟩
    · rw [List.length_append, h, h', Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
    · rw [nilLong_succ, e, e', List.map_append, List.prod_append]

/-- The longest divided difference of all variables is that of the longest permutation. -/
theorem blockLong_refl :
    blockLong (k := R) (.refl (Fin (n + 1))) = divDiffOfPerm R Fin.revPerm := by
  obtain ⟨l, hl, e⟩ := exists_word (R := R) (n := n) (n + 1) le_rfl
  have h0 : (l.map (divDiff R)).prod ≠ 0 := fun h => by
    obtain ⟨ι, _, _, u, v, -, -, hs, -⟩ := (isNilHecke_block (k := R)
      (.refl (Fin (n + 1)))).exists_dual_bases (fun _ => ⊤) 0 trivial
        (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial) le_rfl
    rw [e, h] at hs
    simp at hs
  have hr : Equiv.Perm.coxeterLength n (l.map (Equiv.Perm.coxeterGen n)).prod = l.length := by
    by_contra h
    exact h0 (prod_eq_zero R n (hGenMul n) (hDesc2 n) (hDesc3 n) l h)
  rw [blockLong, e, prod_eq_divDiffOfPerm R n (hGenMul n) (hDesc2 n) (hDesc3 n) l hr]
  refine congrArg _ (eq_revPerm_of_inversionCount n _ ?_)
  rw [← hLenInv n, hr, hl, pairCount, Finset.card_filter, Fintype.sum_prod_type_right,
    Nat.choose_two_right, ← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range fun i => i]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- **The longest divided difference of a block** of variables is linear over the polynomials that
are symmetric in the block, and on the polynomials in its variables it is the divided difference
operator of the longest permutation. -/
theorem blockLong_mul_rename (g : Fin (n + 1) ↪ σ) {p : MvPolynomial σ R}
    (hp : IsBlockSymmetric g p) (f : MvPolynomial (Fin (n + 1)) R) :
    blockLong g (p * rename g f) =
      p * rename g (permutationDividedDifference R Fin.revPerm f) := by
  rw [blockLong_mul g hp, blockLong, nilLong_blockCross_rename]
  exact congrArg (fun F : Module.End R _ => p * rename g (F f)) blockLong_refl

end Block

end Published3.Links.PositivityOperators
