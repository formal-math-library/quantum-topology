import Canon.Lemmas.StatementNotions.BorderedKnot.ClosingHomotopy

/-!
# A type D structure closed up by the terminal module

The official complex of a type D structure over the last line is its tensor product with the
terminal module, over `F[v]`. Some proofs multiply the generators at the outer state by `v`. Then
all coefficients are even in `v`, and they read the complex over `F[v ^ 2]`.
-/

noncomputable section

open Polynomial

namespace Published3.Links.ClosedUpComplex

open BorderedKnot BorderedKnot.SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {S : Finset ℕ}

/-- The power of `v` by which the generator of the terminal module at a state is multiplied: none at
the middle interval and the first at the outer one. -/
def scaling (x : {x : IdemState 2 1 // IsTerminalState S x}) : ℕ :=
  if x.1.1 = {1} then 0 else 1

/-- The product of a multiplied generator with a pure element. -/
theorem scaling_uvAct (hS : S = {1} ∨ S = {2}) (x y : {x : IdemState 2 1 // IsTerminalState S x})
    (p : PureElement 2 1 S) :
    X ^ scaling y * expand (ZMod 2) 2 (UVRing.onV (uvAct S x p y)) =
      X ^ scaling x * terminalAct S x p y := by
  by_cases hc : p.left = x.1 ∧ p.right = y.1 ∧ p.gens = ∅ ∧ p.weight (terminalUp S) = 0
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    have hpar := weight_down_mod_two hS p (h1 ▸ x.2) (h2 ▸ y.2)
    rw [h1, h2] at hpar
    have hV : UVRing.onV UVRing.V = X := by simp [UVRing.onV, UVRing.V]
    rw [uvAct, if_pos ⟨h1, h2, h3, h4⟩, terminalAct, dif_pos ⟨h1, h2 ▸ y.2, h3, h4⟩,
      show (⟨p.right, h2 ▸ y.2⟩ : {x : IdemState 2 1 // IsTerminalState S x}) = y from
        Subtype.ext h2, Finsupp.single_eq_same, map_pow, hV, map_pow, expand_X, ← pow_mul,
      ← pow_add, ← pow_add]
    refine congrArg _ ?_
    have hx := x.2
    have hy := y.2
    unfold IsTerminalState at hx hy
    unfold scaling uvExp
    by_cases h5 : x.1.1 = {1} <;> by_cases h6 : y.1.1 = {1}
    · simp only [h5, h6, if_true] at hpar ⊢
      omega
    · simp only [h5, h6, if_true, if_false, Ne.symm h6] at hpar ⊢
      omega
    · simp only [h5, h6, if_true, if_false] at hpar ⊢
      omega
    · rw [(hx.resolve_left h5).trans (hy.resolve_left h6).symm, if_pos rfl] at hpar
      simp only [h5, h6, if_false] at hpar ⊢
      omega
  · rw [uvAct, if_neg hc, map_zero, map_zero, mul_zero, terminalAct]
    split
    · rename_i hc'
      rw [Finsupp.single_eq_of_ne fun e => hc ⟨hc'.1, (congrArg Subtype.val e).symm, hc'.2.2⟩,
        mul_zero]
    · rw [Finsupp.zero_apply, mul_zero]

/-- The product of a multiplied generator with an element of the algebra. -/
theorem scaling_uvActOn (hS : S = {1} ∨ S = {2})
    (x y : {x : IdemState 2 1 // IsTerminalState S x}) (u : SliceAlgebra 2 1 S) :
    X ^ scaling y * expand (ZMod 2) 2 (UVRing.onV (uvActOn S x u y)) =
      X ^ scaling x * (terminalModule S hS).actOn x u y := by
  induction u using induction_linear with
  | zero => simp [uvActOn]
  | add u u' hu hu' =>
    simp only [uvActOn] at hu hu' ⊢
    rw [map_add, map_add, map_add, map_add, mul_add, hu, hu', Finsupp.add_apply, mul_add]
  | single p r =>
    rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl
    · simp [uvActOn]
    · rw [one_smul, uvActOn, DifferentialModule.actOn_basisElem, extend_basisElem]
      exact scaling_uvAct hS x y p

/-- **The closed up complex.** The complex of the proofs has the basis of the official one, each
basis vector multiplied by `v` when its state is the outer one, and its variable is `v ^ 2`: this
multiplication turns the coefficients and the gradings of one complex into those of the other. -/
theorem closeUpV_agreement (hS : S = {1} ∨ S = {2}) (M : DAOperations 2 1 S 0 0 ∅) :
    (∀ p : ClosedGen M, (closeUpV M).maslov p = (closeUp hS M).maslov p ∧
      (closeUpV M).alexander p = (closeUp hS M).alexander p + scaling p.1.1 / 2) ∧
    ∀ p q : ClosedGen M, X ^ scaling q.1.1 * expand (ZMod 2) 2 ((closeUpV M).coefficient p q) =
      X ^ scaling p.1.1 * (closeUp hS M).coefficient p q := by
  refine ⟨fun p => ⟨(zero_add _).symm, ?_⟩, fun p q => scaling_uvActOn hS _ _ _⟩
  show uvAlexander S p.1.1 + M.alexander p.1.2 = 0 + M.alexander p.1.2 + _
  unfold uvAlexander scaling
  split_ifs <;> push_cast <;> ring

end Published3.Links.ClosedUpComplex
