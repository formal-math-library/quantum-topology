import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint

/-!
# Chains with roots over outputs of base kind

An output of base kind has no run of steps, so a chain over it has exactly one system of square
roots: the chains with roots there are the chains, which are the tuples.

## Main results

* `LanglandsTheory.existsUnique_rooted_of_isHecke_eq_false`: one system of roots on each chain.
-/

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **Over a base output the roots are no data**: a chain is that of exactly one chain with
roots. -/
theorem existsUnique_rooted_of_isHecke_eq_false (B : ChainPoint.{u, w} X (hopfGroup k H))
    (hB : (colour B.operation).isHecke = false) :
    ∃! A : RootedChainPoint.{u, w} k H X, A.chain = B := by
  have hD : RootSet B.operation → False := fun D => Bool.false_ne_true (hB.symm.trans D.isHecke)
  have : IsEmpty (RootSet B.operation) := ⟨hD⟩
  refine ⟨{ chain := B
            root := fun D => (hD D).elim
            invertible := fun D => (hD D).elim
            square := fun D => (hD D).elim
            square_bijective := fun D => (hD D).elim
            mul := fun {D₁} _ _ _ => (hD D₁).elim
            mul_bijective := fun {D₁} _ _ _ => (hD D₁).elim
            square_mul := fun {D₁} _ _ _ => (hD D₁).elim
            mul_mul := fun {D₁} _ _ _ _ _ _ _ _ _ => (hD D₁).elim
            mul_swap := fun {D₁} _ _ _ _ => (hD D₁).elim }, rfl, fun A hA => ?_⟩
  obtain ⟨C, r, i, s, sb, m, mb, sm, mm, ms⟩ := A
  obtain rfl : C = B := hA
  obtain rfl : r = fun D => (hD D).elim := funext isEmptyElim
  obtain rfl : s = fun D => (hD D).elim := funext isEmptyElim
  simp only [RootedChainPoint.mk.injEq, heq_eq_eq, true_and]
  funext D₁
  exact isEmptyElim D₁

end LanglandsTheory
