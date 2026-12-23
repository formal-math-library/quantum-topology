/-
The transfer of a covering on integral chains and on chains with coefficients in any object.
-/
import Canon.Published2.Covering.Transfer
import Canon.Published3.Covering.Transfer

/-!
# The transfer on integral chains

The transfer of a finite-sheeted covering on chains with coefficients in an object of a preadditive
category is that on integral chains: an integral chain `∑ cᵢ σᵢ` of the base gives the morphism
`∑ cᵢ ισᵢ` of the coefficient object to the chains, and the transfer of the first gives that of the
second.
-/

open AlgebraicTopology CategoryTheory Limits Simplicial

universe w v u

namespace Published2.Covering

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {E X : Type w} [TopologicalSpace E] [TopologicalSpace X]

/-- The transfers on chains with any coefficients are given by the transfer on integral chains. -/
theorem linearCombination_ι_chainTransfer (A : C) {p : C(E, X)} (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (n : ℕ) (c : singularChain X n) :
    Finsupp.linearCombination ℤ
        (fun τ => (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := A) τ)
        (Published3.chainTransfer p n c) =
      Finsupp.linearCombination ℤ
        (fun σ => (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := A) σ) c ≫
        (transferChain A (p := TopCat.ofHom p) hp hfin).f n := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, map_add, h, h', Preadditive.add_comp]
  | single σ m =>
    have hσ : (Published3.simplexLifts p σ).Finite :=
      finite_simplex_lifts (p := TopCat.ofHom p) hp hfin σ
    have h : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := A) σ ≫
        (transferChain A (p := TopCat.ofHom p) hp hfin).f n =
        ∑ τ ∈ hσ.toFinset, (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex τ := Sigma.ι_desc _ _
    rw [Published3.chainTransfer, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,
      Preadditive.zsmul_comp, h, map_smul, finsum_mem_eq_finite_toFinset_sum _ hσ, map_sum]
    simp

end Published2.Covering
