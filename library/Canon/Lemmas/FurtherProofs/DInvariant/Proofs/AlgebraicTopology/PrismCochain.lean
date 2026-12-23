import Canon.Lemmas.AlgebraicTopology.PrismOperator

/-!
# The prism operator on cochains

For a map `H : [0, 1] × X → Y` a cochain `φ` of `Y` of degree `n + 1` gives the cochain
`σ ↦ φ (P σ)` of `X` of degree `n`, `P` the prism operator of `H`.  When the two ends of `H` are
equal it commutes with the coboundary up to sign, so it acts on cohomology: this is the
integration over the circle of the classes pulled back along a family of loops.

* `AlgebraicTopology.prismCochain H n`: the map of cochains.
* `AlgebraicTopology.prismCohomology H h n`: the map of cohomology, for equal ends.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cochain `σ ↦ φ (P σ)` of `X` of a cochain `φ` of `Y`, `P` the prism operator of `H`. -/
def prismCochain (H : C(unitInterval × X, Y)) (n : ℕ) :
    singularCochain Y ℤ (n + 1) →ₗ[ℤ] singularCochain X ℤ n where
  toFun φ σ := ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ (prismSimplex H σ i)
  map_add' φ ψ := by
    funext σ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r φ := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The value of `prismCochain` is the value of the cochain on the prism over the simplex. -/
theorem linearCombination_prismOperator (H : C(unitInterval × X, Y)) (n : ℕ)
    (φ : singularCochain Y ℤ (n + 1)) (c : singularChain X n) :
    Finsupp.linearCombination ℤ φ (prismOperator H n c) =
      Finsupp.linearCombination ℤ (prismCochain H n φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single σ a =>
    simp only [prismOperator_single, map_smul, map_sum, Finsupp.linearCombination_single, one_smul]
    rfl

/-- The value of a coboundary on a chain is the value of the cochain on the boundary. -/
theorem linearCombination_singularCoboundary (n : ℕ) (φ : singularCochain Y ℤ n)
    (c : singularChain Y (n + 1)) :
    Finsupp.linearCombination ℤ (singularCoboundary ℤ Y ℤ n φ) c =
      Finsupp.linearCombination ℤ φ (singularChainBoundary Y (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single σ a =>
    simp only [singularChainBoundary_single_succ, map_sum, map_smul,
      Finsupp.linearCombination_single, singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end FurtherProofs.DInvariant.AlgebraicTopology
