/-
The graph algebra of a ciliated graph is the algebra on a tensor power of the coend.
-/
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.Supplements.FockRosly.TurnedPower
import Canon.Lemmas.FurtherNotions.FockRosly.Twist
import Canon.Models.FurtherNotions.FockRosly.BackwardsPattern

/-!
# The graph algebra on a tensor power of the coend

The graph algebra of an oriented ciliated graph is given by generators and relations. Here it is
compared with the algebra on the tensor power `F ⊗ ⋯ ⊗ F`, with one factor for each edge, of the
coend `F` of the spaces `W* ⊗ W`: on each factor the product is that of `F`, and factors of two
edges pass each other by the crossings of the half-edges.

## Main results

* `FurtherNotions.exists_tensorPow_equiv_graphAlgebra`: for every ciliated graph, on the coend of the
  entries.
* `FurtherNotions.exists_algEquiv_patternAlgebra`: for a graph with one vertex, on every coend algebra
  in the category of representations. There it is the algebra of the gluing pattern.
-/

open PowerSeries CategoryTheory BraidedCategory TensorProduct QuantumGroup Combinatorics
  Combinatorics.CiliatedGraph FurtherTheory FurtherTheory.FockRosly FurtherTheory.HadicRep
  GluingPattern Supplements.FockRosly FurtherNotions.FockRosly

namespace FurtherNotions

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  (Λ : AddSubgroup (Module.Dual ℂ 𝔥)) (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
  (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

attribute [local instance] rMatrixBraided

open Classical in
/-- **The graph algebra is a tensor power of the coend**: for every numbering `e` of the edges,
`FurtherNotions.graphAlgebra` is the tensor power of the coend of the spaces `W* ⊗ W` with the product
in which the factors of two edges cross as their half-edges do and those of one edge are multiplied.
The quantum group of the gauge group acts on it as on a tensor product of representations. -/
theorem exists_tensorPow_equiv_graphAlgebra {V H : Type} [Finite V] [Finite H]
    (Γ : CiliatedGraph V H) {S : Set H} (hS : Γ.IsOrientation S) {n : ℕ} (σ : Fin n ≃ S)
    {e : ℕ → H} (he : ∀ i : Fin n, e i = σ i) :
    ∃ Ψ : (tensorPow (coendModule Λ B α) n : ModuleCat ℂ⟦X⟧) ≃ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α,
      (∀ x y, Ψ ((tensorPowMul (fun i => ModuleCat.ofHom (edgeMul Γ (e i)))
        (fun i j => ModuleCat.ofHom (edgeSwap Γ (e j) (e i))) n).hom (x ⊗ₜ y)) = Ψ x * Ψ y) ∧
      ∀ W : ℕ → HadicWeightRep Λ B α, IsEquivariant (graphAlgebra Γ hS Λ B α).op
        (entryPower Γ e W n) (Ψ.toLinearMap ∘ₗ entryPowerIncl Γ e W n) := by
  obtain ⟨θ, hθ⟩ := exists_isTwist Λ B α
  exact (exists_equivariantEquiv_tensorPow hS (isRMatrixBraiding_braiding Λ B α) hθ σ he).imp
    fun Ψ h => ⟨h.1, h.2.1⟩

/-- **The graph algebra of a graph with one vertex is the algebra of its gluing pattern**: for every
gluing pattern `P` and every coend algebra `F` of the category of representations, braided by the
R-matrix, `FurtherNotions.graphAlgebra` of the graph whose half-edges are the feet of `P`, from the last
to the first, is the algebra of `P` on the tensor power of `F`. The generators of the quantum group
at the vertex, on the left, act as in that category. -/
theorem exists_algEquiv_patternAlgebra {n : ℕ} (P : GluingPattern n)
    (F : CoendAlgebra (HadicRep Λ B α)) :
    ∃ Φ : graphAlgebra (backwardsGraph P) (isOrientation_backwards P) Λ B α ≃ₐ[ℂ⟦X⟧]
        HadicRepAlgebra.ofMon (P.algebra F),
      ∀ g a, Φ (gaugeOp (isOrientation_backwards P) (atFactor () g) a) =
        (HadicRepAlgebra.ofMon (P.algebra F)).op g (Φ a) := by
  obtain ⟨θ, hθ⟩ := exists_isTwist Λ B α
  exact (FurtherNotions.FockRosly.exists_algEquiv_backwards P F hθ
    (isRMatrixBraiding_braiding Λ B α)).imp fun _ h => h.2

end FurtherNotions
