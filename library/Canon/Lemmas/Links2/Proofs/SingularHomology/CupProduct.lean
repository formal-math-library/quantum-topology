/-
Cup products of cochains: the products of the proofs are the official one.
-/
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Bridge.Proofs.Spin.Signature
import Canon.Lemmas.Links2.Proofs.Cohomology.CupPairing
import Canon.Other.Proofs.Lemmas.Topology.CupCochain

/-!
# Cup products of real singular cochains

The proofs write a real singular cochain as a function on continuous maps from the standard
simplex, and have one cup product for cochains of degree one and one for cochains of degree two.
Read along the isomorphism `AlgebraicTopology.cochainOfOther`, both are the official cup product
`AlgebraicTopology.singularCupProduct`.  The bilinear forms that evaluate the second product on a
chain of degree four have the values of the official cup product on this chain and, for a relative
cycle, those of the official relative cup product of the classes.

## Main results

* `Published2.Links.SingularHomology.cochainOfOther_realCupCochain`: cochains of degree one.
* `Published2.Links.SingularHomology.cochainOfOther_cupTwoTwo`: cochains of degree two.
* `Published2.Links.SingularHomology.cupEvaluation_eq`, `relativeCupForm_eq`: the pairings.
-/

open AlgebraicTopology CategoryTheory Simplicial

namespace Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X]

/-- The face of a singular simplex along a map of vertices, as a continuous map. -/
private theorem comp_map_eq_toMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (h : ∀ i, f i = g.toOrderHom i) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (SingularSimplex.toMap σ).comp ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩ =
      SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map g.op σ) := by
  obtain rfl : f = g.toOrderHom := funext h
  exact ContinuousMap.ext fun t => (Manifold.IntersectionForm.toMap_map g σ t).symm

/-- The cup product of two real singular cochains of degree one in the proofs is the official cup
product, for every space and all cochains. -/
theorem cochainOfOther_realCupCochain (a b : Canon.SingularSimplex X 1 → ℝ) :
    cochainOfOther X 2 (Canon.realCupCochain a b) =
      singularCupProduct (TopCat.of X) (cochainOfOther X 1 a) (cochainOfOther X 1 b) :=
  funext fun σ => congrArg₂ (fun s t => a s * b t)
    (comp_map_eq_toMap _ _ (fun i => by fin_cases i <;> rfl) σ)
    (comp_map_eq_toMap _ _ (fun i => by fin_cases i <;> rfl) σ)

/-- The cup product of two real singular cochains of degree two in the proofs is the official cup
product, for every space and all cochains. -/
theorem cochainOfOther_cupTwoTwo (a b : Canon.SingularSimplex X 2 → ℝ) :
    cochainOfOther X 4 (Canon.cupTwoTwo a b) =
      singularCupProduct (TopCat.of X) (cochainOfOther X 2 a) (cochainOfOther X 2 b) :=
  funext fun σ => congrArg₂ (fun s t => a s * b t)
    (comp_map_eq_toMap _ _ (fun i => by fin_cases i <;> rfl) σ)
    (comp_map_eq_toMap _ _ (fun i => by fin_cases i <;> rfl) σ)

/-- The bilinear form `(a, b) ↦ ⟨a ⌣ b, z⟩` of the proofs on real singular cochains of degree two
takes the value on `z` of the official cup product, for every space and every chain of degree
four. -/
theorem cupEvaluation_eq (z : singularChain X 4) (a b : Canon.SingularSimplex X 2 → ℝ) :
    Canon.cupEvaluation (otherChainEquiv X 4 z) a b =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 (cochainOfOther X 2 a)
        (cochainOfOther X 2 b)) z := by
  refine (evalChain_otherChainEquiv (Canon.cupTwoTwo a b) z).trans ?_
  exact congrArg (fun χ => Finsupp.linearCombination ℤ χ z) <| funext fun σ =>
    congrArg₂ (fun s t => a s * b t)
      (comp_map_eq_toMap _ _ (fun i => by fin_cases i <;> rfl) σ)
      (comp_map_eq_toMap _ _ (fun i => by fin_cases i <;> rfl) σ)

/-- The bilinear form `(a, b) ↦ ⟨a ⌣ b, z⟩` of the proofs on the real singular cocycles of degree
two relative to `A` takes the value on `z` of the official relative cup product of the classes of
the cocycles, for every pair of spaces and every relative cycle of degree four. -/
theorem relativeCupForm_eq {A : Set X} {z : singularChain X 4}
    (hz : singularChainBoundary X (2 + 2) z ∈
      singularChainsIn X A (2 + 2 - 1) ⊔ singularChainsIn X A (2 + 2 - 1))
    (a b : Canon.relativeTwoCocycles A) :
    Canon.relativeCupForm A (otherChainEquiv X 4 z) a b =
      relativeCohomology.evalChain (n := 2 + 2) ℝ ℝ z (singularChainsIn_sup_le_union A A _ hz)
        (triadCupProduct (p := 2) (q := 2) (LinearMap.mul ℝ ℝ)
          (Cohomology.isOpen_preimage_union_self A) (Cohomology.isOpen_preimage_union_self A)
          (Submodule.Quotient.mk (relativeCocyclesOfOther A a))
          (Submodule.Quotient.mk (relativeCocyclesOfOther A b))) := by
  have h := evalChain_triadCupProduct_mk (p := 2) (q := 2) (LinearMap.mul ℝ ℝ)
    (Cohomology.isOpen_preimage_union_self A) (Cohomology.isOpen_preimage_union_self A)
    (relativeCocyclesOfOther A a) (relativeCocyclesOfOther A b) z hz
  rw [h]
  exact cupEvaluation_eq z a.1 b.1

end Published2.Links.SingularHomology
