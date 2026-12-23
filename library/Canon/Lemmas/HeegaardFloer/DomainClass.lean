/-
The homology class of a periodic domain closed by the attaching discs.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.Bordism.PoincareDualityMap

/-!
# The homology class of a periodic domain

A periodic domain `φ` of a pointed Heegaard diagram of a closed oriented three-manifold `M` has a
class `H(φ)` in `H₂(M; ℤ)`: its boundary runs along the attaching circles, and copies of the
attaching discs close it (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Section 2.5).

## Main definitions

* `HeegaardFloer.HasChainMultiplicity S ζ c p m`: the chain `c` on the surface `S` has the
  multiplicity `m` at the point `p`.
* `HeegaardFloer.IsDomainClass o H₁ H₂ α β φ h`: the class `h` is `H(φ)`.
-/

open scoped Manifold ContDiff
open Set Manifold AlgebraicTopology

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] {g : ℕ}

/-- The chain `c` on the surface `S` has the multiplicity `m` at the point `p` of `S`, for the
orientation of `S` by the fundamental cycle `ζ`: in `S` it is homologous to `m ζ` relative to the
complement of `p`. -/
def HasChainMultiplicity (S : Set M) (ζ c : singularChain M 2) (p : M) (m : ℤ) : Prop :=
  ∃ w ∈ singularChainsIn M S 3, ∃ u ∈ singularChainsIn M (S \ {p}) 2,
    singularChainBoundary M 3 w = c - m • ζ - u

open HasChernPairing Manifold3 in
/-- The class `h` in `H₂(M; ℤ)` is the class `H(φ)` of the periodic domain `φ`: it is the class of
a cycle `c + d₁ + d₂`, where `c` is a chain on the Heegaard surface that has the multiplicity
`φ p` at every point `p` off the circles, `d₁` is a chain on discs in `H₁` with the boundary
circles `α i`, and `d₂` one on discs in `H₂` with the boundary circles `β i`.  The surface is
oriented as the boundary of `H₁`: the part `m₁` in `H₁` of a fundamental cycle `m₁ + m₂` of `M` has
as its boundary a fundamental cycle of the surface. -/
def IsDomainClass [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (φ : M → ℤ) (h : (singularHomologyB ℤ 2).obj (TopCat.of M)) :
    Prop :=
  ∃ (F₁ F₂ : Fin g → Metric.closedBall (0 : ℂ) 1 → M) (m₁ m₂ : singularChain M 3)
    (c d₁ d₂ : singularChain M 2),
    IsDiscSystem H₁ H₂ α F₁ ∧ IsDiscSystem H₂ H₁ β F₂ ∧
    m₁ ∈ singularChainsIn M H₁ 3 ∧ m₂ ∈ singularChainsIn M H₂ 3 ∧
    IsFundamentalCycle o (m₁ + m₂) ∧
    c ∈ singularChainsIn M (H₁ ∩ H₂) 2 ∧
    (∀ p ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β),
      HasChainMultiplicity (H₁ ∩ H₂) (singularChainBoundary M 3 m₁) c p (φ p)) ∧
    d₁ ∈ singularChainsIn M (⋃ i, range (F₁ i)) 2 ∧
    d₂ ∈ singularChainsIn M (⋃ i, range (F₂ i)) 2 ∧
    singularChainBoundary M 2 (c + d₁ + d₂) = 0 ∧
    h = cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm (c + d₁ + d₂))

end HeegaardFloer
