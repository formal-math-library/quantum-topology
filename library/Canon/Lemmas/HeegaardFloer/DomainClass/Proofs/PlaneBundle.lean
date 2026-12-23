/-
The pairing of a periodic domain with a Spin^c structure is a value of the first Chern class of the
plane bundle transverse to a vector field of the structure.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.HeegaardFloer.DomainClass.Proofs.ChernPairing
import Canon.Lemmas.FurtherNotions.DirectionClass.Generator
import Canon.Lemmas.SeibergWitten.PlaneField.Tangent

/-!
# The pairing of a periodic domain with the first Chern class

Let `φ` be a periodic domain of a pointed Heegaard diagram of a closed oriented three-manifold and
let `u` be a vector field of the `Spin^c` structure `s`.  Ozsváth and Szabó pair the first Chern
class of `s`, that is of the oriented plane bundle orthogonal to `u`, with the class `H(φ)` of the
domain closed by the attaching discs.  This is the number of `HeegaardFloer.HasChernPairing`.

The plane bundle exists by `SeibergWitten.PlaneField.exists_transverse`.

## Main results

* `HeegaardFloer.hasChernPairing_iff_isChernClass`: the statement above.
-/

open AlgebraicTopology Manifold3 Module Set
open Manifold HeegaardFloer.HasChernPairing Metric ComparisonTheorems.FramingNumber
open scoped ContDiff
open Bundle hiding projection

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {g : ℕ} {H₁ H₂ : Set M}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β : Fin g → Circle → M} {w : Fin 1 → M}
  {φ : M → ℤ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

/-- **The pairing is the value of the first Chern class on the class of the domain.**  The cycle
`c + d₁ + d₂` is the periodic domain `φ` closed by attaching discs: the chain `c` of the surface,
oriented as the boundary of the part `m₁` in `H₁` of a fundamental cycle of the manifold, has the
multiplicity `φ p` at every point `p` off the circles, and `d₁` and `d₂` are chains on the discs.
The complex line bundle `V` is the bundle of the planes transverse to the vector field `u`, oriented
so that `u` and the plane give the orientation `o`, and `C` is its first Chern class.  Then
`⟨c₁(s), H(φ)⟩ = k` holds for the `Spin^c` structure `s` of `u` exactly when `k` is the value of `C`
on the cycle. -/
theorem hasChernPairing_iff_isChernClass
    (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hφ : IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) (range w) φ)
    {m₁ m₂ : singularChain M 3} (hm₁ : m₁ ∈ singularChainsIn M H₁ 3)
    (hm₂ : m₂ ∈ singularChainsIn M H₂ 3) (hm : IsFundamentalCycle o (m₁ + m₂))
    {c d₁ d₂ : singularChain M 2} (hc : c ∈ singularChainsIn M (H₁ ∩ H₂) 2)
    (hcφ : ∀ p ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β),
      ∃ v ∈ singularChainsIn M (H₁ ∩ H₂) 3, ∃ r ∈ singularChainsIn M ((H₁ ∩ H₂) \ {p}) 2,
        c = φ p • singularChainBoundary M 3 m₁ + singularChainBoundary M 3 v + r)
    {F₁ F₂ : Fin g → closedBall (0 : ℂ) 1 → M} (hF₁ : IsDiscSystem H₁ H₂ α F₁)
    (hF₂ : IsDiscSystem H₂ H₁ β F₂) (hd₁ : d₁ ∈ singularChainsIn M (⋃ i, range (F₁ i)) 2)
    (hd₂ : d₂ ∈ singularChainsIn M (⋃ i, range (F₂ i)) 2)
    (h₀ : singularChainBoundary M 2 (c + d₁ + d₂) = 0)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)))
    (hF : finrank ℂ F = 1) {J : ∀ x, V x →ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hJ : Continuous fun v : TotalSpace F V => (⟨v.1, J v.1 v.2⟩ : TangentBundle (𝓡 3) M))
    (hV : ∀ x (v : V x), v ≠ 0 → ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      ⇑b = ![u x, J x v, J x (Complex.I • v)] ∧
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {C : singularCocyclesB ℤ M ℤ 2} (hC : IsChernClass F V 1 (Submodule.Quotient.mk C)) {k : ℤ} :
    HasChernPairing o H₁ H₂ α β φ (VectorFieldClass.mk u hu) k ↔
      k = Finsupp.linearCombination ℤ C.1 (c + d₁ + d₂) := by
  have := hD.isHeegaardSplitting.connectedSpace
  obtain ⟨e, he, ho⟩ := FloerAnalysis.SpinPairing.exists_positive_frame o
  obtain ⟨μ, hμ⟩ := FurtherNotions.DirectionClass.exists_isSphereGenerator
  obtain ⟨m, rfl⟩ := singularCohomologyB.exists_mk_eq μ
  have hn (x : M) := SeibergWitten.PlaneField.exists_eq_smul_direction he (hu.2.1 x)
  let n := FurtherNotions.DirectionClass.directionMap he hus.continuous hu.2.1
  rw [hasChernPairing_iff_cappedDomain hD hφ hm₁ hm₂ hm hc hcφ hF₁ hF₂ hd₁ hd₂ h₀ he ho hu hus
    (n := n) hn (mem_singularCocycles.1 m.2) fun ζ hζ => hμ.linearCombination_eq_one hζ]
  have h1 := hC.unique (SeibergWitten.PlaneField.isChernClass_one_tangent hF he ho (n := n) hn hJ hV
    (c := Submodule.Quotient.mk m) fun m' ζ hm' hζ => by
      rw [← hm'] at hμ
      exact hμ.linearCombination_eq_one hζ)
  have h2 := (kronecker_mk_cycleClass_symm C _ h₀).symm.trans ((congrArg (fun x =>
    singularCohomologyB.kronecker ℤ M ℤ 2 x (cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm (c + d₁ + d₂)))) h1).trans
        (kronecker_mk_cycleClass_symm (singularCocycleMap ℤ ℤ 2 n m -
          singularCocycleMap ℤ ℤ 2 (SeibergWitten.PlaneField.antipode.comp n) m) _ h₀))
  rw [h2]
  rfl

end HeegaardFloer
