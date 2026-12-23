/-
A vertex for a structure with torsion Chern class is one of the minus flavour.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.OutputPair
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StepVectors
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.StepHomotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.HomotopyInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.MinusMaps

/-!
# Torsion structures have one kind of admissibility

A structure with torsion first Chern class pairs to zero with every periodic domain, so a weakly
admissible diagram is strongly admissible, and the same holds for the triples of triangle steps.
So a vertex of any flavour gives a vertex of the minus flavour, and maps of the minus complexes give
maps of the complexes of the flavour.

## Main definitions

* `FurtherProofs.FloerNaturality.minusVertex`: the vertex of the minus flavour.
* `FurtherProofs.FloerNaturality.minusUpper`, `FurtherProofs.FloerNaturality.minusLower`: the
  triangle steps.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopic_inFlavour`: homotopies pass to every flavour.
-/

open Set FloerAnalysis HeegaardFloer
open FloerTheory.TriangleEdges (isPointedHeegaardDiagram_carried)
open FloerAnalysis.FlavourLevels (HasFiniteSupport)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A torsion class pairs to zero with every domain. -/
private theorem eq_zero_of_hasChernPairing {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}
    (ht : HasTorsionChernClass o s) {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {φ : M → ℤ} {k : ℤ} (h : HasChernPairing o H₁ H₂ α β φ s k) : k = 0 := by
  obtain ⟨e, he, u, hu, θ, ho, hs, hu', hθ, hθ1, -, hk⟩ := h
  rw [ht e he u hu θ ho hs hu' hθ hθ1, mul_zero] at hk
  exact_mod_cast hk

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  (ht : HasTorsionChernClass X.orientation s)
include ht

/-- A diagram that is admissible for some flavour is strongly admissible. -/
theorem isAdmissibleFor_minus {D : AnalyticDiagram X.orientation} (h : D.IsAdmissibleFor f s) :
    D.IsAdmissibleFor .minus s := by
  refine ⟨fun _ => ?_, fun hm => absurd topLevel.2 hm⟩
  by_cases hm : (-1 : ℤ) ∈ f.levels
  · exact h.1 hm
  · intro φ hφ hne n hn
    obtain rfl : n = 0 := by
      have := eq_zero_of_hasChernPairing ht hn
      omega
    exact (h.2 hm φ hφ hne (by simpa using hn)).1

omit ht in
/-- A triple that is admissible for some flavour is strongly admissible, when all evaluations are
zero. -/
theorem isAdmissibleForPairings_minus {M : Type*} [TopologicalSpace M] {g : ℕ} {S : Set M}
    {A B C : Fin g → Circle → M} {z : M} {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop}
    (h₁ : ∀ {P k}, c₁ P k → k = 0) (h₂ : ∀ {P k}, c₂ P k → k = 0) (h₃ : ∀ {P k}, c₃ P k → k = 0)
    (h : IsAdmissibleForPairings S A B C z c₁ c₂ c₃ f) :
    IsAdmissibleForPairings S A B C z c₁ c₂ c₃ .minus := by
  intro P₁ P₂ P₃ hP₁ hP₂ hP₃ hne k₁ k₂ k₃ hk₁ hk₂ hk₃
  refine ⟨fun _ n hn => ?_, fun hm => absurd topLevel.2 hm⟩
  have H := h P₁ P₂ P₃ hP₁ hP₂ hP₃ hne k₁ k₂ k₃ hk₁ hk₂ hk₃
  have e₁ := h₁ hk₁
  have e₂ := h₂ hk₂
  have e₃ := h₃ hk₃
  by_cases hm : (-1 : ℤ) ∈ f.levels
  · exact H.1 hm n hn
  · obtain rfl : n = 0 := by omega
    exact (H.2 hm (by omega)).1

/-- The vertex of the minus flavour with the same diagram and path. -/
def minusVertex (n : FloerVertex X f s) : FloerVertex X .minus s where
  __ := n
  isAdmissible := isAdmissibleFor_minus ht n.isAdmissible

variable {n n' : FloerVertex X f s}

/-- A change of the upper circles in the minus flavour. -/
def minusUpper (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    UpperTriangleStep .minus s (minusVertex ht n).diagram (minusVertex ht n).path
      (minusVertex ht n').diagram (minusVertex ht n').path where
  __ := σ
  isAdmissible :=
    have ⟨_, ⟨ha, ha', _⟩, _, hc, hc', _⟩ := σ.isTripleDiagram
    σ.exists_isAdmissible_upper σ.isEquivalent
      (isPointedHeegaardDiagram_carried (fun i => (ha i).isEmbedding) (fun i => (hc i).isEmbedding)
        ha' hc' σ.inclusion_eq.1 σ.inclusion_eq.2 σ.bodies_eq σ.lower_eq σ.upper_eq)
      (isAdmissibleForPairings_minus (eq_zero_of_hasChernPairing ht) id
        (eq_zero_of_hasChernPairing ht) σ.isAdmissibleForPairings)

/-- A change of the lower circles in the minus flavour. -/
def minusLower (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    LowerTriangleStep .minus s (minusVertex ht n).diagram (minusVertex ht n).path
      (minusVertex ht n').diagram (minusVertex ht n').path where
  __ := σ
  isAdmissible :=
    have ⟨_, _, ⟨hb, hb', _⟩, hc, hc', _⟩ := σ.isTripleDiagram
    σ.exists_isAdmissible_lower σ.isEquivalent
      (isPointedHeegaardDiagram_carried (fun i => (hc i).isEmbedding) (fun i => (hb i).isEmbedding)
        hc' hb' σ.inclusion_eq.1 σ.inclusion_eq.2 σ.bodies_eq σ.lower_eq σ.upper_eq)
      (isAdmissibleForPairings_minus id (eq_zero_of_hasChernPairing ht)
        (eq_zero_of_hasChernPairing ht) σ.isAdmissibleForPairings)

/-- The counts of discs at a vertex have finite support. -/
theorem hasFiniteSupport_minusVertex (n : FloerVertex X f s) :
    HasFiniteSupport fun x y : n.diagram.spinGenerators s =>
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path x.1.1 y.1.1 :=
  hasFiniteSupport_of_hasFlavour (hasFlavour_vertex (minusVertex ht n))

variable {φ ψ : (minusVertex ht n).Chains →ₗ[ZMod 2] (minusVertex ht n').Chains}

/-- **Homotopic maps of minus complexes** give homotopic maps in every flavour. -/
theorem areHomotopic_inFlavour
    (h : (minusVertex ht n).AreHomotopic (minusVertex ht n') φ ψ) :
    n.AreHomotopic n' (inFlavour f φ) (inFlavour f ψ) := by
  have := AnalyticBridge.finite_generator n.diagram
  have := AnalyticBridge.finite_generator n'.diagram
  exact areEquivariantlyHomotopic_inFlavour (hasFiniteSupport_minusVertex ht n)
    (hasFiniteSupport_minusVertex ht n') h

/-- Maps with the same coefficients, up to homotopy, in the minus flavour and in another one. -/
theorem areHomotopic_inFlavour_of_levelMap
    {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2}
    (hc : HasFiniteSupport c) {χ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hχ : n.AreHomotopic n' χ (levelMap c f.levels))
    (hφ : (minusVertex ht n).AreHomotopic (minusVertex ht n') φ (levelMap c Flavour.minus.levels)) :
    n.AreHomotopic n' χ (inFlavour f φ) := by
  have := AnalyticBridge.finite_generator n'.diagram
  exact hχ.trans (inFlavour_levelMap (f := f) hc ▸ areHomotopic_inFlavour ht hφ).symm

/-- **Homotopy inverses of maps of minus complexes** give homotopy inverses in every flavour. -/
theorem isHomotopyInverse_inFlavour
    {χ : (minusVertex ht n').Chains →ₗ[ZMod 2] (minusVertex ht n).Chains}
    (h : (minusVertex ht n).IsHomotopyInverse (minusVertex ht n') φ χ) :
    n.IsHomotopyInverse n' (inFlavour f φ) (inFlavour f χ) := by
  have := AnalyticBridge.finite_generator n.diagram
  have := AnalyticBridge.finite_generator n'.diagram
  exact isEquivariantHomotopyInverse_inFlavour (hasFiniteSupport_minusVertex ht n)
    (hasFiniteSupport_minusVertex ht n') h

end FurtherProofs.FloerNaturality

end
