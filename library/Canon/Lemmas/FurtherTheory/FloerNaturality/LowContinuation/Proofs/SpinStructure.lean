/-
Continuation maps of the Floer groups of one Spin^c structure.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.ContinuationMap
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.GenericPaths.VertexComplex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Continuation maps of the Floer groups of one `Spin^c` structure

Let a diagram be admissible for a `Spin^c` structure, and let two paths of its data be regular in
low index on the generators of this structure, as the path of a stabilisation with a long neck.
Then they have a continuation map of Floer groups, although nothing is known of the discs between
other generators, and every such map is bijective.

## Main results

* `FurtherTheory.FloerNaturality.bijective_spinContinuation`: the map of a given family.
* `FurtherTheory.FloerNaturality.exists_bijective_spinContinuation`: a family with a map exists.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
  {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y} (hadm : D.IsAdmissibleFor f s)

include hadm

/-- For the flavours with negative levels the generators of a `Spin^c` structure for which the
diagram is admissible have a strong domain antichain. -/
theorem hasStrongDomainAntichain_of_isAdmissibleFor (h : (-1 : ℤ) ∈ f.levels) :
    FlavourLevels.HasStrongDomainAntichain (pointed D hd) (D.spinGenerators s) :=
  AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hd := hd) (hadm.1 h)
    (AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s)))

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {J J' : D.StructurePath}
  (hr : IsLowRegular (D := pointed D hd) 3 (D.spinGenerators s) J)
  (hr' : IsLowRegular (D := pointed D hd) 3 (D.spinGenerators s) J')

include hr hr'

/-- **Continuation maps are bijective.**  Let the diagram be admissible for a `Spin^c` structure,
and let a family over the strip between two paths that are regular in low index on its generators
have transversally cut out strips between them.  Then the map that it induces is bijective. -/
theorem bijective_spinContinuation {T : ℝ} {U K}
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J' T
      K)
    (htr : ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, IsTransverseStrip K φ u)
    {g : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]] D.homology J' f (D.spinGenerators s)}
    (hg : FloerAnalysis.InducesOnHomology (continuationChainMap D f s K) g) :
    Function.Bijective g := by
  obtain ⟨g', hg', -, hbij⟩ := exists_bijective_of_isStripFamily (A := data D hd) rfl (0 : Fin 1)
    (by norm_num) ENNReal.ofNat_ne_top (isClassClosed_spinGenerators' hd s) f
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd hadm)
    (hasStrongDomainAntichain_of_isAdmissibleFor D hd hadm) hr hr' h htr
  exact hg.unique hg' ▸ hbij

/-- **Continuation maps exist.**  Two paths that are regular in low index on the generators of a
`Spin^c` structure, for which the diagram is admissible, are joined by a family over the strip with
transversally cut out moduli spaces, of which those of index zero between these generators are
finite, and it induces a bijection of Floer groups. -/
theorem exists_bijective_spinContinuation (hJ : (data D hd).IsPath J)
    (hJ' : (data D hd).IsPath J') :
    ∃ (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace D.Surface (D.genus + 1 - 1)))
        (g : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
          D.homology J' f (D.spinGenerators s)),
      IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ J J' 1
        K ∧
      IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) ∧
      (∀ x ∈ D.spinGenerators s, ∀ (y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
          (continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
      FloerAnalysis.InducesOnHomology (continuationChainMap D f s K) g ∧ Function.Bijective g := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hS := isClassClosed_spinGenerators' hd (D := D) s
  obtain ⟨K, hK, htr, hfin⟩ := exists_isStripFamily (A := data D hd) rfl hp hp' hS hr hr' hJ hJ'
  obtain ⟨g, hg, -, hbij⟩ := exists_bijective_of_isStripFamily (A := data D hd) rfl (0 : Fin 1) hp
    hp' hS f (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd hadm)
    (hasStrongDomainAntichain_of_isAdmissibleFor D hd hadm) hr hr' hK
    fun x _ y _ φ => htr x.1 x.2 y.1 y.2 φ
  exact ⟨K, g, hK, htr, hfin, hg, hbij⟩

end FurtherTheory.FloerNaturality

end
