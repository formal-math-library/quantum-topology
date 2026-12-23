/-
The continuation edges have invertible maps of complexes.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerTheory.Naturality.Proofs.ContinuationEdge
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationFamilies

/-!
# Continuation edges on the complexes

The map of complexes of a regular joining of two generic paths is a bijective equivariant chain
map.  So it has a strict inverse, in particular a homotopy inverse.

## Main results

* `FloerTheory.ContinuationEdge.isEquivariantHomotopyInverse_of_bijective`: strict inverses.
* `FloerTheory.ContinuationEdge.exists_regular_bijective_chainMap`: the family and its map.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ContinuationEdge

/-- A bijective equivariant chain map has its inverse as a homotopy inverse. -/
theorem isEquivariantHomotopyInverse_of_bijective {R M M' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] {U δ : Module.End R M} {U' δ' : Module.End R M'}
    {φ : M →ₗ[R] M'} (h : IsEquivariantChainMap U δ U' δ' φ) (hφ : Function.Bijective φ) :
    IsEquivariantHomotopyInverse U δ U' δ' φ (LinearEquiv.ofBijective φ hφ).symm.toLinearMap := by
  set e := LinearEquiv.ofBijective φ hφ
  have hsymm : ∀ (u : Module.End R M) (u' : Module.End R M'), φ ∘ₗ u = u' ∘ₗ φ →
      e.symm.toLinearMap ∘ₗ u' = u ∘ₗ e.symm.toLinearMap := fun u u' hu =>
    LinearMap.ext fun v => e.injective <| (e.apply_symm_apply _).trans <|
      ((congrArg u' (e.apply_symm_apply v)).symm.trans (LinearMap.congr_fun hu (e.symm v)).symm)
  refine ⟨h, ⟨hsymm _ _ h.1, hsymm _ _ h.2⟩, ?_, ?_⟩
  · rw [show e.symm.toLinearMap ∘ₗ φ = LinearMap.id from LinearMap.ext e.symm_apply_apply]
    exact IsEquivariantChainMap.id.homotopic
  · rw [show φ ∘ₗ e.symm.toLinearMap = LinearMap.id from LinearMap.ext e.apply_symm_apply]
    exact IsEquivariantChainMap.id.homotopic

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- Two generic paths of an admissible diagram of positive genus are joined by a regular family
whose map of complexes induces a map and is bijective. -/
theorem exists_regular_bijective_chainMap (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor f s) {J J' : D.StructurePath}
    (hJ : J ∈ FloerAnalysis.GenericPaths D) (hJ' : J' ∈ FloerAnalysis.GenericPaths D) :
    ∃ (T : ℝ) (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
      (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
        D.homology J' f (D.spinGenerators s)),
      IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ
          J J' T K ∧
        IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K ∧
        FloerAnalysis.InducesOnHomology (continuationChainMap D f s K) m ∧
        Function.Bijective (continuationChainMap D f s K) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
  have h' := FloerTheory.GenericPaths.isRegular_of_mem hd hJ'
  obtain ⟨K, hjoin, hK, hreg, hR⟩ := FloerTheory.ContinuationEdge.exists_regular_joining' D hd h.1 h.2
    h'.1 h'.2
  obtain ⟨m, hm, hbij, -⟩ :=
    exists_bijective_inducesOnHomology D hd hadm h.1 h.2 h'.1 h'.2 hjoin hK hreg
  exact ⟨1, _, m, FloerTheory.ContinuationEdge.isStripFamily_of_isPathJoining' D hd hjoin hK, hR, hm,
    hbij⟩

end FloerTheory.ContinuationEdge

end
