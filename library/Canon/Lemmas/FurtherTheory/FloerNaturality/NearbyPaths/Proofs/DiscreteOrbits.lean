/-
The unparametrised discs of a regular class of index one are isolated.
-/
import Canon.FloerAnalysis.ModuliTopology
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Gradient
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# Isolated discs

Near a regular disc of index one every disc of its class is a translate of it.  So the space of
unparametrised discs of a class of index one is discrete when the discs are regular.

## Main results

* `FurtherTheory.FloerNaturality.IsLowRegular.discreteTopology`: the theorem.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The discs of a class of index one are isolated** up to translation, for a path of the data
whose discs of low index are regular. -/
theorem IsLowRegular.discreteTopology (hreg : IsLowRegular p S J) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S) {φ : Cls D.lower D.upper x y}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    DiscreteTopology (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) := by
  have hsm : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1 := fun v ⟨_, hw, _, hhol⟩ =>
    isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ hw hhol
  refine discreteTopology_iff_isOpen_singleton.2 ?_
  rintro ⟨-, u, hu, rfl⟩
  have hne : ∃ z z', u z ≠ u z' := by
    obtain ⟨-, hw, hφ, -⟩ := hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
      hμ one_ne_zero hw hφ
  obtain ⟨_, _, _, _, _, _, h, ξ, hξ, hsurj, -, hdim, -⟩ := Persistence.exists_regular_chart A
    (J₀ := ⟨J, hJ⟩) hp hp' (A.hasDiscIndex hp hp')
    (fun a b v hv => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ hv.1 hv.2) hu hne
    (hreg x hx y hy φ 1 hμ le_rfl u hu hne) hμ
  obtain ⟨U, hU, hev⟩ := Persistence.exists_nhds_isTranslate A (J₀ := ⟨J, hJ⟩) hp hp' h
    (l := (atTop : Filter ℕ)) (J := fun _ => J) (fun _ => hJ.1) tendsto_const_nhds hsm
    (Eventually.of_forall fun _ => hsm) hu hne hξ hsurj (by exact_mod_cast hdim)
  obtain ⟨-, hone⟩ := hev.exists
  -- the orbit is the image of the discs near the disc
  have himg : UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ '' ((↑) ⁻¹' interior U) =
        {UnparametrizedModuliSpace.mk _ _ _ _ _ _ _ ⟨u, hu⟩} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨u, hu⟩, mem_interior_iff_mem_nhds.2 hU, rfl⟩, ?_⟩
    rintro - ⟨v, hv, rfl⟩
    exact (GLUB.mk_eq_mk_iff v ⟨u, hu⟩).2
      (hone v ⟨v.2, interior_subset hv⟩ u ⟨hu, mem_of_mem_nhds hU⟩)
  exact himg ▸ GLUB.isOpenQuotientMap_mk.isOpenMap _
    (isOpen_interior.preimage continuous_subtype_val)

end FurtherTheory.FloerNaturality

end
