/-
Heegaard surfaces of splittings that agree on an open set are identified there.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Heegaard surfaces that agree on an open set

Two Heegaard splittings of an oriented three-manifold agree on an open set.  Then a smooth map that
keeps the orientation identifies the parts of the two surfaces in this set.

## Main results

* `FurtherProofs.ContactClass.exists_surfaceMap`: the identification.
-/

open Set Filter Function FloerAnalysis HeegaardFloer Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {g g' : ℕ}
  {H₁ H₂ H₁' H₂' O : Set M} {ι : S → M} {ι' : S' → M}

/-- **The common part of two Heegaard surfaces.** -/
theorem exists_surfaceMap [Nonempty S'] (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (h' : IsSurfaceComplexStructure o g' H₁' H₂' ι') (hO : IsOpen O)
    (hOH : ∀ x ∈ O, x ∈ H₂' ↔ x ∈ H₂) :
    ∃ e : S → S', ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (ι ⁻¹' O) ∧
      IsOrientationPreservingOn e (ι ⁻¹' O) ∧ ∀ x ∈ ι ⁻¹' O, ι' (e x) = ι x := by
  classical
  have hH := h.isHeegaardSplitting
  have hH' := h'.isHeegaardSplitting
  have := hH.compactSpace
  have := hH.connectedSpace
  let N : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  obtain ⟨hcl, hfr⟩ := MOV.closure_interior_fst (M := N) hH
  have hint : ∀ x ∈ O, x ∈ interior H₁' ↔ x ∈ interior H₁ := fun x hx => by
    rw [MOV.interior_fst_eq hH, MOV.interior_fst_eq hH']
    exact not_congr (hOH x hx)
  have hrange : ∀ x ∈ O, x ∈ range ι' ↔ x ∈ range ι := fun x hx => by
    have hlow : x ∈ H₁' ↔ x ∈ H₁ := by
      rw [← hcl, ← (MOV.closure_interior_fst (M := N) hH').1, mem_closure_iff_frequently,
        mem_closure_iff_frequently]
      exact frequently_congr (eventually_of_mem (hO.mem_nhds hx) hint)
    rw [h.range_eq, h'.range_eq]
    exact and_congr hlow (hOH x hx)
  have hex : ∀ x : S, ∃ y : S', ι x ∈ O → ι' y = ι x := fun x => by
    by_cases hx : ι x ∈ O
    · obtain ⟨y, hy⟩ := (hrange _ hx).2 (mem_range_self x)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary S', fun h' => absurd h' hx⟩
  choose e he using hex
  have hW : IsOpen (ι ⁻¹' O) := hO.preimage h.contMDiff.continuous
  have := SmoothEmbedding.isManifold_real S'
  have hes : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (ι ⁻¹' O) :=
    MOV.contMDiffOn_of_comp_embedding (M := N)
      ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) h'.contMDiff h'.injective_mfderiv,
        h'.isEmbedding⟩ hW (h.contMDiff.contMDiffOn.congr fun x hx => he x hx)
  obtain ⟨K, hK⟩ : MOV.IsSide (M := N) (interior H₁) :=
    BP.isSide_interior_fst hH h.contMDiff h.isEmbedding h.injective_mfderiv h.range_eq
  refine ⟨e, hes, fun x hx => ?_, he⟩
  exact MOV.det_mfderiv_pos_of_eventuallyEq (M := N) h'.contMDiff
    ((hes.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp))
    (eventually_of_mem (hW.mem_nhds hx) he) (eventually_of_mem (hO.mem_nhds hx) hint)
    (MOV.isPositiveFrame_of_isSurfaceComplexStructure (M := N) h x)
    (MOV.isPositiveFrame_of_isSurfaceComplexStructure (M := N) h' (e x))
    (MOV.exists_outward (M := N) ((Bridge.Stable.isFlatSide_lowSide K).of_isFlowMovable hK)
      ((hfr.trans h.range_eq.symm).ge (mem_range_self x)))

end FurtherProofs.ContactClass
