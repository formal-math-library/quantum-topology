import Canon.Bridge.Proofs.Diagram.Projection
import Canon.GaussDiagram.Realizable
import Canon.Lemmas.Links3.Proofs.Virtual.GaussDiagrams
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# Realizable Gauss diagrams and planar codes

A Gauss diagram comes from a plane diagram exactly when the link code that it determines satisfies
Euler's formula for the sphere.

## Main results

* `Published3.Links.GaussDiagrams.isRealizable_iff_isPlanar`
-/

open GaussDiagramB Diagram
open scoped Manifold

namespace Published3.Links.GaussDiagrams

variable {n : ℕ} {G G' : GaussDiagramB n}

/-- A renumbering of the circles and of the arrows keeps a Gauss diagram realizable. -/
theorem isRealizable_of_iso (hG : G.IsRealizable) (h : G.Iso G') : G'.IsRealizable := by
  obtain ⟨D, ends, θ, hc, ho, hθ, ha, hs⟩ := hG
  obtain ⟨ρ, σ, hρ, hσ⟩ := h
  have hmem (a b i) : (a, b) ∈ (ends (ρ.symm i)).map (Prod.map σ id) ↔
      (σ.symm a, b) ∈ ends (ρ.symm i) := by
    rw [← (σ.prodCongr (.refl Bool)).apply_symm_apply (a, b)]
    exact List.mem_map_of_injective (σ.prodCongr (.refl Bool)).injective
  refine ⟨D.reindex ρ.symm, fun i => (ends (ρ.symm i)).map (Prod.map σ id),
    fun e => θ (σ.symm e.1, e.2), fun i => ?_, fun i => ?_, fun e => hθ _, fun a i j hi hj => ?_,
    fun i s j t h₁ h₂ h₃ h₄ h => ?_⟩
  · rw [← Cycle.map_coe, ← hc, hρ, ρ.apply_symm_apply]
  · simpa [List.pairwise_map] using ho (ρ.symm i)
  · refine (ha _ _ _ ((hmem ..).1 hi) ((hmem ..).1 hj)).imp id fun h => ?_
    simp only [D.localWrithe_reindex]
    rwa [hσ, σ.apply_symm_apply] at h
  · obtain ⟨a, hi, hj, h⟩ := hs _ s _ t h₁ h₂ h₃ h₄ h
    exact ⟨σ a, (hmem ..).2 (by simpa), (hmem ..).2 (by simpa), by simpa⟩

/-- **Realizable Gauss diagrams.**  A Gauss diagram is a Gauss diagram of some plane diagram exactly
when its code is planar. -/
theorem isRealizable_iff_isPlanar (G : GaussDiagramB n) :
    G.IsRealizable ↔ G.toSuccessor.toLinkDiagram.IsPlanar := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨L, hL⟩ := P.exists_isProjectionOf
    exact (isProjectionOf_toSuccessor hP hL).isPlanar
  · intro h
    obtain ⟨-, M, -, hM⟩ := Canon.LinkDiagram.IsPlanar.exists_represents h
    let L := Knot.Link.ofPeriodOne M (Equiv.refl _)
    have hM : G.toSuccessor.toLinkDiagram.IsProjectionOf L.toPeriodOne :=
      (Knot.Link.toPeriodOne_ofPeriodOne M).symm ▸ hM
    obtain ⟨P, hP⟩ := exists_isProjectionOf_of_isGeneric_toPeriodOne hM.1
    obtain ⟨G₀, ends, θ, hG₀⟩ := P.exists_gaussDiagram fun i s _ _ => P.localWrithe (P i s) = 1
    have hG₀ : P.HasGaussDiagram G₀ := ⟨ends, θ, hG₀⟩
    have hi := Canon.LinkDiagram.isIso_iff_gaussDiagram.1
      ((isProjectionOf_toSuccessor hG₀ hP).isIso hM)
    simp only [Canon.GaussDiagram.gaussDiagram_toLinkDiagram_eq] at hi
    obtain rfl : n = M.numComponents := by
      rw [← G.numCircles_toSuccessor, ← hi.numCircles_eq, numCircles_toSuccessor]
    exact isRealizable_of_iso ⟨P, hG₀⟩ (iso_of_isIso_toSuccessor hi)

end Published3.Links.GaussDiagrams
