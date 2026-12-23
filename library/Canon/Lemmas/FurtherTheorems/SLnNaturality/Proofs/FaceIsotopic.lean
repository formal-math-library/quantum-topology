/-
Quantum traces of triangulations of a surface without boundary that are isotopic face by face.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FaceDiffeomorphism
import Canon.Lemmas.FurtherTheorems.SLnNaturality.Proofs.Isotopy
import Canon.Lemmas.QuantumTrace.Components.FaceChain
import Canon.Lemmas.QuantumTrace.Reindex.Links

/-!
# Face-wise isotopic triangulations and the quantum trace

Two smooth ideal triangulations of a surface without boundary that are isotopic face by face are
joined by a diffeomorphism that carries faces to faces and is homotopic to the identity.  It does
not change the classes of webs, so the two quantum traces differ by the relabelling of the faces.

## Main results

* `FurtherTheorems.SLnNaturality.toFaceTorus_trace_of_isFaceIsotopic`.
-/

open scoped Manifold ContDiff
open Set Function Surface Skein SLnTriangle FurtherTheory.CornerGeneration

universe u v t

noncomputable section

namespace FurtherTheorems.SLnNaturality

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {F : Type v} {E : Type t} [Fintype F] {lam lam' : IdealTriangulation S F E}

/-- **Face-wise isotopic triangulations have the same quantum trace**, up to the relabelling of the
faces. -/
theorem toFaceTorus_trace_of_isFaceIsotopic (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o) {σ : E ≃ E} {φ : F ≃ F}
    {r : F → Fin 3} (hiso : lam.IsFaceIsotopic lam' σ φ r) (x : StatedSLnSkein n o R (w ^ n)) :
    toFaceTorus n lam' w (Tr S o F E lam' h' x) =
      relabel w φ r (toFaceTorus n lam w (Tr S o F E lam h x)) := by
  obtain ⟨hside, g, ⟨G⟩, -, hface⟩ := hiso
  obtain ⟨Ψ, hΨo, hΨ⟩ := h.exists_diffeomorph_faceMap_rotate h' σ φ r hside
  have hhom : (Ψ.toHomeomorph : C(S, S)).Homotopic (ContinuousMap.id S) := by
    choose ψ hψ hψs using hface
    choose β hβ hβs using hΨ
    obtain ⟨K, hK0, hK1, -⟩ := lam.exists_homotopy_of_faceMap_comm lam' φ r (Ψ := Ψ) (h := g)
      (β := fun f x => β f x) (ψ := fun f x => ψ f x) (fun f => (β f).continuous)
      (fun f => (ψ f).continuous) hβ hψ hβs hψs
    exact .trans ⟨⟨K, hK0, hK1⟩⟩ ⟨G.toHomotopy.symm⟩
  have key : (toFaceTorus n lam' w).comp (Tr S o F E lam' h') =
      (relabel w φ r).comp ((toFaceTorus n lam w).comp (Tr S o F E lam h)) := by
    refine StatedSLnSkein.algHom_ext fun W => ?_
    have hW := mk_pushWeb_eq_of_homotopic lam Ψ hΨo hhom (w ^ n)
      ((isSummand_diffeomorph Ψ hΨo).webPart W)
    rw [pushWeb_webPart _ W fun z _ => Ψ.surjective z.1] at hW
    simp only [AlgHom.comp_apply]
    rw [toFaceTorus_trace_eq_relabel hn hTr h h' φ r Ψ hΨo hΨ W, hW]
  exact AlgHom.congr_fun key x

end FurtherTheorems.SLnNaturality
