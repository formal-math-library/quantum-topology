/-
The signature of a pointed triple is that of its four-manifold.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.SurfaceForm
import Canon.Lemmas.HeegaardFloer.TripleManifold.Signature
import Canon.Lemmas.Manifold.SignatureUniqueBoundary

/-!
# The signature of a pointed triple

The signature of a pointed Heegaard triple, computed on its surface from the triply periodic
domains, is the signature of the intersection form of the four-manifold of the triple.  Both are
minus the Maslov index of the classes of the surface that extend over the three handlebodies.

## Main results

* `FloerAnalysis.isTripleSignature_iff_isSignature`.
-/

open Manifold AlgebraicTopology
open scoped Manifold ContDiff

namespace FloerAnalysis

open TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 4) X} {ι : Fin 3 → S → Manifold3.handlebody d} {h : Space ι ≃ₜ X}

/-- **The signature of a pointed triple is the signature of its four-manifold**: the number `σ` is
the signature of the triple `(a, b, c)` on its surface if and only if it is the signature of the
intersection form of the oriented four-manifold of the triple. -/
theorem isTripleSignature_iff_isSignature (hT : IsPointedTriple a b c z)
    (hX : IsTripleManifold a b c o h) {σ : ℤ} :
    IsTripleSignature a b c z σ ↔ Manifold.IsSignature 1 o σ := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  have : CompactSpace (Space ι) := compactSpace_space ι
  have : CompactSpace X := h.compactSpace
  obtain ⟨hι, hb, oS, hoS, ho⟩ := hX
  obtain ⟨w, hw⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oS (n := 1 + 1) (by simp)
  have key := isSignature_of_preserves (h := h) (o := o) (fun i => (hι i).isEmbedding)
    (fun i => (hι i).mem_range_iff) (fun x => by
      have h1 := hb (h.symm x)
      rwa [h.apply_symm_apply] at h1) ho hw hw.boundary_eq_zero
  rw [isTripleSignature_iff_eq_neg_maslovIndexB_range hT
    (ι := fun i => ⟨ι i, (hι i).isEmbedding.continuous⟩) hι hoS hw hw.boundary_eq_zero]
  exact ⟨fun hσ => hσ ▸ key, fun hσ => hσ.eq_of_halfSpace key⟩

end FloerAnalysis
