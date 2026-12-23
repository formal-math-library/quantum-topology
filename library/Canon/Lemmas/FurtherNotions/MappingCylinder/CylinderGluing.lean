/-
Gluing a mapping cylinder to a 3-manifold with a framed link.
-/
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling

/-!
# Gluing a mapping cylinder to a 3-manifold with a framed link

A framed link of a 3-manifold stays one in its gluing with a mapping cylinder.

## Main results

* `FurtherNotions.MappingCylinder.exists_isGluing_mappingCylinder`: the gluing exists.
-/

open scoped Manifold ContDiff
open BordismB Set Skein WRT

noncomputable section

namespace FurtherNotions.MappingCylinder

/-- A 3-manifold with boundary `S` and a framed link has a gluing with every mapping cylinder. -/
theorem exists_isGluing_mappingCylinder {E S : ExtendedSurface} [hE : IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) :
    ∃ (X : ExtendedBordismB E S) (K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
      M.IsGluing (ExtendedBordismB.mappingCylinder f hf) X j₁ j₂ ∧
        (K : Set X.toBordismB.carrier) = j₁ '' (L : Set M.toBordismB.carrier) := by
  have hP : (BandedPoints.empty S).IsCarried (BandedPoints.empty S) f :=
    ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩
  let N : PointFilling (BandedPoints.empty S) := ⟨⟨E, hE⟩, M, L,
    (PointStateSpace.isTangle_empty_outCollar_iff M _).2 ⟨L, rfl⟩⟩
  obtain ⟨j₁, j₂, hg, hu⟩ := N.exists_isGluing_mapped hf hP 0
  obtain ⟨K, hK⟩ := (PointStateSpace.isTangle_empty_outCollar_iff _ _).1 (N.mapped hf hP 0).2.2.2
  have hs : (BandedPoints.empty S).strands = ∅ := eq_empty_iff_forall_notMem.2 fun q hq => by
    have h : (cylinderDiffeomorph S.surface q).2 ∈ (BandedPoints.empty S).cableSet := hq
    rwa [BandedPoints.cableSet_empty] at h
  exact ⟨_, K, j₁, j₂, hg, by rw [hK, hu, hs, image_empty, union_empty]⟩

end FurtherNotions.MappingCylinder
