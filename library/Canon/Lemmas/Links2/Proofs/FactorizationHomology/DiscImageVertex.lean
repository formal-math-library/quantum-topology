import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskSifted
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SmoothDiscs
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscFinality
import Canon.Published2.FactorizationHomology.DiskSurfaces

/-!
# Surfaces onto which discs embed

The proofs compare disjoint unions of planes with the surfaces onto which a disjoint union of
planes embeds surjectively.  These are the surfaces isomorphic to an object of the official
∞-category of discs.  An oriented surface of this kind already lies in that ∞-category.

## Main results

* `Published2.Links.DiskSurfaces.isDiskVertex_iff`
* `Published2.Links.DiskSurfaces.isDiscImageVertex_iff`
* `Published2.Links.DiskSurfaces.isDiscImageVertex_iff_mem`
-/

universe u

open CategoryTheory Simplicial Opposite FactorizationHomology FactorizationHomology.Surface

namespace Published2.Links.DiskSurfaces

open Published2.FactorizationHomology (diskSurfaces)

variable {s : Bool}

/-- A vertex of the coherent nerve of surfaces is a disjoint union of planes exactly when it lies
in the official ∞-category of discs. -/
theorem isDiskVertex_iff (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) :
    IsDiskVertex z ↔
      (Mfld2Op.nerveToUnderlying s).app (op ⦋0⦌) z ∈ (diskSurfaces s false).obj (op ⦋0⦌) := by
  have h (i : ⦋0⦌ ⟶ ⦋0⦌) : (SimplicialNerve (Cat.{u} s)).map i.op z = z := by
    rw [Subsingleton.elim i (𝟙 _), op_id, Functor.map_id_apply]
  refine Iff.trans ⟨fun hz i ↦ ?_, fun hz ↦ ?_⟩
    (Mfld2Op.nerveToUnderlying_mem_disksPart_iff z).symm
  · exact (h _).symm ▸ hz
  · exact h _ ▸ hz 0

/-- **Images of discs**: a disjoint union of planes embeds onto a surface exactly when the surface
is isomorphic to an object of the official ∞-category of discs. -/
theorem isDiscImageVertex_iff (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) :
    IsDiscImageVertex z ↔
      ∃ d : (SimplicialNerve (Cat.{u} s)) _⦋0⦌,
        (Mfld2Op.nerveToUnderlying s).app (op ⦋0⦌) d ∈ (diskSurfaces s false).obj (op ⦋0⦌) ∧
          Nonempty (surfaceAt d ≅ surfaceAt z) := by
  refine ⟨fun ⟨D, g, hD, hg⟩ ↦ ?_, fun ⟨d, hd, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨h, hgh, hhg⟩ := exists_inverse_of_surjective g hg
    exact ⟨nerveVertex D, (isDiskVertex_iff _).1 hD, ⟨⟨g, h, hgh, hhg⟩⟩⟩
  · refine ⟨_, e.hom, (isDiskVertex_iff d).2 hd, fun x ↦ ⟨Hom.toContinuousMap e.inv x, ?_⟩⟩
    rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp, e.inv_hom_id,
      Hom.toContinuousMap_id, ContinuousMap.id_apply]

/-- A disjoint union of planes embeds onto an oriented surface exactly when the surface is itself
an object of the official ∞-category of discs. -/
theorem isDiscImageVertex_iff_mem (z : (SimplicialNerve (Cat.{u} false)) _⦋0⦌) :
    IsDiscImageVertex z ↔
      (Mfld2Op.nerveToUnderlying false).app (op ⦋0⦌) z ∈
        (diskSurfaces false false).obj (op ⦋0⦌) := by
  refine Iff.trans ⟨fun h ↦ ?_, IsDiskVertex.isDiscImageVertex⟩ (isDiskVertex_iff z)
  obtain ⟨d, hd, ⟨e⟩⟩ := (isDiscImageVertex_iff z).1 h
  exact Bridge.isDiskUnion_of_iso ((isDiskVertex_iff d).2 hd) e

end Published2.Links.DiskSurfaces
