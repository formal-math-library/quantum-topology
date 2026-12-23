import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Trisection.Proofs.Standard.WordModel

/-!
# Spheres with handles as closed surfaces

The zero sets of the spheres with `g` handles `Canon.SurgeryDiagram.HandledSphere` are the closed
orientable surfaces of genus `g`, up to homeomorphism.

## Main results

* `Published2.Links.HandledSphere.isOfType_zeroSet`: the genus of a sphere with `g` handles is `g`.
* `Published2.Links.HandledSphere.isOfType_iff`: the closed surfaces of genus `g` are the spheres
  with `g` handles.
-/

open Canon.SurgeryDiagram HandleCalculus.Standard Set

namespace Published2.Links.HandledSphere

variable {f : Canon.RegularFunction} {g : ℕ}

/-- The zero set of a sphere with handles is bounded. -/
theorem isBounded_zeroSet (D : HandledSphere f g) : Bornology.IsBounded {p | f.toFun p = 0} := by
  have : CompactSpace D.base := D.baseHomeomorph.symm.compactSpace
  refine ((isCompact_iff_compactSpace.2 this).isBounded.union
    (Bornology.isBounded_iUnion.2 fun t =>
      (isCompact_handleBox.image (D.contDiff_handle t).continuous).isBounded)).subset fun p hp => ?_
  obtain ⟨t, P, hP, -, rfl⟩ | h := D.cases_of_zero hp
  · exact .inr (mem_iUnion.2 ⟨t, P, hP, rfl⟩)
  · exact .inl h.2

/-- The zero set of a sphere with `g` handles is a closed orientable surface of genus `g`. -/
theorem isOfType_zeroSet (D : HandledSphere f g) : Surface.IsOfType f.ZeroSet g 0 0 := by
  have := D.connectedSpace
  have := Canon.RegularFunction.compactSpace_zeroSet (isBounded_zeroSet D)
  obtain ⟨C⟩ := f.nonempty_levelCollar (isBounded_zeroSet D)
  obtain ⟨o, -⟩ := C.exists_orientation
  exact Canon.CutVertex.isOfType_of_cutVertex o (D.rimVertex o)

/-- A space is a closed orientable surface of genus `g` exactly when it is homeomorphic to the zero
set of a sphere with `g` handles. -/
theorem isOfType_iff {S : Type*} [TopologicalSpace S] :
    Surface.IsOfType S g 0 0 ↔
      ∃ f : Canon.RegularFunction, Nonempty (HandledSphere f g) ∧ Nonempty (S ≃ₜ f.ZeroSet) := by
  refine ⟨fun hS => ?_, fun ⟨f, ⟨D⟩, ⟨e⟩⟩ => (isOfType_zeroSet D).of_homeomorph e.symm⟩
  obtain ⟨w, rfl⟩ := exists_word_length g
  obtain ⟨e⟩ := FurtherTheory.nonempty_homeomorph_standard hS
  obtain ⟨e'⟩ := FurtherTheory.nonempty_homeomorph_standard (isOfType_zeroSet (handledSphere w))
  exact ⟨_, ⟨handledSphere w⟩, ⟨e.trans e'.symm⟩⟩

end Published2.Links.HandledSphere
