/-
Markings up to isotopy and the choice of their distinguished edges.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image

/-!
# Markings up to their distinguished edges

Two markings are the same up to isotopy and the choice of their distinguished edges when an isotopy
carries the cuts, points and edges of the one to those of the other.

## Main results

* `FurtherTheorems.MaximalMarkings.isSame_iff`
* `FurtherTheorems.MaximalMarkings.IsSame.symm`, `FurtherTheorems.MaximalMarkings.IsSame.trans`
-/

open scoped Manifold ContDiff
open Set FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N L : Marking X}

omit [FiniteDimensional ℝ E] in
/-- Isotopic markings are the same. -/
theorem isSame_of_equiv (h : M ≈ N) : IsSame M N :=
  ⟨N, h, rfl, rfl, rfl⟩

/-- Markings are the same when an isotopy carries cuts, points and edges to each other. -/
theorem isSame_iff : IsSame M N ↔ ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧
    (image h M).curves = N.curves ∧ (image h M).points = N.points ∧
      (image h M).edges = N.edges := by
  constructor
  · rintro ⟨M', ⟨k, hk, hM'⟩, hc, hp, he⟩
    have hk' := Homeomorph.mem_isotopicToOne.1 hk
    let h : homeoGroup X.orientation (∅ : Set S) := ⟨k, mem_homeoGroup_of_isotopic hk'⟩
    rw [eq_image h hM'] at hc hp he
    exact ⟨h, hk', hc, hp, he⟩
  · rintro ⟨h, hh, hM⟩
    exact ⟨image h M, ⟨⟨h, homeoGroup_le_fixing h.2⟩, Homeomorph.mem_isotopicToOne.2 hh,
      isImage_image h M⟩, hM⟩

/-- Being the same is symmetric. -/
theorem IsSame.symm (h : IsSame M N) : IsSame N M := by
  obtain ⟨h, hh, hc, hp, he⟩ := isSame_iff.1 h
  have hN : Marking.IsImage (h : S ≃ₜ S) (image h⁻¹ N) N := by
    simpa using (isImage_image h⁻¹ N).symm
  have hM := (isImage_image h M).symm
  refine ⟨image h⁻¹ N, Setoid.symm ⟨⟨h, homeoGroup_le_fixing h.2⟩,
    Homeomorph.mem_isotopicToOne.2 hh, hN⟩, ?_, ?_, ?_⟩
  · rw [curves_image, ← hc]
    exact hM.1.symm
  · rw [points_image, ← hp]
    exact hM.2.1.symm
  · rw [edges_image, ← he]
    exact hM.2.2.1.symm

/-- Being the same is transitive. -/
theorem IsSame.trans (h : IsSame M N) (h' : IsSame N L) : IsSame M L := by
  obtain ⟨M', hM, hc, hp, he⟩ := h
  obtain ⟨k, hk, hc', hp', he'⟩ := isSame_iff.1 h'
  refine ⟨image k M', Setoid.trans hM ⟨⟨k, homeoGroup_le_fixing k.2⟩,
    Homeomorph.mem_isotopicToOne.2 hk, isImage_image k M'⟩, ?_, ?_, ?_⟩
  · rw [← hc', curves_image, curves_image, hc]
  · rw [← hp', points_image, points_image, hp]
  · rw [← he', edges_image, edges_image, he]

end FurtherTheorems.MaximalMarkings
