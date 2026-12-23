/-
The map from isotopy classes of stated diagrams to the stated skein module.
-/
import Canon.Lemmas.Skein.DiagramPictures

/-!
# Stated diagrams in the stated skein module

The proofs map the free module on the isotopy classes of positively ordered stated diagrams to the
stated skein module.  This is the linear extension of the official class `Skein.StatedSkein.mk` of a
stated tangle.

## Main statements

* `Published2.Links.Skein.eq_toSkein_iff`
-/

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

namespace Published2.Links.Skein

/-- **The map from diagrams to the stated skein module**: the map
`Skein.PositiveDiagram.toSkein` is the only linear map that sends the isotopy class of every
positively ordered stated diagram to the official class of its tangle in the stated skein module. -/
theorem eq_toSkein_iff (g : (PositiveDiagram.Class o →₀ R) →ₗ[R] StatedSkein o R r) :
    g = PositiveDiagram.toSkein R r ↔
      ∀ D : PositiveDiagram o,
        g (Finsupp.single (PositiveDiagram.Class.mk D) 1) = StatedSkein.mk o R r D.1 := by
  refine ⟨?_, fun h => Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_⟩
  · rintro rfl D
    rw [PositiveDiagram.toSkein_single, one_smul]
  · obtain ⟨D, rfl⟩ := Quot.exists_rep D
    exact (h D).trans ((one_smul R _).symm.trans (PositiveDiagram.toSkein_single R r D 1).symm)

end Published2.Links.Skein
