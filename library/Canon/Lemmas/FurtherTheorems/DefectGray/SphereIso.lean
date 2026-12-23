/-
The decorated sphere of two diagrams is determined up to isomorphism.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.SphereTransfer
import Canon.FurtherTheorems.DefectGray

/-!
# The decorated sphere of two diagrams

The decorated sphere of two diagrams is drawn on the boundary of the cube between them.  Every
decorated surface with this drawing is isomorphic to it, so that it does not matter which one is
taken.

## Main results

* `FurtherTheorems.DefectGray.nonempty_iso_decoratedSphere`.
-/

namespace FurtherTheorems.DefectGray

open CategoryTheory DefectTQFT

universe u

/-- A decorated surface that can be placed on the boundary of the cube between two diagrams is
isomorphic to their decorated sphere. -/
theorem nonempty_iso_decoratedSphere {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}
    {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X Y : FoldedSequence f g} {S : DefectObj D}
    (φ : S.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X Y)
      fun q => [cubeOutward q]) : Nonempty (S ≅ decoratedSphere X Y) := by
  obtain ⟨ψ, -⟩ := (exists_isProjectedCube X Y).choose_spec
  obtain ⟨t, ht⟩ := exists_sphereTransfer FoldedLabel.isLineOrFold_glyph φ ψ
  obtain ⟨t', ht'⟩ := exists_sphereTransfer FoldedLabel.isLineOrFold_glyph ψ φ
  refine ⟨⟨t, t', ?_, ?_⟩⟩
  · obtain ⟨δ, Z, μ, ρ, hn, hb⟩ :=
      exists_isNormal_id_sphere FoldedLabel.isLineOrFold_glyph.isLineOrTurn X Y φ
    exact (ht.trans ht').unique (.refl _ _) hn hb
  · obtain ⟨δ, Z, μ, ρ, hn, hb⟩ :=
      exists_isNormal_id_sphere FoldedLabel.isLineOrFold_glyph.isLineOrTurn X Y ψ
    exact (ht'.trans ht).unique (.refl _ _) hn hb

end FurtherTheorems.DefectGray
