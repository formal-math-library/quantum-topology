/-
The symbols of closed surfaces, the words of their polygons and the relator of the Klein bottle.
-/
import Canon.Published2.SurfaceSymbol.NormalForm
import Canon.Published3.GroupTheory.NonorientableSurfaceGroup
import Canon.Published3.Surface.PolygonScheme

/-!
# Symbols and polygons of closed surfaces

The symbols of closed surfaces in normal form are the words of the polygons of the classification,
and the symbol of the Klein bottle is, up to conjugation, the relator of its fundamental group.
-/

namespace Published2.SurfaceSymbol

open FreeGroup Published3

/-- The polygon of the closed nonorientable surface with `n` crosscaps has the symbol of the sum of
`n` projective planes. -/
theorem word_nonorientable (n : ℕ) : (PolygonScheme.nonorientable n).word = crosscapWord n :=
  rfl

/-- The polygon of the closed orientable surface has the symbol of the sum of tori. -/
theorem word_orientable (m : ℕ) : (PolygonScheme.orientable m).word = FlatConnection.surfaceWord m :=
  rfl

/-- The relator of the Klein bottle group is a conjugate of the symbol of the Klein bottle. -/
theorem map_kleinBottleRelator : FreeGroup.map Sum.inr kleinBottleRelator =
    of (Sum.inr 1) * FreeGroup.mk (kleinWord 0) * (of (Sum.inr 1))⁻¹ := by
  have h : FreeGroup.mk (kleinWord 0) =
      of (Sum.inr 0) * of (Sum.inr 1) * (of (Sum.inr 0))⁻¹ * of (Sum.inr 1) := rfl
  simp [kleinBottleRelator, h, mul_assoc]

end Published2.SurfaceSymbol
