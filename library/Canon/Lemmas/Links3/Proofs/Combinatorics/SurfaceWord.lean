import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The relator of an orientable surface group

The product of commutators to which the classification of surface words reduces is the element of
the free group that the official surface word spells, and the official word is its reduced word.
-/

namespace Published3.Links

/-- The standard relator of genus `g` is the element of the free group that the official surface
word spells. -/
theorem orientableWord_eq_mk_surfaceWord (g : ℕ) :
    Canon.SurfaceWord.orientableWord g = FreeGroup.mk (FlatConnection.surfaceWord g) := by
  rw [Canon.SurfaceWord.orientableWord, FlatConnection.surfaceWord, List.ofFn_eq_map]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, ← FreeGroup.mul_mk]
    rfl

/-- The official surface word is the reduced word of the standard relator of genus `g`, so the
word and the element determine each other. -/
theorem toWord_orientableWord (g : ℕ) :
    (Canon.SurfaceWord.orientableWord g).toWord = FlatConnection.surfaceWord g := by
  rw [orientableWord_eq_mk_surfaceWord, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_
  rw [FlatConnection.surfaceWord]
  induction List.finRange g with
  | nil => exact FreeGroup.IsReduced.nil
  | cons i l ih =>
    cases l with
    | nil => simp [FreeGroup.IsReduced]
    | cons j l => simpa [FreeGroup.IsReduced] using ih

end Published3.Links
