/-
String links turned upside down, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.StringLink.Surface
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Monoid
import Canon.Published2.StringLinkReflection

/-!
# String links turned upside down

The proofs turn a string link in a thickened surface upside down and run its arcs backwards,
`Canon.SurfaceStringLink.flipped`.  This is the official mirror image of the string link.

## Main statement

* `Published2.Links.StringLink.reflect_arc_eq_flipped`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.StringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {x : Fin n → S}

/-- **Turning a string link upside down** is the official mirror image.  If a string link of the
proofs has on `[0, 1]` the arcs of the official string link `γ`, then it has after the turn the arcs
of the mirror image of `γ`. -/
theorem reflect_arc_eq_flipped (hx : ∀ i, I.IsInteriorPoint (x i)) (L : Canon.SurfaceStringLink I x)
    (γ : Clasper.StringLink I x) (h : ∀ i (t : Icc (0 : ℝ) 1), γ.arc i t = L.toProperLink.arc i t)
    (i : Fin n) (t : Icc (0 : ℝ) 1) :
    (Published2.StringLink.reflect γ).arc i t = (L.flipped hx).toProperLink.arc i t := by
  exact (congrArg (Prod.map id unitInterval.symm) (h i (unitInterval.symm t))).trans
    (Prod.ext rfl (projIcc_val zero_le_one (unitInterval.symm (L.arcs i (1 - t)).2)).symm)

end Published2.Links.StringLink
