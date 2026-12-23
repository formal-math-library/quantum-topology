/-
Laminations without negative corners in the proofs of duality are the official positive ones.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Halving
import Canon.Published2.Lamination.Positive

/-!
# Positive laminations in the proofs of duality

The proof of the duality of Fock and Goncharov uses coordinates that satisfy the triangle
inequalities at the vertices of a trivalent ribbon graph.  They are the coordinates of the
laminations that are positive in the official sense.

## Main result

* `Published2.Links.Lamination.hasNonnegCorners_iff`.
-/

open FockGoncharov ConjectureProofs.FGDuality

namespace Published2.Links.Lamination

/-- Integers at the edges satisfy the triangle inequalities `HasNonnegCorners` at all vertices
exactly when the lamination with these coordinates is positive in the official sense of
`Published2.Lamination.IsPositive`, for every finite trivalent ribbon graph. -/
theorem hasNonnegCorners_iff {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
    (a : E → ℤ) : AtomicX.HasNonnegCorners Γ a ↔
      Published2.Lamination.IsPositive (.ofCoord a : ATropicalPoint Γ) := by
  refine ⟨fun h d => h.loopWeight_nonneg d, fun h f => ?_⟩
  set d : E × Bool := otherEnd (Γ.rot (Γ.rot f))
  have h0 : otherEnd d = Γ.rot (Γ.rot f) := Prod.ext rfl (Bool.not_not _)
  have h1 : 0 ≤ (.ofCoord a : ATropicalPoint Γ).corner d :=
    (h d).trans (IA.loopWeight_le_corner _ d)
  have h2 : Γ.right d = f := (congrArg Γ.rot h0).trans (Γ.rot_rot_rot f)
  have h3 : Γ.left d = Γ.rot f := Γ.rot.injective ((rot_left Γ d).trans h0)
  have h4 : (Γ.rot (Γ.rot f)).1 = d.1 := rfl
  rw [ATropicalPoint.corner, h2, h3] at h1
  change 0 ≤ a d.1 + a (Γ.rot f).1 - a f.1 at h1
  rw [h4]
  linarith

end Published2.Links.Lamination
