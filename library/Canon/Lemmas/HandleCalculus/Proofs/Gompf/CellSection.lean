/-
Sections of maps of four-manifolds over cells.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell

/-!
# Sections over cells

A map to a four-manifold `N` may have a section over a cell of `N`, at the points of which it is a
positive local diffeomorphism, while it sends other points to the cell as well.  Changes of the
source off the points over the cell carry the section along.

## Main definitions

* `HandleCalculus.Gompf.IsCellSection`: a section over the cell of a tube.
-/

open Set Function
open HandleCalculus.Wall (ClosedFour)
open FurtherTheorems.StableTheory (FourOver)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l : ℕ}

/-- The map `σ` is a section of `f` over the cell of the tube `φ`, and `f` is a positive local
diffeomorphism at its points. -/
structure IsCellSection (f : M.carrier → N.carrier) (φ : CellModel k l → N.carrier)
    (σ : EuclideanSpace ℝ (Fin k) → M.carrier) : Prop where
  continuous : Continuous σ
  apply_eq : ∀ x, f (σ x) = φ (x, 0)
  isLocalDiffeomorphAt : ∀ x, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f (σ x)
  preservesAt : ∀ x, M.orientation.PreservesAt N.orientation f (σ x)

end HandleCalculus.Gompf
