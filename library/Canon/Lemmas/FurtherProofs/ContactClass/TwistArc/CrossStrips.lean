/-
Strips across a bordered surface, and the open page of a book.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Disc

/-!
# Strips across a bordered surface

A family of disjoint strips with smooth inverses crosses a bordered surface from boundary to
boundary.  The page of an open book cut along the core of an annulus and capped is such a surface,
with a collar of the core on either side of it in polar coordinates.

## Main definitions

* `FurtherProofs.ContactClass.IsCrossStrips S G`: the strips `S` with inverses `G`.
* `FurtherProofs.ContactClass.openPage L π`: the page of angle `π` without the binding.
* `FurtherProofs.ContactClass.capPolar σ`: the annulus beside the circle of radius `3 / 2`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact.BandedDisc (stripBox)

/-- The strips `S i` cross the bordered surface `K`: they are disjoint and smooth, with smooth
inverses `G i` on their open images, and exactly their two ends are in the boundary. -/
structure IsCrossStrips {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    {k : ℕ} (S : Fin k → ℝ × ℝ → K) (G : Fin k → K → ℝ × ℝ) : Prop where
  /-- The strips are smooth. -/
  contMDiffOn_strip : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (S i) stripBox
  /-- Their images are open. -/
  isOpen_image : ∀ i, IsOpen (S i '' stripBox)
  /-- They have smooth inverses. -/
  contMDiffOn_inv : ∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (G i) (S i '' stripBox)
  /-- The inverses invert them. -/
  inv_apply : ∀ i, ∀ p ∈ stripBox, G i (S i p) = p
  /-- They are disjoint. -/
  disjoint_image : Pairwise fun i j => Disjoint (S i '' stripBox) (S j '' stripBox)
  /-- Exactly their two ends are in the boundary. -/
  strip_mem_boundary_iff : ∀ i, ∀ p ∈ stripBox,
    (S i p ∈ (𝓡∂ 2).boundary K ↔ p.1 = 0 ∨ p.1 = 1)

/-- The page of angle `π` without the binding. -/
def openPage {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
    (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) : Set M :=
  {q | π q = -1} \ ⋃ i, range (L i)

/-- The plane without the origin as the annulus beside the circle of radius `3 / 2`, outside it for
`σ = 1` and inside it for `σ = -1`; the closed unit disc covers a width of `1 / 2`. -/
def capPolar (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((3 / 2 + σ * (‖v‖ / √(3 + ‖v‖ ^ 2))) / ‖v‖ : ℝ) : ℂ) * ⟨v 0, v 1⟩

end FurtherProofs.ContactClass

end
