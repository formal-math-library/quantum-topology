/-
Complex structures with holomorphic annuli.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Annulus
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Teichmuller

/-!
# Complex structures with annuli

The complex structures on a surface for which some ends extend to holomorphic annuli are a part of
the Teichmüller space.

## Main definitions

* `FurtherNotions.CircleCapping.capped`: this part.
* `FurtherNotions.CircleCapping.IsModel`: annuli to which all others can be moved.
-/

open Set Manifold Opposite Simplicial OpenClosedTFT StatementNotions.OpenModuli
open scoped ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {κ : Type} (Y : SurfaceFamily α β 0)
  (s : κ → Fin α.numOpen ⊕ Fin β.numOpen)

/-- The complex structures with annuli. -/
def capped : Y.teichmuller.Subcomplex where
  obj d := {x | ∃ J : Y.Structures d.unop.len, IsCapped (family J) s ∧ Quotient.mk _ J = x}
  map := by
    rintro d d' θ _ ⟨J, ⟨R, ρ, o, e, g, hR, hρ, he, h, hg, hJ⟩, rfl⟩
    exact ⟨J.comap θ.unop.toOrderHom, ⟨R, ρ, o, e, g, hR, hρ, he,
      fun b => h (ExtendedSimplex.map θ.unop.toOrderHom b), hg, fun b => hJ _⟩, rfl⟩

/-- Disjoint annuli that contain the ends `s k` of a surface. -/
def AreAnnuli (g : κ → EuclideanHalfSpace 2 → Y.carrier) : Prop :=
  ∃ (R ρ : ℝ) (o : Manifold.Orientation (𝓡∂ 2) Y.carrier)
    (e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → Y.carrier), 8 < R ∧ ρ < 1 ∧
      IsEnds R o e ∧ (∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → Y.ends default k z = e k z) ∧
      IsAnnuli o R ρ e s g

/-- The collars, the discs and annuli among the components, and the given annuli. -/
def fixedPart {Y : SurfaceFamily α β 0} (g : κ → EuclideanHalfSpace 2 → Y.carrier) :
    Set Y.carrier :=
  Y.collars ∪ {x | IsExceptional x} ∪ ⋃ k, g k '' annulus 1

/-- Annuli to which all others can be moved by an isotopy relative to the collars, and relative to
which isotopies extend. -/
structure IsModel (g : κ → EuclideanHalfSpace 2 → Y.carrier) : Prop where
  areAnnuli : AreAnnuli Y s g
  hasExtensions : (smoothIsotopyGroup (𝓡∂ 2) (fixedPart g)).HasExtensions
  mem_isotopyGroup : ∀ φ ∈ isotopyGroup (𝓡∂ 2) (Y.collars ∪ {x | IsExceptional x}),
    (∀ k, ∀ x ∈ annulus 1, φ (g k x) = g k x) → φ ∈ isotopyGroup (𝓡∂ 2) (fixedPart g)
  exists_mem : ∀ h, AreAnnuli Y s h →
    ∃ φ ∈ isotopyGroup (𝓡∂ 2) Y.collars, ∀ k, ∀ x ∈ annulus 1, φ (g k x) = h k x

end FurtherNotions.CircleCapping
