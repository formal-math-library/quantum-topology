/-
The data of a saddle between two frames.
-/
import Canon.Knot.Movie

/-!
# The window of a saddle

A saddle step holds a window, a height, a time and a profile.  They are given a name here, so that
its surface can be cut into the part over the window and the rest.

## Main definitions

* `FurtherNotions.HaydenSundberg.IsSaddleAt`.
-/

open Knot Set
open scoped Manifold

namespace FurtherNotions.HaydenSundberg

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The cobordism is a saddle at the time `τ`: over the image of the square under `e` it lies at
the height `h` and its level is the curve `p² = γ q t`, and elsewhere it stands still. -/
def IsSaddleAt (E : LinkCobordism F.link G.link)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (h τ : ℝ) (γ : ℝ → ℝ → ℝ) :
    Prop :=
  0 < τ ∧ τ < 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder (e '' unitSquare) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder (e '' unitSquare) →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ ∃ z, e z = Diagram.vertProj x ∧ z 0 ^ 2 = γ (z 1) t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1, γ q t < 1) ∧
    ((∀ t ∈ Icc (0 : ℝ) 1, (t < τ → IsThroughProfile fun q => γ q t) ∧
        (τ < t → IsCutProfile fun q => γ q t)) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, (t < τ → IsCutProfile fun q => γ q t) ∧
        (τ < t → IsThroughProfile fun q => γ q t))

/-- A saddle step has such data. -/
theorem exists_isSaddleAt (hs : IsSaddleStep F G E s) : ∃ e h τ γ, IsSaddleAt E e h τ γ := by
  obtain ⟨e, h, τ, γ, h0, h1, hout, hin, hlt, hp, -⟩ := hs
  exact ⟨e, h, τ, γ, h0, h1, hout, hin, hlt, hp⟩

end FurtherNotions.HaydenSundberg
