/-
The sets that the proofs call horoballs and the official horoballs.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.Horoball
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusp

/-!
# Horoballs as sets

The proofs call a set a horoball when it is the image of the region above some horizontal plane
under a Möbius transformation. Officially a horoball is a set about a given point at infinity. The
two notions agree when the point is left open.
-/

open Hyperbolic Set
open scoped MatrixGroups OnePoint

namespace Published2.Links.Horoball

open Hyperbolic.UpperHalfSpace (toOther toOther_smul)
open Published2.Horoball (IsHoroball)

/-- **The horoballs of the proofs are the official ones**: a set of points of the upper half-space
is a horoball in the sense of `Canon.UpperHalfSpace3.IsHoroball` exactly when it is an official open
horoball about some point at infinity. -/
theorem isHoroball_iff (B : Set Canon.UpperHalfSpace3) :
    Canon.UpperHalfSpace3.IsHoroball B ↔ ∃ x, IsHoroball x (toOther ⁻¹' B) := by
  have key : ∀ (g : SL(2, ℂ)) (h : ℝ),
      (fun p : Canon.UpperHalfSpace3 => g • p) '' {p | h < p.height} =
        Canon.horoball (fun _ : Unit => g) (fun _ => h) () := fun g h => by
    ext p
    rw [Canon.mem_horoball]
    exact ⟨fun ⟨q, hq, e⟩ => by subst e; simpa using hq, fun hp => ⟨_, hp, smul_inv_smul g p⟩⟩
  constructor
  · rintro ⟨g, h, hh, rfl⟩
    exact ⟨_, key g h ▸ isHoroball_preimage_horoball_iff.2 ⟨hh, rfl⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, -, hk⟩ := exists_horoball_eq hx
    exact ⟨k, 1, one_pos, (preimage_injective.2 toOther.surjective hk).trans (key k 1).symm⟩

end Published2.Links.Horoball
