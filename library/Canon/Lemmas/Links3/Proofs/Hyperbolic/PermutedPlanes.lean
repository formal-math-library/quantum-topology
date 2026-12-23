import Canon.Lemmas.Hyperbolic.Reflection.Recognition
import Canon.Lemmas.Hyperbolic.Reflection.TileLocallyFinite
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane
import Canon.Published3.Hyperbolic.PlaneNormal

/-!
# Opposite planes and families permuted by a group

The opposite of a wall is the oriented plane with the opposite orientation.  For a right-angled
family it is enough that every isometry of a group carries planes of the family to planes of the
family: as different planes have different functions, the indices are permuted.

## Main results

* `neg_eq`: the opposite planes are equal.
* `isPermutedBy_iff`: the two notions of a family permuted by a group agree.
-/

namespace Published3.Links.OrientedPlane

open _root_.Hyperbolic (RightAngledWalls UpperHalfSpace Wall)
open Published3.Hyperbolic

/-- **The opposite orientation.**  The opposite of a wall is the reversed oriented plane. -/
theorem neg_eq (u : Wall) : planeEquiv u.neg = (planeEquiv u).reverse :=
  rfl

/-- **Families permuted by a group.**  A group of isometries permutes the walls of a right-angled
family exactly when it permutes the family of oriented planes. -/
theorem isPermutedBy_iff {ι : Type*} {P : RightAngledWalls ι}
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} :
    P.IsPermutedBy Γ ↔ OrientedPlane.IsPermutedBy (fun i => planeEquiv (P.wall i)) Γ := by
  have hside : ∀ i j p q, (P.wall j).value q = (P.wall i).value p ↔
      (planeEquiv (P.wall j)).side q = (planeEquiv (P.wall i)).side p := fun i j p q => by
    rw [value_eq, value_eq, mul_right_inj' two_ne_zero]
  refine ⟨fun h γ hγ => ?_, fun h γ hγ i => ?_⟩
  · choose f hf using h γ hγ
    choose f' hf' using h γ⁻¹ (inv_mem hγ)
    refine ⟨⟨f, f', fun i => P.eq_of_value_eq fun p => ?_, fun i => P.eq_of_value_eq fun p => ?_⟩,
      fun i p => (hside i (f i) p (γ p)).1 (hf i p)⟩
    · rw [← hf i p, ← hf' (f i) (γ p), IsometryEquiv.inv_apply_self]
    · rw [← hf' i p, ← hf (f' i) (γ⁻¹ p), IsometryEquiv.apply_inv_self]
  · obtain ⟨σ, hσ⟩ := h γ hγ
    exact ⟨σ i, fun p => (hside i (σ i) p (γ p)).2 (hσ i p)⟩

end Published3.Links.OrientedPlane
