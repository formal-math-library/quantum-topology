import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.SurfaceWeight

/-!
# The Euler weight is the value of the Euler characteristic theory

The proofs on rational surgery give every class of bordisms a weight, a complex number. The official
Euler characteristic theory sends every manifold to the complex line and every class of bordisms to
the multiplication by this number.

## Main results

* `eulerTQFT_map_apply`: the value of the theory on a class of bordisms.
* `eulerWeight_eq`: the weight is the image of `1`.
-/

open CategoryTheory BordismB

namespace Published3.Links.EulerWeight

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The Euler characteristic theory sends a class of bordisms to the multiplication by the weight of
the class. -/
theorem eulerTQFT_map_apply (κ ℓ : ℂ) (f : M ⟶ N) (z : ℂ) :
    ((eulerTQFT m κ ℓ).map f).hom z =
      FurtherProofs.RationalSurgery.BordismB.Hom.eulerWeight κ ℓ f * z := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  rfl

/-- The weight of a class of bordisms is the value of the Euler characteristic theory at `1`. -/
theorem eulerWeight_eq (κ ℓ : ℂ) (f : M ⟶ N) :
    FurtherProofs.RationalSurgery.BordismB.Hom.eulerWeight κ ℓ f =
      ((eulerTQFT m κ ℓ).map f).hom (1 : ℂ) := by
  rw [eulerTQFT_map_apply, mul_one]

end Published3.Links.EulerWeight
