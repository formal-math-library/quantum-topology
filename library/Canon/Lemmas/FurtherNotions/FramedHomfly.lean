/-
The skein of the plane is free of rank one on the empty link.
-/
import Canon.Lemmas.Homfly.PlaneValue.Equiv
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The basis of the skein of the plane

For units `x`, `v` and an invertible `z` every element of the framed Homfly skein of the plane is
the value `Homfly.planeValue` times the empty link, so the empty link is a basis.

## Main results

* `FurtherNotions.FramedHomfly.planeValue_smul_empty`: an element is its value times the empty link.
* `FurtherNotions.FramedHomfly.exists_basis`: the skein is free of rank one on the empty link, with
  the value as coordinate.
-/

noncomputable section

namespace FurtherNotions.FramedHomfly

open Homfly Set

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z)

/-- **Every element of the skein of the plane is its value times the empty link.** -/
theorem planeValue_smul_empty (a : ClosedSkein (univ : Set ℂ) x v z) :
    planeValue x v hz a • ClosedSkein.mk x v z (ClosedLink.empty univ) = a := by
  obtain ⟨z', hz'⟩ := hz.exists_left_inv
  obtain ⟨H, hH, -⟩ := exists_planeEquiv_of_linearMap x v hz hz' (planeValue x v hz)
    (planeValue_mk x v hz)
  have h1 : H (ClosedSkein.mk x v z (ClosedLink.empty univ)) = 1 := by
    rw [hH, planeInvariant_empty]
  obtain ⟨c, rfl⟩ : ∃ c : R, c • ClosedSkein.mk x v z (ClosedLink.empty univ) = a :=
    ⟨H a, H.injective (by rw [map_smul, h1, smul_eq_mul, mul_one])⟩
  rw [map_smul, planeValue_empty, smul_eq_mul, mul_one]

/-- **The skein of the plane is free of rank one on the empty link**, and the coordinate of an
element is its value. -/
theorem exists_basis :
    ∃ b : Module.Basis Unit R (ClosedSkein (univ : Set ℂ) x v z),
      b () = ClosedSkein.mk x v z (ClosedLink.empty univ) ∧
        ∀ a, b.repr a () = planeValue x v hz a := by
  let e : ClosedSkein (univ : Set ℂ) x v z ≃ₗ[R] R :=
    LinearEquiv.ofLinearMap (planeValue x v hz)
      (LinearMap.toSpanSingleton R _ (ClosedSkein.mk x v z (ClosedLink.empty univ)))
      (LinearMap.ext_ring (by simp [planeValue_empty]))
      (LinearMap.ext fun a => planeValue_smul_empty x v hz a)
  exact ⟨(Module.Basis.singleton Unit R).map e.symm, by simp [e], fun a => by simp [e]⟩

end FurtherNotions.FramedHomfly
