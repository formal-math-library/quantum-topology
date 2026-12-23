/-
The group of the unknot of the 3-sphere.
-/
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The group of the unknot of the 3-sphere

The unknot of the 3-sphere, `Knot.unknot.toSphere`, is the great circle `x₂ = x₃ = 0`.  Its
complement is homotopy equivalent to a circle, so the fundamental group of the complement is
infinite cyclic at every base point.

* `Knot.carrier_unknot_toSphere_eq_greatCircle`: the image of the unknot is the great circle
  `Sphere3.greatCircle`.
* `Knot.unknotGroupEquiv`: the fundamental group of the complement is `ℤ`.
* `Knot.card_unknotGroup_monoidHom`: its homomorphisms to a group `G` are as many as the elements
  of `G`.
* `Knot.monoidHom_unknotGroup_eq_one`: a homomorphism from a finite group to it is trivial.
* `Knot.unknotGroup_mul_comm`: it is commutative.
* `Knot.exists_notMem_carrier_unknot_toSphere`: the complement is not empty.
-/

open Metric

namespace Knot

/-- The image of the unknot of the 3-sphere is the great circle `x₂ = x₃ = 0`. -/
theorem carrier_unknot_toSphere_eq_greatCircle :
    unknot.toSphere.carrier = Sphere3.greatCircle := by
  rw [OpenBook.carrier_unknot_toSphere]
  ext x
  exact OpenBook.mem_axis_iff

/-- The fundamental group of the complement of the unknot of the 3-sphere is infinite cyclic, at
every base point. -/
noncomputable def unknotGroupEquiv (x : ↥(unknot.toSphere.carrierᶜ)) :
    FundamentalGroup ↥(unknot.toSphere.carrierᶜ) x ≃* Multiplicative ℤ :=
  (FundamentalGroup.mulEquivOfHomotopyEquiv (Homeomorph.setCongr
    (congrArg compl carrier_unknot_toSphere_eq_greatCircle)).toHomotopyEquiv x).trans
    (Sphere3.fundamentalGroupGreatCircleCompl _)

/-- The homomorphisms from the group of the unknot of the 3-sphere to a group `G` are as many as
the elements of `G`. -/
theorem card_unknotGroup_monoidHom (x : ↥(unknot.toSphere.carrierᶜ)) (G : Type*) [Group G] :
    Nat.card (FundamentalGroup ↥(unknot.toSphere.carrierᶜ) x →* G) = Nat.card G := by
  rw [← Sphere3.card_fundamentalGroup_greatCircleCompl_monoidHom
    ((Homeomorph.setCongr (congrArg compl carrier_unknot_toSphere_eq_greatCircle)) x) G]
  exact Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv
    (FundamentalGroup.mulEquivOfHomotopyEquiv (Homeomorph.setCongr
      (congrArg compl carrier_unknot_toSphere_eq_greatCircle)).toHomotopyEquiv x))

/-- A homomorphism from a finite group to the group of the unknot of the 3-sphere is trivial. -/
theorem monoidHom_unknotGroup_eq_one {G : Type*} [Group G] [Finite G]
    (x : ↥(unknot.toSphere.carrierᶜ)) (f : G →* FundamentalGroup ↥(unknot.toSphere.carrierᶜ) x) :
    f = 1 := by
  ext g
  apply (unknotGroupEquiv x).injective
  rw [MonoidHom.one_apply, map_one]
  have h1 : unknotGroupEquiv x (f g) ^ orderOf g = 1 := by
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  have h2 : orderOf g • Multiplicative.toAdd (unknotGroupEquiv x (f g)) = 0 := by
    rw [← toAdd_pow, h1, toAdd_one]
  have h3 : Multiplicative.toAdd (unknotGroupEquiv x (f g)) = 0 := by
    rcases smul_eq_zero.1 h2 with h | h
    · exact absurd h (orderOf_pos g).ne'
    · exact h
  exact Multiplicative.toAdd.injective h3

/-- The group of the unknot of the 3-sphere is commutative. -/
theorem unknotGroup_mul_comm (x : ↥(unknot.toSphere.carrierᶜ))
    (a b : FundamentalGroup ↥(unknot.toSphere.carrierᶜ) x) : a * b = b * a := by
  apply (unknotGroupEquiv x).injective
  rw [map_mul, map_mul, mul_comm]

/-- Some point of the 3-sphere does not lie on the unknot. -/
theorem exists_notMem_carrier_unknot_toSphere :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∉ unknot.toSphere.carrier := by
  have h : (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (PiLp.norm_single 2 (fun _ : Fin 4 => ℝ) 2 (1 : ℝ)).trans norm_one
  refine ⟨⟨_, h⟩, ?_⟩
  rw [carrier_unknot_toSphere_eq_greatCircle]
  intro hx
  have h2 : (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 2 = 0 := hx.1
  simp at h2

end Knot
