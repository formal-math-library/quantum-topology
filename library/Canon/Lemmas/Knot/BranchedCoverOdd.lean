/-
A lens space that doubly covers the 3-sphere with branching along a knot has odd order.
-/
import Canon.Manifold3.LensSpace
import Canon.Lemmas.BranchedCover.Meridian
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Manifold3.LensSpace.Covering

/-!
# The double branched covering of a knot is not a lens space of even order

If the lens space `L(p, m)`, with `p ≥ 1` and `m` coprime to `p`, is a double covering of the
3-sphere branched along a knot, then `p` is odd.

The group of a knot has only one non-trivial homomorphism to the group with two elements, and
the square of a meridian lifts to a loop that bounds a disc in the covering space.  So a
homomorphism from the fundamental group of the covering space to the group with two elements is
trivial on the loops that avoid the preimage of the knot
(`Canon/Lemmas/BranchedCover/Meridian.lean`).  The preimage of the knot does not disconnect the
sphere that covers `L(p, m)`, so the generator of the cyclic group of order `p` is the class of
such a loop; a cyclic group of even order, however, maps onto the group with two elements.

## Main results

* `Knot.Link.odd_of_isDoubleBranchedCover_lensSpace`: the order `p` is odd.
-/

open scoped Manifold
open Metric

namespace Knot.Link

/-- **A lens space that is the double branched covering of a knot has odd order.**  If the lens
space `L(p, m)`, with `p ≥ 1` and `m` coprime to `p`, is a double covering of the 3-sphere
branched along a knot, then `p` is odd. -/
theorem odd_of_isDoubleBranchedCover_lensSpace
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {p : ℕ} (hp : 0 < p) {m : ℤ}
    (hpm : IsCoprime (p : ℤ) m)
    {π : Manifold3.LensSpace p m → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : Manifold3.IsDoubleBranchedCover π K.carrier) : Odd p := by
  have hpc : PathConnectedSpace ↥(K.carrierᶜ) := pathConnectedSpace_complement_knot K
  have hne : K.carrier.Nonempty := ⟨K 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  set ζ : Circle := Circle.exp (2 * Real.pi / p) with hζdef
  have hζ : IsPrimitiveRoot ζ p := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  let _ : MulAction (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    Manifold3.ComplexSphere.cyclicMulAction ζ m
  have hf : IsQuotientCoveringMap (Manifold3.LensSpace.mk p m) (Subgroup.zpowers ζ) :=
    Manifold3.ComplexSphere.isQuotientCoveringMap_of_cyclic isQuotientMap_quotient_mk' hζ hp hpm
      (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p m))
  have := Manifold3.ComplexSphere.connectedSpace
  have := Manifold3.ComplexSphere.fact_finrank_real
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  -- the cyclic group of order `p` has no non-trivial homomorphism to the group with two elements
  have key : ∀ η : Subgroup.zpowers ζ →* Multiplicative (ZMod 2), η = 1 :=
    BranchedCover.monoidHom_eq_one_of_isQuotientCoveringMap hπ hne
      (fun x χ χ' hχ hχ' => monoidHom_zmod_two_eq_of_knot K x hχ hχ') hf
  by_contra hodd
  have h2 : 2 ∣ p := (Nat.not_odd_iff_even.1 hodd).two_dvd
  have e3 : Subgroup.zpowers ζ ≃* Multiplicative (ZMod (Nat.card (Subgroup.zpowers ζ))) :=
    (zmodCyclicMulEquiv inferInstance).symm
  have hc : Nat.card (Subgroup.zpowers ζ) = p := by
    rw [Nat.card_zpowers, ← hζ.eq_orderOf]
  rw [hc] at e3
  have h1 := congrArg (fun η' : Subgroup.zpowers ζ →* Multiplicative (ZMod 2) =>
    η' (e3.symm (Multiplicative.ofAdd 1)))
    (key ((AddMonoidHom.toMultiplicative (ZMod.castHom h2 (ZMod 2)).toAddMonoidHom).comp
      e3.toMonoidHom))
  have h3 : ZMod.castHom h2 (ZMod 2) 1 = 0 := by simpa using h1
  rw [map_one] at h3
  exact one_ne_zero h3

end Knot.Link
