import Canon.Lemmas.Links2.Proofs.LieSuper.Basic
import Canon.Published2.LieSuper.EnvelopingLift

/-!
# Maps out of the universal enveloping superalgebra

The universal enveloping superalgebras of the proofs and of the official library are isomorphic.
Under the isomorphism the extensions of linear maps, the parity automorphisms and the regular
representations are the same.

## Main statements

* `Published2.Links.SuperLie.envelopingLift_eq`
* `Published2.Links.SuperLie.envelopingEquiv_envelopingParity`
* `Published2.Links.SuperLie.envelopingEquiv_regularRepresentation`
-/

namespace Published2.Links.SuperLie

open Canon.FiniteType (koszulSign)

variable {K L A : Type*} [Field K] [AddCommGroup L] [Module K L] [Ring A] [Algebra K A]
  (g : Canon.FiniteType.LieSuperalgebra K L)

/-- The official extension of a linear map has the values of the map on the generators. -/
theorem officialLift_ι (h : LieSuperalgebraB K L) (f : L →ₗ[K] A)
    (hf : ∀ (i j : ZMod 2) (x y : L), x ∈ h.part i → y ∈ h.part j →
      f (h.bracket x y) = f x * f y - (-1 : K) ^ (i.val * j.val) • (f y * f x)) (x : L) :
    LieSuper.envelopingLift h f hf (_root_.LieSuper.UniversalEnveloping.ι h x) = f x :=
  _root_.LieSuper.UniversalEnveloping.lift_ι f _ x

/-- **The extensions agree**: the homomorphism from the enveloping superalgebra of the proofs that
extends a linear map is the official extension of this map. -/
theorem envelopingLift_eq (f : L →ₗ[K] A)
    (hf : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
      f (g.bracket x y) = f x * f y - koszulSign K i j • (f y * f x)) (u : g.EnvelopingAlgebra) :
    g.envelopingLift f hf u =
      LieSuper.envelopingLift (toOfficial g) f (fun _ _ x y hx hy => hf x hx y hy)
        (envelopingEquiv g u) := by
  refine DFunLike.congr_fun (f := g.envelopingLift f hf)
    (g := (LieSuper.envelopingLift (toOfficial g) f fun _ _ x y hx hy => hf x hx y hy).comp
      (envelopingEquiv g : g.EnvelopingAlgebra →ₐ[K] _)) (g.envelopingAlgebra_hom_ext fun x => ?_) u
  refine (g.envelopingLift_apply f hf x).trans ?_
  show f x = LieSuper.envelopingLift (toOfficial g) f _ (envelopingEquiv g (g.toEnvelopingAlgebra x))
  rw [envelopingEquiv_toEnvelopingAlgebra]
  exact (officialLift_ι (toOfficial g) f _ x).symm

/-- **The parity automorphisms agree**: the isomorphism of the enveloping superalgebras carries the
parity automorphism of the proofs to the official one. -/
theorem envelopingEquiv_envelopingParity (u : g.EnvelopingAlgebra) :
    envelopingEquiv g (g.envelopingParity u) =
      LieSuper.envelopingParity (toOfficial g) (envelopingEquiv g u) := by
  refine DFunLike.congr_fun
    (f := (envelopingEquiv g : g.EnvelopingAlgebra →ₐ[K] _).comp g.envelopingParity)
    (g := (LieSuper.envelopingParity (toOfficial g)).comp
      (envelopingEquiv g : g.EnvelopingAlgebra →ₐ[K] _)) (g.envelopingAlgebra_hom_ext fun x => ?_) u
  show envelopingEquiv g (g.envelopingParity (g.toEnvelopingAlgebra x)) =
    LieSuper.envelopingParity (toOfficial g) (envelopingEquiv g (g.toEnvelopingAlgebra x))
  rw [envelopingEquiv_toEnvelopingAlgebra, Canon.FiniteType.LieSuperalgebra.envelopingParity,
    g.envelopingLift_apply, LinearMap.comp_apply, envelopingEquiv_toEnvelopingAlgebra,
    LieSuper.envelopingParity, officialLift_ι]
  rfl

/-- **The regular representations agree**: the isomorphism of the enveloping superalgebras carries
the regular representation of the proofs to the official one. -/
theorem envelopingEquiv_regularRepresentation [NeZero (2 : K)] (x : L) (u : g.EnvelopingAlgebra) :
    envelopingEquiv g (g.regularRepresentation.toLinearMap x u) =
      LieSuper.regularRepresentation (toOfficial g) x (envelopingEquiv g u) := by
  rw [g.regularRepresentation_apply, map_mul, envelopingEquiv_toEnvelopingAlgebra]
  rfl

end Published2.Links.SuperLie
