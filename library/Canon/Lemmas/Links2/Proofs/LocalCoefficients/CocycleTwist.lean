import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistOfCocycle
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.PairAnnihilator

/-!
# The local system of an integral cocycle

An integral singular `1`-cocycle `φ` on a space and a unit `u` of a commutative ring give a local
system of rank one, in which a path `γ` acts by the multiplication by `u ^ φ γ`.  The proofs give it
by the units `u ^ φ σ` of the singular edges `σ`.  This file proves that this is the official system
of rank one of the functor `γ ↦ u ^ φ γ` on the fundamental groupoid.  For the variable `T` of the
rational Laurent polynomials it is the local system of the infinite cyclic covering of `φ`.
-/

noncomputable section

open CategoryTheory Canon LaurentPolynomial

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {φ : SingularSimplex X 1 → ℤ}

/-- **The system of a cocycle.**  For every integral `1`-cocycle `φ` and every unit `u`, the units
`u ^ φ σ` of the edges, `EdgeTwist.ofCocycle`, are those of a functor `χ` from the fundamental
groupoid to the units exactly when `χ` sends the class of each path `p` to `u ^ φ p`. -/
theorem edgeTwistEquiv_ofCocycle_eq_iff (u : Rˣ)
    (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) :
    edgeTwistEquiv (EdgeTwist.ofCocycle u φ hφ) = χ ↔ ∀ {a b : X} (p : Path a b),
      (χ.map (FundamentalGroupoid.fromPath (.mk p)) : Rˣ) = u ^ φ (Hurewicz.pathSimplex p) := by
  refine ⟨fun h a b p => by subst h; rfl, fun h => ?_⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y γ => ?_
  induction γ using _root_.Quotient.inductionOn with | _ p => ?_
  exact (h p).symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The system of a cocycle, on fibres.**  In the official system of rank one given by
`EdgeTwist.ofCocycle u φ`, every fibre is `R` and each path `p` acts by the multiplication by
`u ^ φ p`. -/
theorem ofUnits_ofCocycle_map (u : Rˣ) (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) {a b : X}
    (p : Path a b) (r : R) :
    ((ofUnits (edgeTwistEquiv (EdgeTwist.ofCocycle u φ hφ))).map
      (FundamentalGroupoid.fromPath (.mk p))).hom r =
      ((u ^ φ (Hurewicz.pathSimplex p) : Rˣ) : R) * r :=
  rfl

/-- **The system of the infinite cyclic covering.**  In the official system of rank one given by
`EdgeTwist.laurentTwist`, for every integral `1`-cocycle `φ`, every fibre is the ring of rational
Laurent polynomials and each path `p` acts by the multiplication by `T ^ φ p`. -/
theorem ofUnits_laurentTwist_map (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) {a b : X}
    (p : Path a b) (r : ℚ[T;T⁻¹]) :
    ((ofUnits (edgeTwistEquiv (EdgeTwist.laurentTwist hφ))).map
      (FundamentalGroupoid.fromPath (.mk p))).hom r = T (φ (Hurewicz.pathSimplex p)) * r :=
  congrArg (fun q : ℚ[T;T⁻¹] => q * r) (val_laurentTUnit_zpow ℚ _)

end Published2.Links.LocalCoefficients
