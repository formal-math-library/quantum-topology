/-
Torsion in integral cohomology: the Bockstein of a class modulo `m`.
-/
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Torsion in integral cohomology: the Bockstein of a class modulo `m`

Integral cohomology is not the dual of integral homology.  Let `X` be a path-connected space
whose fundamental group has an element `g` with `g ^ m = 1` on which some homomorphism to `ℤ/m`
does not vanish; real projective spaces (`m = 2`) and lens spaces are examples, as is every
space whose fundamental group is cyclic of order `m ≥ 2`.  Then `H^2(X; ℤ)` has a non-zero class
`c` with `m c = 0`.  The Kronecker pairing of `c` with every homology class vanishes, since its
values are integers, so the map `H^2(X; ℤ) → Hom(H_2(X; ℤ), ℤ)` is not injective.

The class `c` is the Bockstein of the class of `H^1(X; ℤ/m)` attached to the homomorphism: lift
a cocycle `ψ` modulo `m` to an integral cochain `ψ̃`; the coboundary of `ψ̃` takes values
divisible by `m`, and `c` is the class of the quotient `θ`.  If `θ` were the coboundary of `η`,
then `ψ̃ - m η` would be an integral cocycle whose value on a loop representing `g` is not
divisible by `m`, whereas the homomorphism from the fundamental group to `ℤ` attached to an
integral cocycle kills `g`.

## Main results

* `AlgebraicTopology.singularCoboundary_comp_addMonoidHom`: the coboundary commutes with a
  change of coefficients.
-/

universe u v v' w

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The coboundary of singular cochains commutes with a change of coefficients: for an additive
map `f : A → B`, the coboundary of `f ∘ φ` is `f ∘ δ φ`. -/
theorem singularCoboundary_comp_addMonoidHom (R : Type w) [CommRing R] {A : Type v}
    [AddCommGroup A] [Module R A] {B : Type v'} [AddCommGroup B] [Module R B] (f : A →+ B)
    (n : ℕ) (φ : singularCochain X A n) :
    singularCoboundary R X B n (fun σ => f (φ σ)) =
      fun σ => f (singularCoboundary R X A n φ σ) := by
  funext σ
  simp only [singularCoboundary_apply_eq_sum, map_sum, map_zsmul]

/-- Every element of the fundamental group is the class of a loop. -/
theorem exists_fromPath_eq (x : X) (g : FundamentalGroup X x) :
    ∃ γ : Path x x, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  refine ⟨γ, ?_⟩
  change FundamentalGroup.fromPath (Quotient.mk _ γ) = g
  rw [hγ]

end FurtherProofs.RationalSurgery.AlgebraicTopology
