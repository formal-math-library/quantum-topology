import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.ComplRestrict

/-!
# The Stiefel–Whitney classes of a pull-back

Let `E` be a real vector bundle over `B` and `g : B' → B` a continuous map.  The pull-back
bundle `g^* E` over `B'` has the fibre `E (g b')` over `b'`, and its total space maps to that of
`E` by the identity on every fibre.  This map pulls a fundamental cohomology class of `E` back
to one of `g^* E`, and the cup products and the Steenrod squares are natural, so the classes
`w_i` of `g^* E` are the pull-backs of the classes `w_i` of `E`, when both bundles have them.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.forget_map`: the forgetful
  homomorphism is natural. -/

universe u v w

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

/-- The forgetful homomorphism `H^n(X, S) → H^n(X)` commutes with the maps induced by a map of
pairs. -/
theorem relativeCohomology.forget_map (R : Type w) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A]
    {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y)) (hf : Set.MapsTo f S T)
    (c : relativeCohomology R Y A T n) :
    relativeCohomology.forget R X A S n (relativeCohomology.map R A n f hf c) =
      singularCohomologyB.map R A n f (relativeCohomology.forget R Y A T n c) := by
  induction c using Submodule.Quotient.induction_on with
  | _ φ => rfl

end FurtherProofs.DInvariant.AlgebraicTopology
