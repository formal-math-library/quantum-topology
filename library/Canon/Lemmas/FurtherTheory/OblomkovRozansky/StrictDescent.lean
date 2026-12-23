import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictQuotient
import Canon.OblomkovRozansky.Descent
import Canon.OblomkovRozansky.Descent.Sections

/-!
# The descent of a strictly equivariant factorization

A factorization of zero on the triples `(X, Y, v)` that commutes with the Borel subgroup and has no
corrections is a complex of equivariant modules already.  Its descent is quasi-isomorphic to it: a
section `u` goes to the closed cochain `(b, z) ↦ b⁻¹ u (b z)` of degree zero.

## Main results

* `FurtherTheory.nonempty_sectionsComplex_iso`: the isomorphism in the derived category.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {P : MixedFactorization (freeTripleSpace n) fun _ => 0}
  (hP : ∀ T, T ≠ ∅ → P.diff T = 0) (hs : IsStrict P.rep P.rep 1 P.diff)

/-- The sections of a strictly equivariant factorization in its descent. -/
def toDescent : sectionsComplex P hs ⟶ (descent n).obj P :=
  toQuotient (identityMap n) hP hs

theorem bijective_homologyMap_toDescent :
    Function.Bijective (PeriodicComplex.homologyMap (toDescent hP hs)) :=
  bijective_homologyMap_toQuotient (identityMap n) hP hs

include hP in
/-- **A strictly equivariant factorization descends to itself.** -/
theorem nonempty_sectionsComplex_iso : Nonempty ((stableQuasiIsos n).Q.obj (sectionsComplex P hs) ≅
    (stableQuasiIsos n).Q.obj ((descent n).obj P)) :=
  nonempty_pushedComplex_iso (identityMap n) hP hs

end FurtherTheory
