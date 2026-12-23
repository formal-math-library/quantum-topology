import Canon.Lemmas.GeometricCanonicalBasis.LineAction
import Canon.Lemmas.GeometricCanonicalBasis.SplitRepresentation

/-!
# Polynomials on representations with a decomposition into lines

The classes of the lines of a representation with a decomposition into lines act on the direct
images of the constant sheaf of the scheme of these representations.

## Main definitions

* `lineScheme`: the representations with a decomposition into lines that gives a stable flag.
* `splitAction`: the morphisms given by the polynomials in the classes of the lines.
* `AgreeOnSums`: two morphisms from schemes of such representations only depend on the
  representation and on the sums of the lines.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {N n : ℕ} {ℓ : ℕ} [Fact ℓ.Prime]
  {w w' : Fin n → I} {S : Scheme.{u}}

variable (out inn k N w) in
/-- The representations with a decomposition into lines such that the sums of the lines from a
number on are stable. -/
noncomputable abbrev lineScheme : Scheme.{u} := splitScheme out inn k N w fun _ r s => r ≤ s

/-- The morphisms given by the polynomials in the classes of the lines. -/
noncomputable abbrev splitAction (c : LineClass ℓ k (Fin N)) (p : lineScheme out inn k N w ⟶ S) :
    MvPolynomial (Fin n) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
      ∀ i : ℤ, ShiftedHom (constant ℓ S) (direct ℓ p) i :=
  c.lineAction (splitMap out inn k N w _ ≫ repSpace out inn k (fun _ => N) ↘ Spec (.of k)) p
    (splitLine out inn k N w _)

open Classical in
/-- The morphisms `p` and `p'` to `S` only depend on the representation and on the sums of the lines
at the vertices. -/
def AgreeOnSums (p : lineScheme out inn k N w ⟶ S) (p' : lineScheme out inn k N w' ⟶ S) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ lineScheme out inn k N w) (g' : T ⟶ lineScheme out inn k N w'),
    g ≫ splitMap out inn k N w _ = g' ≫ splitMap out inn k N w' _ →
    (∀ i, ∑ r with w r = i, (splitLine out inn k N w _ r).map g.appTop =
      ∑ r with w' r = i, (splitLine out inn k N w' _ r).map g'.appTop) → g ≫ p = g' ≫ p'

end ComparisonTheorems.GeometricCanonicalBasis
