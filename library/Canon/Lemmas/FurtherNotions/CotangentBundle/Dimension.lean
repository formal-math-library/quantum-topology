import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.FurtherNotions.CotangentBundle.SymmetricSymbols
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# The dimension of the cotangent bundle

On a smooth scheme of dimension `n` in characteristic zero every point has an affine neighbourhood
on which the symbols are standard smooth of relative dimension `n` over the functions.

## Main results

* `FurtherNotions.CotangentBundle.isStandardSmoothOfRelativeDimension_symmetricAlgebra`.
* `FurtherNotions.CotangentBundle.exists_isStandardSmoothOfRelativeDimension_functionSymbol`.
-/

universe u

noncomputable section

namespace FurtherNotions.CotangentBundle

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry

/-- The symmetric algebra of the derivations of a standard smooth algebra of relative dimension `n`
is standard smooth of relative dimension `n` over it. -/
theorem isStandardSmoothOfRelativeDimension_symmetricAlgebra (k : Type u) {A : Type u} [CommRing k]
    [CommRing A] [Nontrivial A] [Algebra k A] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    Algebra.IsStandardSmoothOfRelativeDimension n A (SymmetricAlgebra A (Derivation k A A)) := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k) (S := A)
  let b := Module.finBasisOfFinrankEq A Ω[A⁄k] (n := n) (Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := A) n))
  have h := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial A (Fin n)
  rw [Nat.card_fin] at h
  exact .of_algEquiv n (SymmetricAlgebra.equivMvPolynomial
    (b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation k A))).symm

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)
  [SmoothOfRelativeDimension n X.hom] (x : X.left)

/-- Every point of a smooth scheme of dimension `n` over a field has an affine neighbourhood whose
functions are standard smooth of relative dimension `n` over the field. -/
theorem exists_isStandardSmoothOfRelativeDimension_functions : ∃ U : X.left.affineOpens, x ∈ U.1 ∧
    Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, U.1) := by
  obtain ⟨U, -, V, hV, hx, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := X.hom) x
  obtain rfl : U = ⊤ := TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun p =>
    Subsingleton.elim (α := PrimeSpectrum k) (X.hom x) p ▸ e hx)
  exact ⟨⟨V, hV⟩, hx, (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).1 (add_zero n ▸
    h.comp (.equiv (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv))⟩

/-- Every point of a smooth scheme of dimension `n` in characteristic zero has an affine
neighbourhood on which the symbols are standard smooth of relative dimension `n` over the
functions. -/
theorem exists_isStandardSmoothOfRelativeDimension_functionSymbol [CharZero k] :
    ∃ U : X.left.affineOpens, x ∈ U.1 ∧
      (functionSymbol X U.1).IsStandardSmoothOfRelativeDimension n := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth n X.hom
  obtain ⟨U, hx, h⟩ := exists_isStandardSmoothOfRelativeDimension_functions X n x
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  have h' := (RingHom.IsStandardSmoothOfRelativeDimension.equiv (symmetricSymbols (k := k) U.2)).comp
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2
      (isStandardSmoothOfRelativeDimension_symmetricAlgebra k (A := Γ(X.left, U.1)) n))
  rw [zero_add] at h'
  exact ⟨U, hx, (RingHom.ext (symmetricSymbols_algebraMap U.2) :
    (symmetricSymbols U.2).toRingHom.comp (algebraMap _ _) = functionSymbol X U.1) ▸ h'⟩

end FurtherNotions.CotangentBundle
