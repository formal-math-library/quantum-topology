import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineScheme
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.AffineScheme

/-!
# Affine schemes almost of finite type

Over a `ℚ`-algebra, the spectrum of an animated algebra is a scheme almost of finite type exactly
when it is locally almost of finite type: it is a derived stack, covered by itself, and the spectrum
of the ring of components underlies it.

## Main results

* `FurtherNotions.DerivedAlgebras.isSchemeAlmostFiniteType_spec_iff`
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry AlgebraicGeometry

namespace FurtherNotions.DerivedAlgebras

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Affine schemes almost of finite type.** Over a `ℚ`-algebra the spectrum of an animated
algebra is a scheme almost of finite type exactly when it is locally almost of finite type. -/
theorem isSchemeAlmostFiniteType_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Spec A).IsSchemeAlmostFiniteType ↔
      (Prestack.Spec A).IsLocallyAlmostOfFiniteType := by
  refine ⟨fun h => h.2.1, fun h => ?_⟩
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_spec A
  have : IsAffine ((algSpec (CommRingCat.of k)).obj
      (op ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)))).left :=
    inferInstanceAs (IsAffine (Spec _))
  exact ⟨isQuasiCompactScheme_spec A, h, _, e, he, inferInstance⟩

end FurtherNotions.DerivedAlgebras
