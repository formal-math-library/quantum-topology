import Canon.Lemmas.Links.Proofs.RingTheory.PrimeRing
import Canon.Other.Proofs.Algebra.AlmostAzumaya
import Canon.RingTheory.AlmostAzumaya

/-!
# Affine almost Azumaya algebras

The library holds affine almost Azumaya algebras twice: as `IsAffineAlmostAzumaya`, over a field,
and as `Canon.IsAffineAlmostAzumaya`, over a commutative ring. Over a field they agree.

## Main results

* `Published.Links.AlmostAzumaya.isAffineAlmostAzumaya_iff`: the equivalence.
-/

namespace Published.Links.AlmostAzumaya

/-- The affine almost Azumaya algebras `Canon.IsAffineAlmostAzumaya` over a field are the affine
almost Azumaya algebras `IsAffineAlmostAzumaya`, which are defined over fields only. -/
theorem isAffineAlmostAzumaya_iff (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    Canon.IsAffineAlmostAzumaya k A ↔ IsAffineAlmostAzumaya k A :=
  ⟨fun h => ⟨h.finiteType, (PrimeRing.isPrimeRing_iff_isPrimeRingB A).1 h.isPrimeRing,
      h.finite_center⟩,
    fun h => ⟨h.1, (PrimeRing.isPrimeRing_iff_isPrimeRingB A).2 h.2.1, h.2.2⟩⟩

end Published.Links.AlmostAzumaya
