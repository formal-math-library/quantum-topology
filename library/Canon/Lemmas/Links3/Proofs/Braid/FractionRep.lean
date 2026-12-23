import Canon.Lemmas.Braid.Homological.FractionRep
import Canon.Published3.Braid.ExtendedHomologyRep

/-!
# The homological representation with extended scalars

The proofs on the homological Lawrence–Krammer representation extend its scalars with
`Braid.coverHomologyRepBaseChange`.  This is the official `Published3.extendedHomologyRep`.
-/

namespace Published3.Links

/-- **Extension of scalars.**  For every algebra `K` over the ring of Laurent polynomials the
representation on `K ⊗ H_k` that the proofs use is the official one. -/
theorem coverHomologyRepBaseChange_eq_extendedHomologyRep (P : Finset (Metric.ball (0 : ℂ) 1))
    (k : ℕ) (K : Type*) [CommRing K] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) K] :
    Braid.coverHomologyRepBaseChange P k K = extendedHomologyRep P K k :=
  rfl

end Published3.Links
