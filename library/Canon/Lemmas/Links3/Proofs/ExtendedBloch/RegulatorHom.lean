import Canon.Published3.Bloch.Regulator

/-!
# The regulator homomorphism

The homomorphism by which the proofs extend the regulator to the extended pre-Bloch group is the
official one.
-/

namespace Published3.Links.RegulatorHom

/-- **The regulator homomorphism** of the proofs is the official one. -/
theorem regulatorHom_eq : ExtendedBloch.regulatorHom = Published3.regulatorHom :=
  rfl

end Published3.Links.RegulatorHom
