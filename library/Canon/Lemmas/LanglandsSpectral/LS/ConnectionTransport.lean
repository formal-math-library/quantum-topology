import Canon.ClassicalLanglands.AssociatedDeRham

/-!
# The transport of a connection

The underlying map of the transport of a connection along the first factor, spelled out.

## Main results

* `LanglandsSpectral.connectionTransport_hom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace LanglandsSpectral

/-- Transporting along a connection: first its inverse, then the projection. -/
theorem connectionTransport_hom {B : Scheme.{u}} {G : Over B} [GrpObj G] {X S : Over B}
    [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ S)} (c : P.ConnectionAlongFst) :
    c.transport.hom = c.iso.inv.hom ≫ P.pullbackFst (firstSnd X ▷ S) :=
  rfl

end LanglandsSpectral

end
