/-
The twist of bundles with connection by torsors of the centre.
-/
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.InducedConnections
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.ProductSystems
import Canon.Lemmas.SatakeTheory.Unique.CentreProduct

/-!
# The twist of bundles with connection by torsors of the centre

Let `Z` be the centre of an affine group `G` over a field and `X` a smooth curve.  A torsor `E` of
`Z` with connection on `X` twists the torsors `P` of `G` with connection: `P ×^Z E` is induced from
the fibre product of `P` and `E` along multiplication `G × Z ⟶ G`.

## Main definitions

* `LanglandsStatement.centreTwist hi E`: the twist, as a functor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands SatakeTheory SatakeTheory.MainEquivalence WithConv
open scoped TensorProduct

namespace LanglandsStatement

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k H Hz : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing Hz]
  [HopfAlgebra k Hz]

variable (k H Hz) in
/-- The spectrum of a tensor product is the product of the spectra. -/
theorem isIso_lift_includeBialgHom :
    IsIso (lift (algHomEquivSpec (FDComod.includeLeftBialgHom k H Hz : H →ₐ[k] H ⊗[k] Hz))
      (algHomEquivSpec (FDComod.includeRightBialgHom k H Hz : Hz →ₐ[k] H ⊗[k] Hz))) :=
  isIso_specTensorHom

variable {i : H →ₐc[k] Hz} (hi : IsCentreInclusion i)

/-- Multiplication by the centre, on spectra. -/
theorem lift_centralMul :
    lift (algHomEquivSpec (FDComod.includeLeftBialgHom k H Hz : H →ₐ[k] H ⊗[k] Hz))
        (algHomEquivSpec (FDComod.includeRightBialgHom k H Hz : Hz →ₐ[k] H ⊗[k] Hz)) ≫
      centralMul (algHomEquivSpec (i : H →ₐ[k] Hz)) =
        algHomEquivSpec (centreComul hi : H →ₐ[k] H ⊗[k] Hz) := by
  rw [centralMul, MonObj.comp_mul, lift_fst, lift_snd_assoc, ← algHomEquivSpec_comp]
  exact (algHomEquivSpec_mul (toConv _) (toConv _)).symm

include hi in
/-- Multiplication by the centre is a homomorphism. -/
theorem isMonHom_centralMul_algHomEquivSpec :
    IsMonHom (centralMul (algHomEquivSpec (i : H →ₐ[k] Hz))) := by
  have := isIso_lift_includeBialgHom k H Hz
  have := LanglandsTheory.BunPicard.isMonHom_lift
    (algHomEquivSpec (FDComod.includeLeftBialgHom k H Hz : H →ₐ[k] H ⊗[k] Hz))
    (algHomEquivSpec (FDComod.includeRightBialgHom k H Hz : Hz →ₐ[k] H ⊗[k] Hz))
  rw [(IsIso.eq_inv_comp _).2 (lift_centralMul hi), ← asIso_inv]
  infer_instance

variable [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (E : TorsorWithConnection ((Spec (.of Hz)).asOver (Spec (.of k))) X)

/-- **The twist of bundles with connection** on a curve by a torsor `E` of the centre with
connection. -/
def centreTwist : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) ⥤
    LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
  have := isMonHom_centralMul_algHomEquivSpec hi
  systemTwist (centralMul (algHomEquivSpec (i : H →ₐ[k] Hz))) E

end LanglandsStatement

end
