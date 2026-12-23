import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Twisted
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereUnital
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereProductAssoc

/-!
# The sphere carrier and its unit

Over a universe `ℒ(1)` moves the points of every suspension spectrum of `S⁰` by
`k (v, x) = (k v, x)`.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open FoundationalLemmas.SphereLSpectrum
open WithLp (toLp)

noncomputable section

namespace FoundationalLemmas.SAlgebra

open SphereLSpectrum (allLevels)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (𝕃 : LinearIsometriesMonad.{u, u} U)
  (E : SuspensionSpectrum.{u, 0, u} (allLevels U) (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))))

/-- The `𝕃`-spectrum `E`, `k` acting by `(v, x) ↦ (k v, x)`. -/
def sphereCarrier : LSpectrum 𝕃 :=
  algebraOfTwisted 𝕃 (sphereTwisted E) (sphereTwisted_unit E)

/-- The unit of `sphereCarrier`: that of the suspension spectrum. -/
abbrev carrierUnit :
    SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) (sphereCarrier 𝕃 E).A.obj :=
  E.unit

/-- Maps out of `sphereCarrier` are given by their values on the unit. -/
theorem carrierUnit_universal (Y : Spectrum.{u, u} (allLevels U))
    (f : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y.obj) :
    ∃! φ : (sphereCarrier 𝕃 E).A ⟶ Y, ∀ V, (φ.hom.map V).comp ((carrierUnit 𝕃 E).map V) = f.map V :=
  E.universal Y f

/-- The unit of `sphereCarrier` is equivariant. -/
theorem act_carrierUnit (k : LinearIsometrySpace U U) (V : allLevels U) (v : V.1) :
    LSpectrum.act (sphereCarrier 𝕃 E) k V
        ((carrierUnit 𝕃 E).map V (OnePoint.some v, OnePoint.some 0)) =
      (carrierUnit 𝕃 E).map (mapIsometry k.toLinearIsometry V)
        (OnePoint.some ⟨k.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩, OnePoint.some 0) :=
  unit_act_algebraOfTwisted 𝕃 (sphereTwisted E) (sphereTwisted_unit E) k V v

variable [IsUniverse U]

end FoundationalLemmas.SAlgebra
