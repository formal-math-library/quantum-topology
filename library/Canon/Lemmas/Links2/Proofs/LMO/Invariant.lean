/-
The two notions of a value of the invariant of Le, Murakami and Ohtsuki agree.
-/
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.LMO.Universal
import Canon.LMO.ZInvariant
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.InvariantExistence
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.ClosedValue

/-!
# The LMO invariant of a closed oriented 3-manifold

A value of the invariant in the proofs, `Canon.ClosedOrientedManifold.IsLMOInvariant`, is the
sequence of its homogeneous parts, rational combinations of trivalent graphs.  An official value,
`LMO.IsValue`, is a formal series of trivalent graphs with complex coefficients.  The series of a
sequence of parts, read with complex coefficients, turns the values of the first kind into those of
the second, for every closed oriented 3-manifold.

## Main results

* `Published2.Links.LMO.isLMOInvariant_iff`: homogeneous rational parts are a value in the sense of
  the proofs exactly when their series is an official value.
* `Published2.Links.LMO.isValue_iff`: every official value is the series of such parts.
-/

noncomputable section

open Jacobi Canon.FiniteType

namespace Published2.Links.LMO

/-- The series with complex coefficients of a sequence of rational combinations of trivalent graphs:
its term of degree `d` is the part of degree `d` of the `d`-th combination. -/
def series (z : ℕ → TrivalentSpace ℚ) : Space.Completed ℂ :=
  Space.Completed.baseChange (algebraMap ℚ ℂ) (Space.Completed.ofTrivalentParts z)

/-- Homogeneous parts are determined by their series. -/
theorem eq_of_series_eq {z z' : ℕ → TrivalentSpace ℚ}
    (hz : ∀ d, TrivalentSpace.degreeProj ℚ d (z d) = z d)
    (hz' : ∀ d, TrivalentSpace.degreeProj ℚ d (z' d) = z' d) (h : series z = series z') :
    z = z' := by
  funext d
  rw [← Space.Completed.trivalentEquiv_component_ofTrivalentParts z d (hz d),
    ← Space.Completed.trivalentEquiv_component_ofTrivalentParts z' d (hz' d)]
  refine congrArg _ (Space.baseChange_empty_injective (algebraMap ℚ ℂ) ?_)
  rw [← Space.Completed.component_baseChange, ← Space.Completed.component_baseChange]
  exact congrArg _ h

/-- **The official values of the LMO invariant** of a closed oriented 3-manifold are the series of
the values in the sense of the proofs. -/
theorem isValue_iff (M : BordismB.ClosedOrientedManifold 3) (y : Space.Completed ℂ) :
    LMO.IsValue M y ↔ ∃ z, M.toOther.IsLMOInvariant z ∧ series z = y := by
  constructor
  · rintro ⟨k, L, hL, hM, rfl⟩
    have : ConnectedSpace M.toOther.carrier := hM.connectedSpace
    obtain ⟨F, hF⟩ := M.toOther.exists_isSurgeryPresentation_of_connected
    obtain ⟨z, hz⟩ := Canon.ClosedOrientedManifold.exists_isLMOInvariant hF
    exact ⟨z, hz, LMO.baseChange_ofTrivalentParts_eq_omegaSeries
      (@LMO.isIotaValue_iotaClass_modifiedIntegral) M hz hL hM⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨-, F, hF, -⟩ := id hz
    obtain ⟨k, L, -, -, -, -, -, hL, -, -, hM⟩ :=
      Kirby.exists_isMorse_isSurgery_of_isSurgeryPresentation hF
    exact ⟨k, L, hL, hM, (LMO.baseChange_ofTrivalentParts_eq_omegaSeries
      (@LMO.isIotaValue_iotaClass_modifiedIntegral) M hz hL hM).symm⟩

/-- **A value of the LMO invariant in the sense of the proofs** is a sequence of homogeneous
rational parts whose series is an official value. -/
theorem isLMOInvariant_iff (M : Canon.ClosedOrientedManifold 3) (z : ℕ → TrivalentSpace ℚ) :
    M.IsLMOInvariant z ↔ (∀ d, TrivalentSpace.degreeProj ℚ d (z d) = z d) ∧
      LMO.IsValue (BordismB.ClosedOrientedManifold.ofOther M) (series z) := by
  have hom : ∀ {w}, M.IsLMOInvariant w → ∀ d, TrivalentSpace.degreeProj ℚ d (w d) = w d :=
    fun hw d => by simpa using hw.degreeProj_eq d d
  refine ⟨fun hz => ⟨hom hz, (isValue_iff _ _).2 ⟨z, hz, rfl⟩⟩, fun ⟨hd, hv⟩ => ?_⟩
  obtain ⟨w, hw, e⟩ := (isValue_iff _ _).1 hv
  exact eq_of_series_eq hd (hom hw) e.symm ▸ hw

end Published2.Links.LMO

end
