/-
The unified invariant of a homology sphere in the proofs and the official one.
-/
import Canon.Bridge.Proofs.Export.Surgery.CassonCoefficient
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedDetermined

/-!
# The unified invariant of an integral homology sphere

In the proofs the unified Witten–Reshetikhin–Turaev invariant of an integral homology sphere is the
element of the Habiro ring whose values at roots of unity are the invariants there.  Officially it
is computed by Habiro's formula `WRT.IsUnifiedSurgeryValue` from an admissible surgery link.  The
two agree for every integral homology sphere, along the isomorphism `HabiroRingB.toOther` of the two
Habiro rings.

## Main result

* `Published2.Links.SurgeryInvariant.isUnifiedWRTInvariant_iff`
-/

open scoped Manifold ContDiff

namespace Published2.Links.SurgeryInvariant

/-- For every oriented integral homology sphere `M`, an element of the Habiro ring is the unified
invariant of the proofs exactly when it is a value of the official formula. -/
theorem isUnifiedWRTInvariant_iff (M : Canon.ClosedOrientedManifold 3)
    (hM : Canon.IsIntegralHomologySphere M.carrier) (J : HabiroRingB) :
    M.IsUnifiedWRTInvariant hM (HabiroRingB.toOther J) ↔
      WRT.IsUnifiedSurgeryValue M.carrier (Manifold.Orientation.ofOther M.orientation) J := by
  have hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier :=
    (Manifold3.isIntegralHomologySphere_iff_other_of_bundled
      (BordismB.ClosedOrientedManifold.ofOther M)).2 hM
  have key : ∀ {K : HabiroRingB}, WRT.IsUnifiedSurgeryValue M.carrier
      (Manifold.Orientation.ofOther M.orientation) K →
        M.IsUnifiedWRTInvariant hM (HabiroRingB.toOther K) :=
    fun h => Export.isUnifiedWRTInvariant_toOther hM' h
  refine ⟨fun h => ?_, key⟩
  obtain ⟨K, hK⟩ := WRT.exists_isUnifiedSurgeryValue M.carrier
    (Manifold.Orientation.ofOther M.orientation) hM'
  rwa [HabiroRingB.toOther.injective (h.eq (key hK))]

end Published2.Links.SurgeryInvariant
