/-
Closed surfaces of one genus in two descriptions.
-/
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Manifold3.GromovNorm.Proofs.Ends.TorusRecognition

/-!
# Closed surfaces of one genus in two descriptions

A closed surface whose first homology is free of rank `2 g` is homeomorphic to the standard surface
of genus `g`.

## Main results

* `FurtherTheorems.ZeroSurgery.isOfType_of_isSurfaceOfType`
-/

namespace FurtherTheorems.ZeroSurgery

/-- A closed surface of genus `g`, in the two descriptions. -/
theorem isOfType_of_isSurfaceOfType {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Canon.IsSurfaceOfType g 0 S) : Surface.IsOfType S g 0 0 := by
  obtain ⟨θ⟩ := Manifold3.GromovThurston.nonempty_homeomorph_of_isSurfaceOfType
    (Surface.isSurfaceOfType_standard g) hS
  exact Surface.isOfType_of_homeomorph_standard θ.symm

end FurtherTheorems.ZeroSurgery
