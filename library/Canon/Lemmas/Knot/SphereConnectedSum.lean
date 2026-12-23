/-
The genus and a knottedness criterion for connected sums of knots of the 3-sphere.
-/
import Canon.Lemmas.Knot.GenusSum
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SphereConnectedSum.Basic
import Canon.Lemmas.Knot.SummandGroup

/-!
# Connected sums in the 3-sphere: the genus

Additivity of the genus under the connected sum relation of the 3-sphere, and the fact that a sum
with a trefoil summand is knotted.
-/

open scoped Manifold
open Metric

namespace Knot

variable {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A connected sum in the 3-sphere one of whose summands is the left trefoil is knotted. -/
theorem IsSphereConnectedSum.not_isotopic_unknot_of_leftTrefoil
    (h : IsSphereConnectedSum leftTrefoil.toSphere K₂ K) : ¬ K.IsotopicB unknot.toSphere := by
  obtain ⟨k₁, k₂, k, i₁, -, i, hs⟩ := h
  have hs' : IsConnectedSum leftTrefoil k₂ k :=
    hs.congr (Link.isotopic_toSphere_iff.1 i₁).symm (Link.IsotopicB.refl k₂) (Link.IsotopicB.refl k)
  exact fun hK => hs'.not_isotopic_unknot_of_leftTrefoil
    (Link.isotopic_toSphere_iff.1 (i.symm.trans hK))

/-- The genus of a connected sum of two knots of the 3-sphere is the sum of their genera. -/
theorem IsSphereConnectedSum.genus_eq (h : IsSphereConnectedSum K₁ K₂ K) :
    genus K = genus K₁ + genus K₂ := by
  obtain ⟨k₁, k₂, k, h₁, h₂, h₃, hs⟩ := h
  rw [genus_eq_of_isotopic_sphere h₁, genus_eq_of_isotopic_sphere h₂,
    genus_eq_of_isotopic_sphere h₃, genus_toSphere, genus_toSphere, genus_toSphere]
  exact genus_eq_add_of_isConnectedSum hs

end Knot
