import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Minkowski

/-!
# Isometric truncated tetrahedra

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.isIsometric_iff_exists_isometryEquiv`: truncated tetrahedra
  are isometric exactly when an isometry of the metric space `H³` carries one to the other.
-/

noncomputable section

open Real Set

namespace UpperHalfSpace

/-- Two pairs of points have the same Minkowski pairing exactly when they have the same hyperbolic
distance. -/
theorem pairing_toMinkowski_eq_iff {p q p' q' : UpperHalfSpace} :
    minkowskiPairing (toMinkowski p) (toMinkowski q) =
        minkowskiPairing (toMinkowski p') (toMinkowski q') ↔
      dist (toCoord p) (toCoord q) = dist (toCoord p') (toCoord q') := by
  rw [← cosh_dist_toCoord, ← cosh_dist_toCoord]
  exact cosh_strictMonoOn.injOn.eq_iff (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg)

/-- **Isometric truncated tetrahedra** are those of which an isometry of the metric space `H³`
carries one to the other. -/
theorem TruncatedTetrahedron.isIsometric_iff_exists_isometryEquiv {T T' : TruncatedTetrahedron} :
    T.IsIsometric T' ↔ ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      g '' (toCoord '' T.toSet) = toCoord '' T'.toSet := by
  constructor
  · rintro ⟨f, hf, hT⟩
    refine ⟨.mk ((toCoord.toEquiv.symm.trans f).trans toCoord.toEquiv) (.of_dist_eq fun a b => ?_),
      ?_⟩
    · obtain ⟨a, rfl⟩ := toCoord.surjective a
      obtain ⟨b, rfl⟩ := toCoord.surjective b
      simpa using pairing_toMinkowski_eq_iff.1 (hf a b)
    · rw [← hT, image_image, image_image]
      exact image_congr fun p _ => by simp
  · rintro ⟨g, hg⟩
    refine ⟨(toCoord.toEquiv.trans g.toEquiv).trans toCoord.toEquiv.symm, fun p q =>
      pairing_toMinkowski_eq_iff.2 ?_, ?_⟩
    · simpa using g.dist_eq (toCoord p) (toCoord q)
    · refine toCoord.injective.image_injective (hg ▸ ?_)
      rw [image_image, image_image]
      exact image_congr fun p _ => by simp

end UpperHalfSpace

end
