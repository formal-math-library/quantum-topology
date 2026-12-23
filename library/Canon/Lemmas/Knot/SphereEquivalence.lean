/-
Links in Euclidean 3-space and in the 3-sphere have the same isotopy classes.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# Links in `ℝ³` and in `S³`

The passage `Knot.Link.toSphere` from links in `ℝ³` to links in the 3-sphere `S³ = ℝ³ ∪ {∞}`
induces a bijection on isotopy classes:

* `Knot.Link.exists_isotopic_toSphere`: every link in `S³` is isotopic to `k.toSphere` for some
  link `k` in `ℝ³`;
* `Knot.Link.isotopic_toSphere_iff`: two links in `ℝ³` are isotopic in `ℝ³` if and only if they
  are isotopic in `S³`.

The same holds for the equivalence of oriented links and of unoriented links
(`Knot.Link.equivalent_toSphere_iff`, `Knot.Link.unorientedEquivalent_toSphere_iff`).  So a
statement about links in `S³` up to isotopy is a statement about links in `ℝ³` up to isotopy, and
conversely.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric Set

namespace Knot

namespace Link

variable {n : ℕ}

/-- **Every link in the 3-sphere comes from a link in `ℝ³`**: it is isotopic to the image of a
link in `ℝ³` under the inverse stereographic projection. -/
theorem exists_isotopic_toSphere (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB k.toSphere :=
  exists_isotopic_map_stereoInv L

/-- **Every link in the 3-sphere is a rotated copy of a link of `ℝ³`**: some rotation `A` of the
sphere carries the link `L` onto `k.toSphere` for a link `k` in `ℝ³`, and `L` is isotopic to its
rotated copy. -/
theorem exists_rotate_eq_toSphere (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      L.rotate A = k.toSphere ∧ L.IsotopicB (L.rotate A) :=
  exists_rotate_eq_map_stereoInv L

/-- **Links in `ℝ³` that are isotopic in the 3-sphere are isotopic in `ℝ³`.** -/
theorem isotopic_of_isotopic_toSphere {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : k.toSphere.IsotopicB k'.toSphere) : k.IsotopicB k' :=
  isotopic_of_isotopic_map_stereoInv h

/-- Two links in `ℝ³` are isotopic in the 3-sphere if and only if they are isotopic in `ℝ³`. -/
theorem isotopic_toSphere_iff {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    k.toSphere.IsotopicB k'.toSphere ↔ k.IsotopicB k' :=
  isotopic_map_stereoInv_iff

/-- Two links in `ℝ³` whose images in the 3-sphere are both isotopic to one link of the 3-sphere
are isotopic in `ℝ³`: the link of `ℝ³` that represents a link of `S³` is unique up to isotopy. -/
theorem isotopic_of_isotopic_toSphere_both
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB k.toSphere)
    (h' : L.IsotopicB k'.toSphere) : k.IsotopicB k' :=
  isotopic_of_isotopic_toSphere (h.symm.trans h')

/-- Two links in `ℝ³` are equivalent as oriented links in the 3-sphere if and only if they are
equivalent as oriented links in `ℝ³`. -/
theorem equivalent_toSphere_iff {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    k.toSphere.Equivalent k'.toSphere ↔ k.Equivalent k' := by
  constructor
  · rintro ⟨σ, h⟩
    have h' : (k.reindex σ).toSphere.IsotopicB k'.toSphere := h
    exact ⟨σ, isotopic_of_isotopic_toSphere h'⟩
  · rintro ⟨σ, h⟩
    have h' : (k.reindex σ).toSphere.IsotopicB k'.toSphere := isotopic_toSphere_iff.2 h
    exact ⟨σ, h'⟩

/-- Two links in `ℝ³` are equivalent as unoriented links in the 3-sphere if and only if they are
equivalent as unoriented links in `ℝ³`. -/
theorem unorientedEquivalent_toSphere_iff {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    k.toSphere.UnorientedEquivalent k'.toSphere ↔ k.UnorientedEquivalent k' := by
  constructor
  · rintro ⟨σ, ε, h⟩
    have h' : ((k.reindex σ).reorient ε).toSphere.IsotopicB k'.toSphere := h
    exact ⟨σ, ε, isotopic_of_isotopic_toSphere h'⟩
  · rintro ⟨σ, ε, h⟩
    have h' : ((k.reindex σ).reorient ε).toSphere.IsotopicB k'.toSphere :=
      isotopic_toSphere_iff.2 h
    exact ⟨σ, ε, h'⟩

/-- Every link in the 3-sphere is equivalent, as an oriented link, to the image of a link
in `ℝ³`. -/
theorem exists_equivalent_toSphere (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.Equivalent k.toSphere := by
  obtain ⟨k, hk⟩ := exists_isotopic_toSphere L
  exact ⟨k, hk.equivalent⟩

end Link

end Knot
