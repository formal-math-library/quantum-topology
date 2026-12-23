import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice
import Canon.Lemmas.Links.Proofs.Hyperbolic.BoundaryMap
import Canon.Published.Hyperbolic.FixedAtInfinity

/-!
# Fixed points and stabilizers at infinity

The points of the sphere at infinity that an isometry of hyperbolic space fixes, and the stabilizer
of such a point in a group of isometries. The stabilizer may be given by the point itself or by an
isometry that takes the point to `∞`.

## Main results

* `Published.Links.FixedAtInfinity.fixedBoundary_eq`: the fixed points.
* `Published.Links.FixedAtInfinity.cuspStab_eq`: the stabilizers.
-/

open Hyperbolic OnePoint

namespace Published.Links.FixedAtInfinity

variable {n : ℕ}

/-- **Fixed points at infinity.** For every isometry `g` of the upper half-space,
`Hyperbolic.HalfSpaceModel.fixedBoundary g` and `Published.Hyperbolic.fixedAtInfinity g` are the
same set. -/
theorem fixedBoundary_eq (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    HalfSpaceModel.fixedBoundary g = Published.Hyperbolic.fixedAtInfinity g := by
  rw [HalfSpaceModel.fixedBoundary, BoundaryMap.boundaryMap, Published.Hyperbolic.fixedAtInfinity]

/-- Every point at infinity is taken to `∞` by some isometry. -/
theorem exists_boundaryMap_eq_infty (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ∃ a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, Published.Hyperbolic.boundaryMap a p = ∞ := by
  simp only [← BoundaryMap.boundaryMap]
  induction p using OnePoint.rec with
  | infty => exact ⟨1, HalfSpaceModel.boundaryMap_one ∞⟩
  | coe b =>
    exact ⟨(HalfSpaceModel.horizTranslation (-b)).trans HalfSpaceModel.inversion, by simp⟩

/-- **Stabilizers of points at infinity.** For a group `Γ` of isometries of the upper half-space and
an isometry `a` that takes the point `p` at infinity to `∞`, the subgroups
`Hyperbolic.HalfSpaceModel.cuspStab Γ a` and `Published.Hyperbolic.stabilizerAtInfinity Γ p` are
equal. Such an isometry exists for every `p`, and every isometry is one for some `p`. -/
theorem cuspStab_eq (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    {a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} {p : OnePoint (EuclideanSpace ℝ (Fin n))}
    (h : Published.Hyperbolic.boundaryMap a p = ∞) :
    HalfSpaceModel.cuspStab Γ a = Published.Hyperbolic.stabilizerAtInfinity Γ p := by
  rw [← BoundaryMap.boundaryMap] at h
  obtain rfl : p = HalfSpaceModel.cuspPoint a := (HalfSpaceModel.boundaryMap_bijective a).1
    (h.trans (HalfSpaceModel.boundaryMap_cuspPoint a).symm)
  ext g
  exact and_congr_right fun _ => Set.ext_iff.1 (fixedBoundary_eq g) _

end Published.Links.FixedAtInfinity
