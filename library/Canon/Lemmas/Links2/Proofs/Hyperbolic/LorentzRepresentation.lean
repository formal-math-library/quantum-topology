/-
The linear action of the isometries of hyperbolic 3-space is the official Lorentz representation.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LorentzLabels
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Links3.Proofs.Hyperbolic.VisualSphere
import Canon.Published2.LorentzModel.Representation
import Canon.Published3.Hyperbolic.HyperboloidHoroball

/-!
# The Lorentz representation of the isometries of hyperbolic 3-space

The proofs let the isometries of hyperbolic 3-space act on `ℝ⁴` by the linear maps that extend
their action on the hyperboloid, and take the image of the vector `(1, 0, 0, 1)` as the null vector
of a coordinate of a cusp.  The first is the official Lorentz representation, and the second has as
its official horosphere the one with this coordinate.

## Main results

* `Published2.Links.Hyperbolic.lorentzMap_eq`: the linear maps.
* `Published2.Links.Hyperbolic.lorentzRep_eq`: the representations.
* `Published2.Links.Hyperbolic.preimage_horosphere_cuspVector`: the horospheres of the null vectors.
-/

open LowDimensionalTopology.Tower Hyperbolic Hyperbolic.UpperHalfSpace Published2.LorentzModel
open Published3.HyperboloidModel (lightCone ofHalfSpace)
open Published3.Links.VisualSphere (lorentz_eq toHyperboloid_eq)
open scoped MatrixGroups

namespace Published2.Links.Hyperbolic

/-- The linear map by which the proofs let an isometry of hyperbolic 3-space act on `ℝ⁴` is its
Lorentz transformation in the official representation, for every isometry. -/
theorem lorentzMap_eq (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    LowDimensionalTopology.Tower.lorentzMap g = (lorentzRepresentation g).1 :=
  LowDimensionalTopology.Tower.linearMap_ext_toHyperboloid fun p => by
    rw [LowDimensionalTopology.Tower.lorentzMap_toHyperboloid, ← hyperboloidPoint_eq, ← hyperboloidPoint_eq]
    exact ((existsUnique_lorentz g).choose_spec.1 p).symm

/-- The linear action of the isometry group on `ℝ⁴` in the proofs is the official Lorentz
representation; the proofs record in addition that the maps are continuous. -/
theorem lorentzRep_eq (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    (LowDimensionalTopology.Tower.lorentzRep g).toLinearEquiv = (lorentzRepresentation g).1 :=
  LinearEquiv.toLinearMap_injective (lorentzMap_eq g)

/-- The null vector of a coordinate `g` of a cusp in the proofs is the vector of the light cone with
the horosphere of coordinate `g`, for every matrix of `SL(2, ℂ)`. -/
theorem preimage_horosphere_cuspVector (g : SL(2, ℂ)) :
    ∃ h : cuspVector g ∈ lightCone 3,
      ofHalfSpace ⁻¹' Published3.HyperboloidModel.horosphere ⟨_, h⟩ = horosphere g := by
  have key (q : Hyperbolic.UpperHalfSpace) :
      Hyperboloid.minkowskiForm (ofHalfSpace (g • q)).1 (cuspVector g) = -(1 / q.t) := by
    have hq : toHyperboloid (g • q) = lorentzRep (moebius g) (toHyperboloid q) :=
      (lorentzRep_toHyperboloid (moebius g) q).symm
    rw [← lorentz_eq, ← toHyperboloid_eq, hq, cuspVector, lorentz_lorentzRep,
      lorentz_toHyperboloid_infinity]
  obtain ⟨h0, hc, -, hne⟩ := cuspVector_mem g
  refine ⟨⟨(lorentz_eq _ _).symm.trans h0, time_pos_of_mem_closure hc hne⟩, Set.ext fun p => ?_⟩
  constructor
  · intro h
    refine ⟨g⁻¹ • p, ?_, smul_inv_smul g p⟩
    have h1 := key (g⁻¹ • p)
    rw [smul_inv_smul] at h1
    have h2 := neg_inj.1 (h1.symm.trans h)
    exact ((div_eq_one_iff_eq (g⁻¹ • p).t_pos.ne').1 h2).symm
  · rintro ⟨q, hq, rfl⟩
    exact (key q).trans (congrArg Neg.neg ((div_eq_one_iff_eq q.t_pos.ne').2 hq.symm))

end Published2.Links.Hyperbolic
