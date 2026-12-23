/-
The unknot's double cover of the 3-sphere by itself and its zero surgery.
-/
import Canon.Lemmas.BranchedCover.SphereSquareCover
import Canon.Lemmas.Knot.CharacterPair
import Canon.Lemmas.Knot.UnknotTubeOrientation

/-!
# The zero surgery of the double cover branched along the great circle

The squaring map of the last coordinate fixes the great circle and has it as whole preimage, so
the zero surgery along the lift is again `S¹ × S²`, for the standard orientation of the sphere.

## Main results

* `Knot.UnknotSurgery.exists_isLiftMeridian_sphereSq`: the surgery for the double cover.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set

noncomputable section

namespace Knot

namespace UnknotSurgery

open IsZeroSurgeryOfLift (circleSimplex chainImage chainClass)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The squaring double cover fixes the great circle. -/
theorem sphereSq_greatCircle (s : ℝ) :
    BranchedCover.sphereSq (SphereTube.greatCircle 0 s) = SphereTube.greatCircle 0 s := by
  have h2 : Knot.OpenBook.z₂ (SphereTube.greatCircle 0 s : EuclideanSpace ℝ (Fin 4)) = 0 := by
    simp [Knot.OpenBook.z₂, SphereTube.coe_greatCircle]
  refine BranchedCover.sphere_ext ?_ ?_
  · rw [BranchedCover.z₁_sphereSq, h2]
    simp [BranchedCover.stretch]
  · rw [BranchedCover.z₂_sphereSq, h2]
    simp

/-- The preimage of the great circle under the double cover is the great circle. -/
theorem preimage_sphereSq_carrier :
    BranchedCover.sphereSq ⁻¹' SphereTube.greatCircle.carrier =
      id ⁻¹' SphereTube.greatCircle.carrier := by
  have h : ∀ x, x ∉ SphereTube.greatCircle.carrier ↔ x ∉ Sphere3.greatCircle := fun x => by
    rw [← mem_compl_iff, show SphereTube.greatCircle.carrierᶜ =
      (id ⁻¹' SphereTube.greatCircle.carrier)ᶜ from rfl, mem_compl_carrier]
    exact ⟨fun hx h0 => by rw [h0.1, h0.2] at hx; norm_num at hx,
      fun hx => Sphere3.sq_add_sq_pos_of_notMem hx⟩
  have h' : SphereTube.greatCircle.carrier = Sphere3.greatCircle :=
    Set.ext fun x => not_iff_not.1 (h x)
  rw [h', SphereSquareCover.preimage_sphereSq, preimage_id]

/-- The complement of the lift under the double cover, in the complement of the great circle. -/
def sphereSqSame : C(↥((BranchedCover.sphereSq ⁻¹' SphereTube.greatCircle.carrier)ᶜ),
    ↥((id ⁻¹' SphereTube.greatCircle.carrier)ᶜ)) :=
  ⟨fun x => ⟨x, preimage_sphereSq_carrier ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The complement of the great circle, in the complement of the lift under the double cover. -/
def sphereSqBack : C(↥((id ⁻¹' SphereTube.greatCircle.carrier)ᶜ),
    ↥((BranchedCover.sphereSq ⁻¹' SphereTube.greatCircle.carrier)ᶜ)) :=
  ⟨fun x => ⟨x, preimage_sphereSq_carrier.symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- `S¹ × S²` is the zero surgery along the lift under the double cover branched along the great
circle, with the standard orientation of the sphere. -/
theorem exists_isLiftMeridian_sphereSq {n : ℕ}
    (h : IsSmoothCyclicBranchedCover n SphereTube.greatCircle (Manifold.sphereOrientation 3)
      BranchedCover.sphereSq) :
    ∃ oN : Manifold.Orientation (𝓡 3) Carrier,
      IsLiftMeridian SphereTube.greatCircle (Manifold.sphereOrientation 3)
        BranchedCover.sphereSq oN (inclusion.comp sphereSqSame)
        (chainClass (chainImage inclusion (Finsupp.single (circleSimplex meridian) 1))) := by
  obtain ⟨oN, hoN⟩ := exists_orientation_preserves_complementChart (Manifold.sphereOrientation 3)
  obtain ⟨c, hc⟩ := exists_longitude_chain (circleSimplex longitude) fun _ => rfl
  refine ⟨oN, ⟨n, (h.2.2.1 (SphereTube.greatCircle 0 0)
    (mem_iUnion.2 ⟨0, 0, (sphereSq_greatCircle 0).symm⟩)).1, h⟩, tubeChart, complementChart,
        sphereSqBack.comp meridian,
    ⟨rfl, fun s => ?_, fun s => preserves_tubeCoord _, fun q _ hq h => ?_,
      sphereSqBack.comp longitude, singularChainPush 2 sphereSqBack c,
      longitudeDisc_circle, ?_⟩,
    ⟨inferInstance, inferInstance, (congrArg compl preimage_sphereSq_carrier).symm, fillChart, rfl,
      target_complementChart, hoN, fun u v s hs => ?_⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  · rw [tubeChart_core, sphereSq_greatCircle]
  · exact tubeChart_mem_compl q.1 hq ((Set.ext_iff.1 preimage_sphereSq_carrier _).1 h)
  · rw [singularChainBoundary_singularChainPush, hc]
    exact Finsupp.mapDomain_single
  · rw [Complex.real_smul, Complex.real_smul]
    exact complementChart_tubeChart u v hs.1
  · simp only [chainImage, Finsupp.mapDomain_single]
    rfl

end UnknotSurgery

end Knot
