import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotSolidTorus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.Witnesses.UnknotTwist

/-!
# Surgery on the unknot and fillings of the solid torus

The exterior `x₂² + x₃² ≥ 1/2` of the standard tube of the great circle of `S³` is the first
solid torus of the Clifford splitting, parametrised by `D² × S¹` through
`Complex.cliffordInner (z, v) = (z / √2, √(1 - |z|² / 2) v)`. On the boundary torus this
parametrisation is `(z, w) ↦ (z, w)/√2`, so it carries the curve `u ↦ (uᵠ, uᵖ)` to the surgery
curve of slope `p/q`.

* `FurtherProofs.DInvariant.Surgery.Unknot.exteriorHomeo`: the homeomorphism of `D² × S¹` onto the
  exterior.
* `FurtherProofs.DInvariant.Surgery.Unknot.isDehnSurgery_tube_zero_iff`: the surgeries on the
  unknot with coefficient `p/q` are the Dehn fillings of the solid torus along the curve `u ↦ (uᵠ,
  uᵖ)`. -/

open scoped Manifold

open Set Metric Topology

noncomputable section

namespace FurtherProofs.DInvariant.Surgery.Unknot

/-- The homeomorphism of the solid torus onto the exterior carries the curve `u ↦ (uᵠ, uᵖ)` of
the boundary torus `∂D² × S¹` to the surgery curve of slope `p/q`. -/
lemma exteriorHomeo_curve (i : Fin 1) (p q : ℤ) (u : Circle) :
    (exteriorHomeo (⟨((u ^ q : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩,
      u ^ p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Manifold3.tubeCurve (Knot.SphereTube.tube 0) i p q u := by
  rw [coe_exteriorHomeo, cliffordInner_circle, tubeCurve_tube_zero_eq]

/-- **Surgery on the unknot as a filling of the solid torus.** The exterior of the unknot is a
solid torus `D² × S¹`, whose meridian `∂D² × {1}` is the parallel of the standard tube of the
unknot and whose longitude `{1} × S¹` is the meridian of the tube. So the spaces obtained from
the 3-sphere by Dehn surgery on the unknot with coefficient `p/q` are the Dehn fillings of the
solid torus along the curve `u ↦ (uᵠ, uᵖ)` of its boundary torus. -/
theorem isDehnSurgery_tube_zero_iff (p q : ℤ) (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q) W ↔
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ q : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩, u ^ p)) W := by
  rw [Manifold3.isDehnSurgery_iff]
  have hT : (fun i : Fin 1 => Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus i) =
      fun _ : Fin 1 => exteriorHomeo '' {x | ‖(x.1 : ℂ)‖ = 1} := by
    funext i
    exact (exteriorHomeo_image_boundary i).symm
  have hc : (fun (i : Fin 1) (u : Circle) =>
      (⟨Manifold3.tubeCurve (Knot.SphereTube.tube 0) i p q u,
        Manifold3.tubeCurve_mem_exterior (Knot.SphereTube.tube 0) i p q u⟩ :
        (Knot.SphereTube.tube 0).exterior)) =
      fun _ u => exteriorHomeo (⟨((u ^ q : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩, u ^ p) := by
    funext i u
    exact Subtype.ext (exteriorHomeo_curve i p q u).symm
  rw [hT, hc]
  constructor
  · intro h
    have h' := Manifold3.IsDehnFilling.of_homeomorph exteriorHomeo.symm h
    have h1 : (fun _ : Fin 1 => exteriorHomeo.symm '' (exteriorHomeo '' {x | ‖(x.1 : ℂ)‖ = 1})) =
        fun _ : Fin 1 => {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} := by
      funext _
      rw [← image_comp]
      simp
    rw [h1] at h'
    simpa using h'
  · intro h
    exact Manifold3.IsDehnFilling.of_homeomorph exteriorHomeo h

end FurtherProofs.DInvariant.Surgery.Unknot
