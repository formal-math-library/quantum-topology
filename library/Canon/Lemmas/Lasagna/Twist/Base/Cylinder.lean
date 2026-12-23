/-
The sets of a cylinder over a framed link.
-/
import Canon.Lemmas.Lasagna.SurfaceOrientation
import Canon.Lemmas.Lasagna.Twist.Basic
import Canon.Lemmas.Lasagna.UnitBall.Radial
import Canon.Lemmas.Lasagna.UnitBall.StraightenLocal

/-!
# The sets of a cylinder

Cylinders of one radius over a framed link have the same points, boundary and positive bases, and
their framings agree on the boundary, where both are the framing of the link.

## Main results

* `Lasagna.SphereLink.proj_mem_carrier_of_mem_framing`: the framing lies over the link.
* `Lasagna.Diagram.frames_eq_of_cone`: the positive bases do not depend on the cylinder.
* `Lasagna.Diagram.vectorField_eq_of_mem_boundary`: the framings agree on the boundary.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Set Bundle

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A vector of the framing of a link lies over a point of the link. -/
theorem SphereLink.proj_mem_carrier_of_mem_framing (L : SphereLink)
    {v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)} (hv : v ∈ L.framing) : v.proj ∈ L.carrier := by
  obtain ⟨k, C, ν, -, -, hproj, -, htan, hfra⟩ := L.exists_parametrization'
  rw [hfra] at hv
  obtain ⟨j, t, rfl⟩ := hv
  exact ⟨_, htan.symm.subset ⟨j, t, 1, one_pos, rfl⟩, (hproj j t).symm⟩

namespace Diagram

variable {K : SphereLink}

/-- **Cylinders of one radius have the same positive bases.**  At the outer sphere both contain
a basis of an outward vector and the direction of the link, and the sign is constant along the
segments. -/
theorem frames_eq_of_cone {r : ℝ} (hr : r ≤ 1) (D D' : Diagram (fun _ : Unit => K) K)
    (hc : D.surface.carrier = K.cone r) (hc' : D'.surface.carrier = K.cone r) :
    D.surface.frames = D'.surface.frames := by
  refine Surface.frames_eq_of_side (hc.trans hc'.symm) fun x hx => ?_
  rw [hc] at hx ⊢
  obtain ⟨p, hp, t, ht, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := id hp
  obtain ⟨a, ha, hq⟩ := D.crosses_standard'.2.1 v hv
  obtain ⟨a', ha', hq'⟩ := D'.crosses_standard'.2.1 v hv
  refine ⟨(fun s : ℝ => s • (v.proj : E4)) '' Icc r 1,
    image_subset_iff.2 fun s hs => ⟨v.proj, hp, s, hs, rfl⟩,
    isPreconnected_Icc.image _ ((continuous_id.smul continuous_const).continuousOn),
    mem_image_of_mem _ ht, _, hq, _, hq', rfl, ⟨1, ⟨hr, le_rfl⟩, one_smul ℝ _⟩,
    innerₛₗ ℝ (v.proj : E4), ?_, ?_, ?_⟩
  · exact inner_sphereVec v
  · show 0 < ⟪(v.proj : E4), mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) a⟫
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
    exact ha.trans_eq (real_inner_comm _ _)
  · show 0 < ⟪(v.proj : E4), mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) a'⟫
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
    exact ha'.trans_eq (real_inner_comm _ _)

/-- Diagrams from a link to itself with the same parametrised inner sphere have the same
boundary. -/
theorem boundary_eq_of_sphereMap (D D' : Diagram (fun _ : Unit => K) K)
    (hb : (D.ball ()).sphereMap = (D'.ball ()).sphereMap) :
    D.surface.boundary = D'.surface.boundary := by
  rw [D.boundary_eq', D'.boundary_eq']
  exact congrArg (_ ∪ ·) (iUnion_congr fun u => by cases u; rw [hb])

/-- **The framings agree on the boundary.** -/
theorem vectorField_eq_of_mem_boundary {L : SphereLink} (D D' : Diagram (fun _ : Unit => L) K)
    (hb : (D.ball ()).sphereMap = (D'.ball ()).sphereMap) {n n' : E4 → E4}
    (hn : D.surface.normal =
      (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hn' : D'.surface.normal =
      (fun x => (⟨x, n' x⟩ : TangentBundle (𝓡 4) E4)) '' D'.surface.carrier)
    {x : E4} (hx : x ∈ D.surface.boundary) : n x = n' x := by
  have key : ∀ w ∈ D.surface.normal, w ∈ D'.surface.normal → n w.proj = n' w.proj := by
    intro w hw hw'
    rw [hn] at hw
    rw [hn'] at hw'
    obtain ⟨y, -, rfl⟩ := hw
    obtain ⟨z, -, hz⟩ := hw'
    obtain rfl : z = y := congrArg TotalSpace.proj hz
    exact (eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp hz).2).symm
  rw [D.boundary_eq'] at hx
  rcases hx with ⟨p, hp, rfl⟩ | hx
  · obtain ⟨v, hv, rfl⟩ := K.exists_mem_framing hp
    exact key _ (D.crosses_standard'.2.2 (mem_image_of_mem _ hv))
      (D'.crosses_standard'.2.2 (mem_image_of_mem _ hv))
  · obtain ⟨⟨⟩, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨v, hv, rfl⟩ := L.exists_mem_framing hp
    refine key _ ((D.crosses' ()).2.2 (mem_image_of_mem _ hv)) ?_
    rw [hb]
    exact (D'.crosses' ()).2.2 (mem_image_of_mem _ hv)

end Diagram

end Lasagna

end
