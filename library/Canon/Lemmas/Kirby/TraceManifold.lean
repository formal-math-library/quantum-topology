/-
The boundary of the trace along a tube of a link in the 3-sphere is a topological 3-manifold
without boundary.
-/
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Manifold3.DehnSurgeryLink
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# The boundary of the trace along a tube is a 3-manifold

Let `T` be a tube of a link in the 3-sphere, with any number of components, and let the handles of
the trace be attached by the maps `Kirby.attachingMap T`.  No condition is put on the parallels of
the tube: the statements below hold for every tube, whatever framing its parallels define.

* `Kirby.Trace.exists_openPartialHomeomorph_boundary_attachingMap`: every point of the boundary of
  the trace has an open neighbourhood homeomorphic to an open subset of the Euclidean 3-space.
  The boundary of the trace is the result of a Dehn surgery on the link
  (`Kirby.Trace.isDehnSurgeryVia_boundary_tube`), and results of Dehn surgeries are locally
  Euclidean (`Manifold3.IsDehnSurgery.exists_openPartialHomeomorph`): at the points of the
  exterior away from the tube this is a chart of the sphere, and along the new solid tori it is a
  chart of a solid torus or of a collar of the torus where the two pieces are glued.
* `Kirby.Trace.compactSpace_boundary_attachingMap`, `Kirby.Trace.t2Space_boundary_attachingMap`,
  `Kirby.Trace.connectedSpace_boundary_attachingMap`: it is compact, Hausdorff and connected.
* `Kirby.Trace.nonempty_homeomorph_surgeredSphere_of_mapsTo`: a homeomorphism of two traces that
  carries one boundary into the other restricts to a homeomorphism of them.

So the boundary of the trace along any tube is a closed connected topological 3-manifold.
-/

open scoped Manifold
open Metric

namespace Kirby

namespace Trace

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The boundary of the trace along a tube of a link in the 3-sphere is the result of the Dehn
surgery on the link with coefficients `0/1` measured in the tube. -/
theorem isDehnSurgery_boundary_attachingMap (T : Knot.Tube L) :
    Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) (surgeredSphere (attachingMap T)) :=
  (Manifold3.isDehnSurgery_iff_exists_via T _ _ _).2 ⟨_, _, isDehnSurgeryVia_boundary_tube T⟩

/-- The boundary of the trace along a tube of a link in the 3-sphere is locally homeomorphic to
the Euclidean 3-space: every point of it has an open neighbourhood homeomorphic to an open subset
of `ℝ³`.  This holds for every tube of the link, whatever the linking numbers of its parallels
with the components are. -/
theorem exists_openPartialHomeomorph_boundary_attachingMap (T : Knot.Tube L)
    (x : surgeredSphere (attachingMap T)) :
    ∃ e : OpenPartialHomeomorph (surgeredSphere (attachingMap T)) (EuclideanSpace ℝ (Fin 3)),
      x ∈ e.source :=
  (isDehnSurgery_boundary_attachingMap T).exists_openPartialHomeomorph x

/-- The boundary of the trace along a tube of a link in the 3-sphere is compact. -/
theorem compactSpace_boundary_attachingMap (T : Knot.Tube L) :
    CompactSpace (surgeredSphere (attachingMap T)) :=
  compactSpace_boundary _ (isClosed_exterior_attachingMap T)

/-- The boundary of the trace along a tube of a link in the 3-sphere is a Hausdorff space. -/
theorem t2Space_boundary_attachingMap (T : Knot.Tube L) :
    T2Space (surgeredSphere (attachingMap T)) :=
  have := t2Space (attachingMap T) (continuous_attachingMap T)
  inferInstance

/-- The boundary of the trace along a tube of a link in the 3-sphere is connected, whatever the
number of components of the link is. -/
theorem connectedSpace_boundary_attachingMap (T : Knot.Tube L) :
    ConnectedSpace (surgeredSphere (attachingMap T)) :=
  connectedSpace_boundary _ (continuous_attachingMap T) (isClosed_exterior_attachingMap T)
    (attachingMap_injective T)

open Set Function in
/-- A homeomorphism of the traces of two tubes that carries one surgered sphere into the other
restricts to a homeomorphism of them: it is open by invariance of domain, and the target is
connected. -/
theorem nonempty_homeomorph_surgeredSphere_of_mapsTo {m : ℕ}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (T' : Knot.Tube L') (ψ : Trace (attachingMap T) ≃ₜ Trace (attachingMap T'))
    (hψ : MapsTo ψ (surgeredSphere (attachingMap T)) (surgeredSphere (attachingMap T'))) :
    Nonempty (surgeredSphere (attachingMap T) ≃ₜ surgeredSphere (attachingMap T')) := by
  have := compactSpace_boundary_attachingMap T
  have := t2Space_boundary_attachingMap T'
  have hne := (connectedSpace_boundary_attachingMap T).toNonempty
  have := connectedSpace_boundary_attachingMap T'
  let ι := hψ.restrict
  have hι : Continuous ι := ψ.continuous.restrict hψ
  have hinj : Injective ι := fun a b h => Subtype.ext (ψ.injective (congrArg Subtype.val h))
  have hopen : IsOpen (range ι) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, rfl⟩
    obtain ⟨e, he⟩ := exists_openPartialHomeomorph_boundary_attachingMap T z
    obtain ⟨e', he'⟩ := exists_openPartialHomeomorph_boundary_attachingMap T' (ι z)
    set U := e.target ∩ e.symm ⁻¹' (ι ⁻¹' e'.source)
    have hU : IsOpen U := e.isOpen_inter_preimage_symm (e'.open_source.preimage hι)
    have hzU : e z ∈ U := ⟨e.map_source he, by simpa [e.left_inv he] using he'⟩
    have hcont : ContinuousOn (e' ∘ ι ∘ e.symm) U :=
      e'.continuousOn.comp (hι.comp_continuousOn (e.continuousOn_symm.mono inter_subset_left))
        fun y hy => hy.2
    have hinjU : InjOn (e' ∘ ι ∘ e.symm) U := fun a ha b hb h =>
      e.symm.injOn ha.1 hb.1 (hinj (e'.injOn ha.2 hb.2 h))
    have hV := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hcont hinjU
    refine Filter.mem_of_superset ((e'.isOpen_inter_preimage hV).mem_nhds
      ⟨he', e z, hzU, by simp [e.left_inv he]⟩) ?_
    rintro w ⟨hw, y, hy, hyw⟩
    exact ⟨e.symm y, e'.injOn hy.2 hw hyw⟩
  have hsurj : Surjective ι := range_eq_univ.1
    (IsClopen.eq_univ ⟨(isCompact_range hι).isClosed, hopen⟩ (range_nonempty ι))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ι ⟨hinj, hsurj⟩) hι⟩

end Trace

end Kirby
