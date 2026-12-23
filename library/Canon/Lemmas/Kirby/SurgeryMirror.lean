/-
Surgery on the image of a framed link under a diffeomorphism of the 3-sphere, and on its mirror
image.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.SphereLinkingMirror
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Surgery on the image of a framed link under a diffeomorphism of the sphere

Let `Φ` be a diffeomorphism of the 3-sphere.  The image under `Φ` of a tube of a link is a tube
of the image link, and the boundary of the trace along the image tube is the boundary of the
trace along the tube: the exterior of the link is carried over by `Φ`, and the handles are left
as they are.

If `Φ` preserves the orientation of the sphere, the parallels of the image tube have the same
linking numbers with their components, so a result of surgery on a framed link is a result of
surgery on its image with the same framings.  If `Φ` reverses the orientation, as a reflection
does, the linking numbers change sign and `Φ⁻¹` reverses the orientation of the exterior: a
result of surgery on a framed link is, with the opposite orientation, a result of surgery on the
mirror image of the link with the opposite framings.

## Main results

* `Kirby.Trace.exists_homeomorph_boundary_mapDiffeo`: the boundary of the trace along the image
  of a tube under a diffeomorphism of the sphere.
* `Kirby.IsSurgery.mapDiffeo`: surgery on the image of a framed link under an
  orientation-preserving diffeomorphism of the sphere.
* `Kirby.IsSurgery.mapDiffeo_of_reverses`: surgery on the mirror image of a framed link.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Kirby

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N]

namespace Trace

open Knot

/-- **The boundary of the trace along the image of a tube under a diffeomorphism of the sphere.**
Let `T` be a tube of a link in the 3-sphere and let a space `N` be identified with the boundary of
the trace along `T` by a homeomorphism `h` and a map `g` of the sphere which is smooth outside
the closed tube, as in the definition of surgery on a framed link.  For a diffeomorphism `Φ` of
the sphere, `N` is identified in the same way with the boundary of the trace along the image tube
`Φ ∘ T`, by the map `g ∘ Φ⁻¹`; and `Φ⁻¹` maps the complement of the closed image tube into the
complement of the closed tube. -/
theorem exists_homeomorph_boundary_mapDiffeo
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : N ≃ₜ surgeredSphere (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N)
    (hg : ∀ x, x ∉ T.openTube →
      (h (g x) : Trace (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) = ball _ ⟨x, sphere_subset_closedBall x.2⟩)
    (hsm : ContMDiffOn (𝓡 3) I ∞ g T.closedTubeᶜ) :
    ∃ h' : N ≃ₜ surgeredSphere (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T.mapDiffeo Φ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))),
      (∀ x, x ∉ (T.mapDiffeo Φ).openTube →
        (h' (g (Φ.symm x)) : Trace (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
          T.mapDiffeo Φ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
            ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ContMDiffOn (𝓡 3) I ∞ (g ∘ Φ.symm) (T.mapDiffeo Φ).closedTubeᶜ ∧
      ∀ x, x ∉ (T.mapDiffeo Φ).closedTube → Φ.symm x ∉ T.closedTube := by
  have hT : ∀ k p, T.mapDiffeo Φ k p =
      Φ.toHomeomorph (T ((Equiv.refl (Fin n)) k) (Tube.flipCLE ((fun _ => false) k) p)) :=
    fun _ _ => rfl
  obtain ⟨c, hc, hG⟩ := isDehnSurgeryVia_boundary_tube T
  obtain ⟨g'', hV⟩ := Manifold3.IsDehnSurgeryVia.exists_of_forall_tube_eq Φ.toHomeomorph
    (Equiv.refl (Fin n)) (fun _ => false) hT ⟨c, hc, hG.of_homeomorph_right h.symm⟩
  obtain ⟨h', hh'⟩ := exists_homeomorph_boundary_tube (T.mapDiffeo Φ) hV
  have hsymm : ∀ x, x ∉ (T.mapDiffeo Φ).closedTube → Φ.symm x ∉ T.closedTube := by
    intro x hx hmem
    rw [Tube.closedTube_eq_image_of_forall_eq Φ.toHomeomorph (Equiv.refl (Fin n))
      (fun _ => false) hT] at hx
    exact hx ⟨_, hmem, Φ.apply_symm_apply x⟩
  refine ⟨h', fun x hx => ?_, ?_, hsymm⟩
  · have hy : Φ.symm x ∈ T.exterior :=
      Tube.symm_mem_exterior_of_forall_eq Φ.toHomeomorph (Equiv.refl (Fin n)) (fun _ => false)
        hT hx
    have h2 : g (Φ.symm x) = h.symm (boundaryMk _
        (Sum.inl ⟨Φ.symm x, (exterior_tube_arg T).superset hy⟩)) := by
      rw [Homeomorph.eq_symm_apply]
      exact Subtype.ext (hg _ hy)
    rw [← hh' ⟨x, hx⟩]
    exact congrArg (fun y => (h' y).1) h2
  · exact hsm.comp Φ.symm.contMDiff.contMDiffOn fun x hx => hsymm x hx

end Trace

variable [IsManifold I 1 N]
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {o : Manifold.Orientation I N}

/-- **Surgery on the image of a framed link under an orientation-preserving diffeomorphism.**  A
result of surgery on a framed link in the 3-sphere is a result of surgery on the image of the
link under a diffeomorphism of the sphere that preserves the orientation, with the same
framings. -/
theorem IsSurgery.mapDiffeo (hs : IsSurgery L N o)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    IsSurgery ⟨L.toLink.mapDiffeo Φ, L.framing⟩ N o := by
  obtain ⟨hN, T, hT, h, g, hg, hsm, hor⟩ := hs
  obtain ⟨h', hg', hsm', hmem⟩ := Trace.exists_homeomorph_boundary_mapDiffeo T Φ h g hg hsm
  refine ⟨hN, T.mapDiffeo Φ, fun k => ?_, h', g ∘ Φ.symm, hg', hsm', fun x hx => ?_⟩
  · have h1 : (T.mapDiffeo Φ).corePair k = (T.corePair k).mapDiffeo Φ :=
      Knot.Link.ext fun _ _ => rfl
    rw [h1, Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ]
    exact hT k
  · have hy := hmem x hx
    exact Manifold.Orientation.PreservesAt.comp (g := g) (f := Φ.symm) (hor _ hy)
      (hΦ.diffeomorph_symm x)
      ((hsm.contMDiffAt (T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds
        hy)).mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiable (by simp) x)

/-- **Surgery on the mirror image of a framed link.**  Let `Φ` be a diffeomorphism of the 3-sphere
that reverses the orientation, a reflection for instance.  If the oriented manifold `(N, o)` is a
result of surgery on a framed link, then `N` with the opposite orientation is a result of surgery
on the image of the link under `Φ` with the opposite framings. -/
theorem IsSurgery.mapDiffeo_of_reverses (hs : IsSurgery L N o)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ) :
    IsSurgery ⟨L.toLink.mapDiffeo Φ, fun i => -L.framing i⟩ N (-o) := by
  obtain ⟨hN, T, hT, h, g, hg, hsm, hor⟩ := hs
  obtain ⟨h', hg', hsm', hmem⟩ := Trace.exists_homeomorph_boundary_mapDiffeo T Φ h g hg hsm
  refine ⟨hN, T.mapDiffeo Φ, fun k => ?_, h', g ∘ Φ.symm, hg', hsm', fun x hx => ?_⟩
  · have h1 : (T.mapDiffeo Φ).corePair k = (T.corePair k).mapDiffeo Φ :=
      Knot.Link.ext fun _ _ => rfl
    rw [h1, Knot.Link.sphereLinkingNumber_mapDiffeo_of_reverses _ Φ hΦ, hT k]
  · have hy := hmem x hx
    exact Manifold.Orientation.PreservesAt.comp (g := g) (f := Φ.symm) (hor _ hy).neg_neg
      (hΦ.diffeomorph_symm x).of_neg_left
      ((hsm.contMDiffAt (T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds
        hy)).mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiable (by simp) x)

end Kirby
