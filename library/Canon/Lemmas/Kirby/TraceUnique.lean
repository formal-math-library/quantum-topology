/-
The boundary of the trace along a tube of a link in the 3-sphere depends only on the link and on
the linking numbers of the parallels of the tube with their components.
-/
import Canon.Lemmas.Kirby.SurgeryUnique

/-!
# The boundary of the trace does not depend on the tube

Let `T` and `T'` be two tubes of one link in the 3-sphere such that, for each component, the
parallel `t ↦ T i (t, 1)` and the parallel `t ↦ T' i (t, 1)` have the same linking number with
that component.  After a reflection of the discs of some of the solid tori, which changes neither
the solid tori nor the parallels, both tubes preserve orientation, and then an
orientation-preserving diffeomorphism `Ξ` of the sphere carries the solid tori of `T` onto those
of `T'`, as parametrized (`Knot.Tube.exists_diffeomorph_of_sphereLinkingNumber_eq`).  The
boundaries of the two traces are Dehn surgeries on the link with the parallels as surgery curves
(`Kirby.Trace.isDehnSurgeryVia_boundary_tube`), and `Ξ` carries the surgery curves of `T` to those
of `T'`; by the uniqueness of Dehn fillings, `Ξ` extends over the new solid tori.

* `Kirby.Trace.exists_homeomorph_boundary_of_sphereLinkingNumber_eq`: a homeomorphism between
  the boundaries of the two traces which, on the classes of the points of the sphere outside the
  open solid tori, is the diffeomorphism `Ξ`.
* `Kirby.Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq`: the two boundaries are
  homeomorphic.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Kirby

namespace Trace

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The boundary of the trace does not depend on the tube, with the exterior.**  Let `T` and
`T'` be tubes of one link in the 3-sphere whose parallels have, component by component, the same
linking number with the link.  There are an orientation-preserving diffeomorphism `Ξ` of the
sphere that carries the open solid tori of `T` onto those of `T'`, and a homeomorphism `e` of the
boundary of the trace along `T` onto the boundary of the trace along `T'`, such that `e` sends
the class of a point `x` of the sphere outside the open solid tori of `T` to the class of
`Ξ x`. -/
theorem exists_homeomorph_boundary_of_sphereLinkingNumber_eq (T T' : Knot.Tube L)
    (h : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 =
      (T'.corePair i).sphereLinkingNumber 0 1) :
    ∃ (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (e : surgeredSphere (attachingMap T) ≃ₜ surgeredSphere (attachingMap T')),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      (∀ x, Ξ x ∈ T'.openTube ↔ x ∈ T.openTube) ∧
      ∀ x, x ∉ T.openTube → ∃ y : surgeredSphere (attachingMap T),
        (y : Trace (attachingMap T)) =
          ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩ ∧
        (e y : Trace (attachingMap T')) =
          ball (attachingMap T') ⟨Ξ x, sphere_subset_closedBall (Ξ x).2⟩ := by
  have hvia := isDehnSurgeryVia_boundary_tube T
  have hvia' := isDehnSurgeryVia_boundary_tube T'
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨c', hc'⟩ := T'.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨Ξ, hΞo, hΞ⟩ := (T.conjOn c).exists_diffeomorph_of_sphereLinkingNumber_eq (T'.conjOn c')
    hc hc' fun i => by rw [Knot.Tube.corePair_conjOn, Knot.Tube.corePair_conjOn, h i]
  -- `Ξ` carries every part of a solid torus of `T` cut out by the modulus onto that of `T'`
  have himage : ∀ (i : Fin n) (S : Set ℂ), S ⊆ closedBall 0 1 →
      (∀ w w' : ℂ, ‖w‖ = ‖w'‖ → w ∈ S → w' ∈ S) →
      ∀ x, Ξ x ∈ T' i '' (univ ×ˢ S) ↔ x ∈ T i '' (univ ×ˢ S) := by
    intro i S hS hS' x
    rw [← T.conjOn_image c i hS', ← T'.conjOn_image c' i hS']
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
      have hΞx : Ξ (T.conjOn c i (t, w)) = Ξ x := by
        rw [hΞ i t w (mem_closedBall_zero_iff.1 (hS hw)), hx]
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, Ξ.injective hΞx⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, (hΞ i t w (mem_closedBall_zero_iff.1 (hS hw))).symm⟩
  have hopen : ∀ x, Ξ x ∈ T'.openTube ↔ x ∈ T.openTube := fun x => by
    simp only [Knot.Tube.openTube, mem_iUnion]
    refine exists_congr fun i => himage i _ ball_subset_closedBall (fun w w' hw hw1 => ?_) x
    rw [mem_ball_zero_iff] at hw1 ⊢
    rwa [← hw]
  have htorus : ∀ i x, Ξ x ∈ T'.boundaryTorus i ↔ x ∈ T.boundaryTorus i := fun i x =>
    himage i _ sphere_subset_closedBall (fun w w' hw hw1 => by
        rw [mem_sphere_zero_iff_norm] at hw1 ⊢
        rwa [← hw]) x
  have hcurve : ∀ i u, Manifold3.tubeCurve T' i ((fun _ => 0 : Fin n → ℤ) i)
      ((fun _ => 1 : Fin n → ℤ) i) u =
      Ξ (Manifold3.tubeCurve T i ((fun _ => 0 : Fin n → ℤ) i) ((fun _ => 1 : Fin n → ℤ) i) u) := by
    intro i u
    simp only [Manifold3.tubeCurve, zpow_zero, Circle.coe_one]
    rw [← T.conjOn_apply_one c, ← T'.conjOn_apply_one c', hΞ _ _ _ (by simp)]
  obtain ⟨e, he, -⟩ := hvia.exists_homeomorph_image_union
    (hvia'.comp_ambient_homeomorph Ξ.toHomeomorph hopen htorus hcurve) ∅
  refine ⟨Ξ, e, hΞo, hopen, fun x hx => ⟨_, ?_, congrArg Subtype.val (he ⟨x, hx⟩)⟩⟩
  rfl

/-- **The boundary of the trace does not depend on the tube.**  Two tubes of one link in the
3-sphere whose parallels have, component by component, the same linking number with the link
give homeomorphic boundaries of their traces: the result of surgery is determined by the link
and the framings, whatever the tubular neighbourhoods and their parametrizations. -/
theorem nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq (T T' : Knot.Tube L)
    (h : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 =
      (T'.corePair i).sphereLinkingNumber 0 1) :
    Nonempty (surgeredSphere (attachingMap T) ≃ₜ surgeredSphere (attachingMap T')) := by
  obtain ⟨-, e, -⟩ := exists_homeomorph_boundary_of_sphereLinkingNumber_eq T T' h
  exact ⟨e⟩

end Trace

end Kirby
