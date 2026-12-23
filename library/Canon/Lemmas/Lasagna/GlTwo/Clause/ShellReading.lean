/-
Evaluations of shells, read in space.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.GlTwo.DiagramTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Mirror

/-!
# Evaluations of shells, read in space

A framed link that is the vertical mirror of a link of space has that link as its mirror, so a
link homology of the sphere reads its classes as classes of the link of space.  An evaluation of
diagrams is the homology of space on shells when there the diagram of a cobordism acts, up to one
sign, by the map of the cobordism.

## Main definitions and results

* `Lasagna.GlTwo.isImage_mirrorRound_of_isVerticalMirror`: the mirror of a vertical mirror.
* `Lasagna.GlTwo.DiagramTheory.readAt`: the classes of a link of the sphere read in space.
* `Lasagna.GlTwo.DiagramTheory.HasShellValues`: shells act by the maps of cobordisms.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The link of the sphere that belongs to a link of space. -/
abbrev SpaceLink.inSphere (L : SpaceLink) : RoundLink := ⟨L.1, L.2.associatedSphereLink⟩

/-- **The mirror of the vertical mirror of a link of space is that link.** -/
theorem isImage_mirrorRound_of_isVerticalMirror {n : ℕ} {K : SphereLink}
    {L : Knot.Link (𝓡 3) R3 n} (h : IsVerticalMirror K L) :
    RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound K)
      (SpaceLink.inSphere ⟨n, L⟩) := by
  have hL : L.mirror.toSphere = L.associatedSphereLink.mapDiffeo mirrorSphere :=
    Knot.Link.ext fun i t => by
      rw [Knot.Link.toSphere_apply, Knot.Link.mapDiffeo_apply,
        Knot.Link.Isotopy.associatedSphereLink_coe, mirrorSphere_stereoInv]
      rfl
  have hK : K.tangents =
      tangentMap (𝓡 3) (𝓡 3) mirrorSphere '' (SpaceLink.inSphere ⟨n, L⟩).tangents := by
    rw [← RoundLink.tangents_mapDiffeo, ← hL]
    exact h.1
  have hR : (mirrorRound K).tangents = (SpaceLink.inSphere ⟨n, L⟩).tangents := by
    rw [tangents_mirrorRound, hK, image_image]
    simp [tangentMap_mirrorSphere_twice]
  refine RoundLink.isImage_of_tangents (fun v hv => ?_) ?_
  · rw [Diffeomorph.coe_refl, tangentMap_id]
    exact hR ▸ hv
  · rw [Diffeomorph.coe_refl, image_id, ← RoundLink.proj_image_tangents,
      ← RoundLink.proj_image_tangents, hR]

namespace DiagramTheory

variable {k : Type} [Field k] {A : SpaceTheory k} {B : SphereTheory A} (W : DiagramTheory B)

/-- The classes of a link of the sphere read in a link of space. -/
def readAt {K : SphereLink} {L : SpaceLink}
    (hK : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (W.round K) L.inSphere) (h : ℤ) :
    B.space (W.round K) h ≃ₗ[k] A.space L h :=
  (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ hK h).trans (B.chart L h)

/-- Reading keeps the quantum parts. -/
theorem map_readAt_part {K : SphereLink} {L : SpaceLink}
    (hK : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (W.round K) L.inSphere) (h j : ℤ) :
    (B.part (W.round K) h j).map (W.readAt hK h).toLinearMap = A.part L h j := by
  rw [readAt, LinearEquiv.coe_trans, Submodule.map_comp, B.transport_part', B.chart_part']

/-- **Shells act by the maps of cobordisms**: the diagram that is the mirror of a cobordism in a
shell has for value, read in space, one sign times the map of the cobordism. -/
def HasShellValues : Prop :=
  ∀ (K K' : SphereLink) (L M : SpaceLink)
    (hL : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (W.round K) L.inSphere)
    (hM : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (W.round K') M.inSphere)
    (S : Knot.LinkCobordism L.2 M.2) (E : Lasagna.Diagram (fun _ : Unit => K) K'),
    IsVerticalMirror K L.2 → IsVerticalMirror K' M.2 → E.IsShellOf S →
      ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ (h : ℤ) (x : B.space (W.round K) h),
        W.readAt hM h (W.value E (fun _ => h) (Fintype.sum_unique _) fun _ => x) =
          s • A.map S h (W.readAt hL h x)

end DiagramTheory

end Lasagna.GlTwo

end
