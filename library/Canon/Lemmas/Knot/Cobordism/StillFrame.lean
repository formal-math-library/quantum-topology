/-
The product cobordism of a frame without crossings shows an isotopy step.
-/
import Canon.Knot.Movie
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# Still frames without crossings

For a frame whose code has no crossing, the product cobordism of its link is a planar isotopy
from the frame to itself, and it shows the isotopy step that relates every free loop to itself
and to no other.

## Main results

* `Knot.isPlanarIsotopy_cylinder_of_numCrossings_eq_zero`: the product cobordism is a planar
  isotopy.
* `Knot.exists_isShownBy_cylinder_of_numCrossings_eq_zero`: the product cobordism shows a step.
-/

namespace Knot

variable {X : Σ P : Diagram.PD, P.Orientation}

/-- The product cobordism of the link of a frame whose code has no crossing is a planar isotopy
from the frame to itself: the constant family of links keeps every free loop, and there is no
dart. -/
theorem isPlanarIsotopy_cylinder_of_numCrossings_eq_zero (hc : X.1.numCrossings = 0)
    (F : Frame X) : IsPlanarIsotopy F F (LinkCobordism.cylinder F.link) := by
  have hd : ∀ d : X.1.Dart, False := fun d => by
    have := d.1.2
    omega
  refine ⟨fun _ => F.link, Equiv.refl _, ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl,
    fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ => ⟨F.diagram, F.isProjectionOf⟩,
    fun d => (hd d).elim, fun j j' => ?_, fun j d' => (hd d').elim, fun d => (hd d).elim⟩
  constructor
  · rintro rfl
    rfl
  · intro h
    exact (F.loop.injective (Subtype.ext h)).symm

/-- The product cobordism of the link of a frame whose code has no crossing shows a step from
the frame to itself, an isotopy of the plane. -/
theorem exists_isShownBy_cylinder_of_numCrossings_eq_zero (hc : X.1.numCrossings = 0)
    (F : Frame X) : ∃ s : MovieStep X X, s.IsShownBy F F (LinkCobordism.cylinder F.link) := by
  have h := isPlanarIsotopy_cylinder_of_numCrossings_eq_zero hc F
  obtain ⟨ψ, hψ, h0, hfix, him, hch⟩ :=
    LinkCobordism.isotopic_cylinder_stack (LinkCobordism.cylinder F.link)
  obtain ⟨χ, hχ, h0', hfix', him', hch'⟩ := LinkCobordism.isotopic_stack_cylinder
    ((LinkCobordism.cylinder F.link).stack (LinkCobordism.cylinder F.link))
  refine ⟨(MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False), F, F,
    LinkCobordism.cylinder F.link, LinkCobordism.cylinder F.link, LinkCobordism.cylinder F.link,
    h, h, h, fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ), fun p => ?_,
    fun u p hp => ?_, ?_, fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  · show χ 0 (ψ 0 p) = p
    rw [h0, h0']
  · show χ u (ψ u p) = p
    rw [hfix u p hp, hfix' u p hp]
  · show (fun p => χ 1 (ψ 1 p)) '' (LinkCobordism.cylinder F.link).carrier = _
    rw [← him', ← him, Set.image_image]

end Knot
