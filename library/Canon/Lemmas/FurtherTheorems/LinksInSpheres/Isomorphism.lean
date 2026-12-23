/-
Diffeomorphisms of 3-spheres as isomorphisms of links.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CollarChange
import Canon.FurtherTheorems.LinksInSpheres.Category

/-!
# Diffeomorphic links are isomorphic

Links in 3-spheres that correspond under an orientation-preserving diffeomorphism are isomorphic in
the category of links in 3-spheres: the cylinder over one of them is a cobordism to the other one.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.Cobordism.relabelOut C g hg ht`: another link at the outgoing end.
* `FurtherTheorems.LinksInSpheres.nonempty_iso`: the isomorphism.
-/

open scoped Manifold ContDiff
open CategoryTheory Set

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {X Y Z : LinkInSphere}

/-- The inverse of a diffeomorphism that carries one link to another carries it back. -/
theorem isMappedTo_symm (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier)
    (h : X.link.IsMappedTo g Y.link) : Y.link.IsMappedTo g.symm X.link := by
  have e : ∀ A : Set (TangentBundle (𝓡 3) X.sphere.carrier),
      tangentMap (𝓡 3) (𝓡 3) g.symm '' (tangentMap (𝓡 3) (𝓡 3) g '' A) = A := fun A => by
    rw [← image_comp, ← tangentMap_comp (g.symm.mdifferentiable (by simp))
      (g.mdifferentiable (by simp)), show g.symm ∘ g = id from funext g.symm_apply_apply,
      tangentMap_id, image_id]
  exact ⟨by rw [← h.1, e], by rw [← h.2, e]⟩

namespace Cobordism

/-- The cobordism `C` with another link at its outgoing end, along a diffeomorphism of the two
3-spheres that carries the link of `Y` to that of `Z`. -/
def relabelOut (C : Cobordism X Y) (g : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z.sphere.carrier)
    (hg : Y.sphere.orientation.Preserves Z.sphere.orientation g)
    (ht : Y.link.IsMappedTo g Z.link) : Cobordism X Z where
  space := C.space.relabelOut g hg
  isProduct' := C.isProduct'
  surface := C.surface
  boundary_surface' := C.boundary_surface'
  incoming' := C.incoming'
  outgoing' := by
    have ht := (isMappedTo_symm g ht).1
    obtain ⟨ε, hε, h⟩ := C.outgoing'
    refine ⟨ε, hε, fun t ht' => ⟨fun z => ((h t ht').1 _).trans
      (mem_carrier_iff_of_tangents g.symm ht z), fun v hv => ?_⟩⟩
    exact mem_of_eq_of_mem (collarFrame_comp_prodMap
      (C.space.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp)) g.symm t
      _ v) ((h t ht').2 _ (ht.le (mem_image_of_mem _ hv)))
  framing := C.framing
  isFraming' := by
    obtain ⟨h, hi, ε, hε, ho⟩ := C.isFraming'
    refine ⟨h, hi, ε, hε, fun t ht' v hv => ?_⟩
    exact mem_of_eq_of_mem (congrArg Prod.snd (collarFrame_comp_prodMap
      (C.space.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp)) g.symm t
      0 v)) (ho t ht' _ ((isMappedTo_symm g ht).2.le (mem_image_of_mem _ hv)))

/-- Another link at the outgoing end of a gluing is one at the outgoing end of its second part. -/
theorem IsGluing.relabelOut {C₁ : Cobordism X Y} {C₂ : Cobordism Y Z} {C : Cobordism X Z}
    (h : C₁.IsGluing C₂ C) {U : LinkInSphere}
    (g : Z.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ U.sphere.carrier)
    (hg : Z.sphere.orientation.Preserves U.sphere.orientation g)
    (ht : Z.link.IsMappedTo g U.link) :
    C₁.IsGluing (C₂.relabelOut g hg ht) (C.relabelOut g hg ht) := by
  obtain ⟨j₁, j₂, ⟨hj, hc⟩, hN⟩ := h
  exact ⟨j₁, j₂, ⟨hj.relabelOut g hg, hc⟩, hN⟩

/-- The cylinder over a link, with another link at its outgoing end, followed by the cylinder over
that with the first link at its outgoing end, is the identity. -/
theorem relabelOut_comp_symm (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier)
    (hg : X.sphere.orientation.Preserves Y.sphere.orientation g)
    (ht : X.link.IsMappedTo g Y.link) :
    (Hom.mk ((cylinder X).relabelOut g hg ht)).comp (Hom.mk ((cylinder Y).relabelOut g.symm
      (BordismB.preserves_symm g hg) (isMappedTo_symm g ht))) = 𝟙 X := by
  refine (Hom.comp_eq ((isGluing_cylinder_right ((cylinder X).relabelOut g hg ht)).relabelOut g.symm
    (BordismB.preserves_symm g hg) (isMappedTo_symm g ht))).trans (Eq.trans
      (Quotient.sound (eqvGen_iff.2 ?_)) (Hom.mk_cylinder X))
  refine ⟨Diffeomorph.refl _ _ _, ⟨Manifold.Orientation.Preserves.id _,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun p _ => ?_⟩, image_id _, mapFrames_id _⟩,
    (congrArg (· '' (cylinder X).framing) tangentMap_id).trans (image_id _)⟩
  exact congrArg (fun x => (cylinder X).space.outCollar (p.1, x)) (g.symm_apply_apply p.2)

end Cobordism

/-- Links in 3-spheres that correspond under an orientation-preserving diffeomorphism, with their
framings, are isomorphic in the category of links in 3-spheres. -/
theorem nonempty_iso (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier)
    (hg : X.sphere.orientation.Preserves Y.sphere.orientation g)
    (ht : X.link.IsMappedTo g Y.link) : Nonempty (X ≅ Y) :=
  ⟨⟨Hom.mk ((Cobordism.cylinder X).relabelOut g hg ht),
    Hom.mk ((Cobordism.cylinder Y).relabelOut g.symm (BordismB.preserves_symm g hg)
      (isMappedTo_symm g ht)), Cobordism.relabelOut_comp_symm g hg ht,
    Cobordism.relabelOut_comp_symm g.symm (BordismB.preserves_symm g hg)
      (isMappedTo_symm g ht)⟩⟩

end FurtherTheorems.LinksInSpheres

end
