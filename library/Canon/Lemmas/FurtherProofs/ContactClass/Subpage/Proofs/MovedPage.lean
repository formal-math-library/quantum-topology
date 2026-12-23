/-
Pages and classes on given generators under a diffeomorphism of the based manifold.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Vertex
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FreePage

/-!
# Moving a page

A diffeomorphism of a based manifold carries a vertex to a vertex with the same generators, and the
classes on a set of generators to the classes on this set.  A page of the diagram goes to its image.

## Main results

* `FurtherProofs.ContactClass.isVertexClassOn_pushEquiv_iff`: the classes correspond.
* `FurtherProofs.ContactClass.HasFreePage.carried`: the image of a free page is one.
* `FurtherProofs.ContactClass.middles_carried`: the middles are the same generators.
-/

open Set Function FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Diagram

variable {X X' : BasedThreeManifold} {κ : Type*} {Q : Set X.carrier} {G : κ → ℂ → X.carrier}
  {d : BasedDiffeomorphism X X'}

/-- The preimage of the image of a piece of the manifold in the carried surface. -/
theorem preimage_carriedDiagram (D : AnalyticDiagram X.orientation) (Q : Set X.carrier) :
    (carriedDiagram d D).inclusion ⁻¹' (d.toDiffeomorph '' Q) = D.inclusion ⁻¹' Q := by
  ext x
  exact d.toDiffeomorph.injective.mem_set_image

/-- **The image of a page** is a page of the carried diagram. -/
theorem HasPage.carried {D : AnalyticDiagram X.orientation} (h : HasPage D Q G) :
    HasPage (carriedDiagram d D) (d.toDiffeomorph '' Q) fun k => d.toDiffeomorph ∘ G k := by
  obtain ⟨a, b, j, F, ha, hb, hj, hF, hP⟩ := h.exists_isPage
  refine ⟨?_, ⟨a, b, j, F, ha, hb, hj, fun k w hw => congrArg d.toDiffeomorph (hF k w hw), ?_⟩,
    by rw [preimage_carriedDiagram]; exact h.lower_inter,
    by rw [preimage_carriedDiagram]; exact h.upper_inter⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, rfl⟩ := h.subset_range hq
    exact ⟨x, rfl⟩
  · rw [preimage_carriedDiagram]
    exact hP

/-- **The image of a free page** is a free page of the carried diagram. -/
theorem HasFreePage.carried {D : AnalyticDiagram X.orientation} (h : HasFreePage D Q G) :
    HasFreePage (carriedDiagram d D) (d.toDiffeomorph '' Q) fun k => d.toDiffeomorph ∘ G k := by
  have e := preimage_carriedDiagram (d := d) D Q
  exact
    { h.toHasPage.carried with
      isPreconnected_lower := by rw [e]; exact h.isPreconnected_lower
      isPreconnected_upper := by rw [e]; exact h.isPreconnected_upper
      lower_notSubset := by rw [e]; exact h.lower_notSubset
      upper_notSubset := by rw [e]; exact h.upper_notSubset
      exists_joinedIn := by rw [e]; exact h.exists_joinedIn }

/-- The generators through the middles of the moved strips are the same. -/
theorem middles_carried (D : AnalyticDiagram X.orientation) :
    middles (carriedDiagram d D) (fun k => d.toDiffeomorph ∘ G k) = middles D G :=
  Set.ext fun _ => forall_congr' fun _ => exists_congr fun _ => and_congr Iff.rfl
    d.toDiffeomorph.injective.eq_iff

end Diagram

variable {X X' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {n : FloerVertex X f s} {d : BasedDiffeomorphism X X'}

/-- Equal sets of generators have the same classes on given generators. -/
private theorem isClassOn_homologyCongr {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {A A' : Set D.Generator} (h : A = A') (T : Set D.Generator) (v : D.homology J f A) :
    IsClassOn (R := ZMod 2) (G := ↥A) (c := fun u v => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J u.1.1 v.1.1) (L := f.levels)
      {y | y.1 ∈ T} v ↔
    IsClassOn (R := ZMod 2) (G := ↥A') (c := fun u v => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J u.1.1 v.1.1) (L := f.levels)
      {y | y.1 ∈ T} (homologyCongr D J f h v) := by
  subst h
  rfl

/-- **The classes on given generators go along** with the isomorphism to the carried vertex. -/
theorem isVertexClassOn_pushEquiv_iff (hs : d.PushesForward s s') (T : Set n.diagram.Generator)
    (h : n.floerGroup) :
    IsVertexClassOn (n.push d hs) T (n.pushEquiv hs h) ↔ IsVertexClassOn n T h :=
  (isClassOn_homologyCongr (A' := (carriedDiagram d n.diagram).spinGenerators s')
    (n.spinGenerators_push hs) T h).symm

end FurtherProofs.ContactClass
