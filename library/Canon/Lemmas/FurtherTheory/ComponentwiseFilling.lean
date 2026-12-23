/-
Componentwise fillings of closed oriented surfaces.
-/
import Canon.Lemmas.Bordism.SignatureSum
import Canon.Lemmas.BordismPresentation.Signature.Componentwise
import Canon.Lemmas.FurtherTheory.SurfaceBounds

/-!
# Componentwise fillings of surfaces

A closed oriented surface bounds a 3-manifold that has one component for each of its components.

## Main results

* `FurtherTheory.SurfaceBounds.exists_isComponentwise`: the filling.
-/

open scoped Manifold ContDiff
open BordismB ClosedOrientedManifold BordismPresentation.SignatureLayer

noncomputable section

namespace FurtherTheory.SurfaceBounds

/-- A connected closed oriented surface bounds a connected 3-manifold. -/
theorem exists_bordism_of_connected (C : ClosedOrientedManifold 2) [ConnectedSpace C.carrier] :
    ∃ V : BordismB (empty 2) C, ConnectedSpace V.carrier := by
  have : ConnectedSpace (closedOfManifold C).carrier :=
    (closedOfManifoldDiffeomorph C).surjective.connectedSpace
      (closedOfManifoldDiffeomorph C).continuous
  obtain ⟨x⟩ : Nonempty (closedOfManifold C).carrier := inferInstance
  obtain ⟨o, H, hH⟩ := exists_standardHandlebody (genus (closedOfManifold C) (.mk x))
  obtain ⟨W, e, _, hWg, he⟩ := Surface.exists_closedBordism_of_isOfType_of_type o
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _))
  obtain ⟨φ, hφ, -, -⟩ := equiv_of_genus_eq W (closedOfManifold C) fun c c' => by
    rw [hWg c, Subsingleton.elim c' (.mk x)]
  exact ⟨H.relabelOut ((e.trans φ).trans (closedOfManifoldDiffeomorph C).symm)
    ((he.diffeomorph_trans hφ).diffeomorph_trans (preserves_closedOfManifoldDiffeomorph C).2), hH⟩

/-- **Every closed oriented surface bounds a 3-manifold with one component for each of its
components.** -/
theorem exists_isComponentwise (S : ClosedOrientedManifold 2) :
    ∃ (E : ClosedOrientedManifold 2) (_ : IsEmpty E.carrier) (V : BordismB E S),
      IsComponentwise V.outEnd := by
  induction S using induction_on_components with
  | hdiff M N φ hφ h =>
    obtain ⟨E, hE, V, hV⟩ := h
    exact ⟨E, hE, V.relabelOut φ hφ, hV.comp_homeomorph φ.symm.toHomeomorph (.refl _)⟩
  | hempty =>
    exact ⟨empty 2, inferInstance, emptyBordism _ _, isEmptyElim, isEmptyElim⟩
  | hsum C N hC h =>
    obtain ⟨E, hE, V, hV⟩ := h
    obtain ⟨U, hU⟩ := exists_bordism_of_connected C
    have hU' : IsComponentwise U.outEnd :=
      ⟨fun w => ⟨Classical.arbitrary _, by simp⟩, fun x y _ => by simp⟩
    have hs : Sum.map U.outEnd V.outEnd = (U.sum V).outEnd := funext fun y => by
      cases y <;> rfl
    exact ⟨(empty 2).sum E, inferInstanceAs (IsEmpty ((empty 2).carrier ⊕ E.carrier)), U.sum V,
      hs ▸ hU'.sumMap hV⟩

end FurtherTheory.SurfaceBounds
