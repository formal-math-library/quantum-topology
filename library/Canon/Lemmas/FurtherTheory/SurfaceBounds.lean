/-
Closed oriented surfaces bound.
-/
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.BordismPresentation.Signature.ClosedSurface
import Canon.Lemmas.BordismPresentation.Signature.StandardHandlebody
import Canon.Lemmas.Surface.ClosedBordism

/-!
# Closed oriented surfaces bound

Every closed oriented surface is the boundary of a 3-manifold: the oriented bordism group of
surfaces is zero.

## Main results

* `FurtherTheory.SurfaceBounds.mk_eq_zero`: the class of a closed oriented surface is zero.
* `FurtherTheory.SurfaceBounds.nonempty_bordism`: the bordism.
-/

open scoped Manifold ContDiff
open BordismB ClosedOrientedManifold BordismPresentation.SignatureLayer

noncomputable section

namespace FurtherTheory.SurfaceBounds

/-- A connected closed oriented surface bounds a handlebody. -/
theorem nonempty_bordism_of_connected (C : ClosedOrientedManifold 2) [ConnectedSpace C.carrier] :
    Nonempty (BordismB (empty 2) C) := by
  have : ConnectedSpace (closedOfManifold C).carrier :=
    (closedOfManifoldDiffeomorph C).surjective.connectedSpace
      (closedOfManifoldDiffeomorph C).continuous
  obtain ⟨x⟩ : Nonempty (closedOfManifold C).carrier := inferInstance
  obtain ⟨o, H, -⟩ := exists_standardHandlebody (genus (closedOfManifold C) (.mk x))
  obtain ⟨W, e, _, hWg, he⟩ := Surface.exists_closedBordism_of_isOfType_of_type o
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _))
  obtain ⟨φ, hφ, -, -⟩ := equiv_of_genus_eq W (closedOfManifold C) fun c c' => by
    rw [hWg c, Subsingleton.elim c' (.mk x)]
  exact ⟨H.relabelOut ((e.trans φ).trans (closedOfManifoldDiffeomorph C).symm)
    ((he.diffeomorph_trans hφ).diffeomorph_trans (preserves_closedOfManifoldDiffeomorph C).2)⟩

/-- **Closed oriented surfaces bound**: their classes in the bordism group are zero. -/
theorem mk_eq_zero (S : ClosedOrientedManifold 2) : BordismGroup.mk S = 0 := by
  induction S using induction_on_components with
  | hdiff M N φ hφ h => rw [← h]; exact (BordismGroup.mk_eq_mk ⟨ofDiffeo φ hφ⟩).symm
  | hempty => exact BordismGroup.mk_empty 2
  | hsum C N _ h => rw [BordismGroup.mk_sum, h, add_zero, ← BordismGroup.mk_empty 2,
      BordismGroup.mk_eq_mk (nonempty_bordism_symm (nonempty_bordism_of_connected C))]

/-- Every closed oriented surface has a filling. -/
theorem nonempty_bordism (S : ClosedOrientedManifold 2) : Nonempty (BordismB (empty 2) S) :=
  BordismGroup.mk_eq_mk_iff.1 ((BordismGroup.mk_empty 2).trans (mk_eq_zero S).symm)

end FurtherTheory.SurfaceBounds
