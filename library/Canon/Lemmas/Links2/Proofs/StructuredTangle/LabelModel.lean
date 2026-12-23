import Canon.Lemmas.Links2.Proofs.StructuredTangle.Labelled
import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.TangleGeneral.FramedFunctions.Proofs.FrameExport

/-!
# Continuous families of labelled tangles

For a space `X` with a map `π` to the planes, the proofs consider the tangles whose points carry a
point of `X` and a path of planes from the normal plane to its image.  Officially these are the
tangles with a structure for the space of such pairs, and the simplices of their space are smooth
families of them over extended simplices.  The proofs also use the space whose simplices are the
continuous families over topological simplices.  The restriction from the one to the other is a weak
equivalence for all numbers of intervals.

In particular the points of a framed tangle may carry labels in any space `L`.  The proofs then
record the frames themselves, which may be changed by paths of invertible matrices to the identity.
This does not change the space up to weak equivalence.

## Main definitions

* `Published2.Links.StructuredTangle.toLabelModel`: the restriction.
* `Published2.Links.StructuredTangle.toFrameModel`: the same for framed tangles with labels.

## Main results

* `Published2.Links.StructuredTangle.isWeakEquivalence_toLabelModel`: it is a weak equivalence.
* `Published2.Links.StructuredTangle.isWeakEquivalence_toFrameModel`: so is the other map.
-/

open CategoryTheory TangleGeneral.Continuous TangleGeneral.FramedFunctions
open TangleGeneral.Labels (labelModel pathStart mapPointModel)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace Published2.Links.StructuredTangle

open Published2.StructuredTangle (space)

variable {k n : ℕ}

section LabelModel

variable {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- The restriction of the smooth families of tangles with a structure to topological simplices. -/
def toLabelModel : space (r := 0) (pathStart π) ⟶ (labelModel π).diagram :=
  (spaceIso (pathStart π)).inv ≫ toLabelDiagram π

/-- **Continuous and smooth families of labelled tangles** have weakly equivalent spaces, for all
numbers of intervals. -/
theorem isWeakEquivalence_toLabelModel (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toLabelModel π).app K) :=
  (HigherCat.isWeakEquivalence_of_isIso ((spaceIso (pathStart π)).app K).inv).comp
    (isWeakEquivalence_toLabelDiagram π K)

end LabelModel

variable (k n) (L : Type) [TopologicalSpace L]

/-- Labels that lie over the base plane. -/
def overBase : C(L, Plane k (n + 1)) :=
  ContinuousMap.const L (HigherTangle.basePoint 0 k (n + 1))

/-- The labels with the frame that belongs to the path of planes. -/
def withFrame : C(L, L × FrameChange (n + 1)) :=
  (ContinuousMap.id L).prodMk (.const L (FrameChange.refl (n + 1)))

/-- The framed tangles with labels in `L`, as tangles whose points carry a frame and a label. -/
def toFrameModel : space (r := 0) (pathStart (overBase k n L)) ⟶
    TangleGeneral.Higher.frameModel k n L :=
  toLabelModel (overBase k n L) ≫ mapPointModel (withFrame n L) fun _ => rfl

/-- **The framed tangles with labels in `L`** have weakly equivalent spaces, for all numbers of
intervals. -/
theorem isWeakEquivalence_toFrameModel (K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toFrameModel k n L).app K) := by
  refine (isWeakEquivalence_toLabelModel (overBase k n L) K).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_)
  let f : (TangleGeneral.Higher.frameModel k n L).obj K ⟶
      (labelModel (overBase k n L)).diagram.obj K :=
    (mapPointModel (π' := frameLabelPlane k n L) .fst fun _ => rfl).app K
  have h : Canon.IsWeakEquivalence f :=
    isWeakEquivalence_contMapPoint (π := frameLabelPlane k n L) (π' := overBase k n L) .fst
      (fun _ => rfl) (withFrame n L) (fun _ => rfl) (fun _ => rfl)
      ⟨fun q => (q.2.1, shrinkChange (n + 1) (q.1, q.2.2)), by fun_prop⟩ (fun _ _ => rfl)
      (fun x => Prod.ext rfl (shrinkChange_zero x.2))
      (fun x => Prod.ext rfl (shrinkChange_one x.2)) _
  have e : (mapPointModel (π := frameLabelPlane k n L) (π' := overBase k n L) (withFrame n L)
      fun _ => rfl).app K ≫ f = 𝟙 _ := by
    ext m v
    exact Subtype.ext (funext fun s => TangMember.ext rfl (funext fun p =>
      (Option.map_map ..).trans Option.map_id'))
  refine (Canon.IsWeakEquivalence.comp_iff_left h).1 ?_
  rw [e]
  exact .of_isIso _

end Published2.Links.StructuredTangle
