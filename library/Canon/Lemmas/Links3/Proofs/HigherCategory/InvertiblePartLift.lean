import Canon.Lemmas.Links3.Proofs.HigherCategory.InvertiblePart
import Canon.Published3.SegalSpace.Core

/-!
# Maps into the invertible part of a simplicial space

## Main results

* `Published3.Links.InvertiblePart.forall_mem_invertibleSimplices_iff`: the two versions of the
  condition that a map has invertible edges as its values.
* `Published3.Links.InvertiblePart.invertiblePartLift_comp`: under the isomorphism of the invertible
  part with the groupoid above the objects the two factorizations of such a map agree.
-/

open CategoryTheory Simplicial Opposite
open HigherCat NUpleSimplicialSpace
open Canon.SimplicialSpace (invertiblePartLift invertiblePartLift_ι)

universe u

namespace Published3.Links.InvertiblePart

variable {Z W : Canon.SimplicialSpace.{u}} (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) (F : W ⟶ Z)
include hZ

/-- All edges of the values of a map are invertible exactly if the map sends all morphisms to
invertible ones. -/
theorem forall_mem_invertibleSimplices_iff :
    (∀ a x, SSet.π₀.mk ((F.app a).app (op ⦋0⦌) x) ∈ Z.invertibleSimplices a.unop) ↔
      ∀ j : ℕ, 0 < j → j ≤ 1 →
        ∀ e : ((ofSimplicial.obj W).obj (op ((cellIndexFunctor j 1).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
          IsInvertible ((ofSimplicial.obj Z).cellLine j)
            (((ofSimplicial.map F).app _).app (op ⦋0⦌) e) := by
  have key (e : (W _⦋1⦌) _⦋0⦌) :
      SSet.π₀.mk ((F.app (op ⦋1⦌)).app (op ⦋0⦌) e) ∈ Z.invertibleClasses ↔
        IsInvertible Z ((F.app (op ⦋1⦌)).app (op ⦋0⦌) e) := by
    rw [mk_mem_invertibleClasses_iff, Bridge.isInvertibleEdge_iff hZ]
  constructor
  · intro h j hj hj1 e
    obtain rfl : j = 1 := le_antisymm hj1 hj
    have h₁ := h (op ⦋1⦌) e (𝟙 _)
    rw [op_id, Z.map_id, SSet.mapπ₀_mk] at h₁
    exact (key e).1 h₁
  · intro h a x e
    rw [SSet.mapπ₀_mk]
    have h₁ := (key ((W.map e.op).app (op ⦋0⦌) x)).2 (h 1 one_pos le_rfl _)
    have h₂ := congrArg (fun α : W.obj (op a.unop) ⟶ Z _⦋1⦌ => α.app (op ⦋0⦌) x)
      (F.naturality e.op)
    exact (congrArg (fun y => SSet.π₀.mk y ∈ Z.invertibleClasses) h₂).mp h₁

/-- **Maps into the invertible part.** Under the isomorphism of the invertible part of the proofs
with the groupoid above the objects, the factorization of a map with invertible edges as its values
is the official one. -/
theorem invertiblePartLift_comp
    (hF : ∀ a x, SSet.π₀.mk ((F.app a).app (op ⦋0⦌) x) ∈ Z.invertibleSimplices a.unop)
    (e : ofSimplicial.obj Z.invertiblePart ≅ groupoidAbove 0 (ofSimplicial.obj Z))
    (he : e.hom ≫ groupoidAbove.inclusion 0 (ofSimplicial.obj Z) =
      ofSimplicial.map Z.invertiblePartι) :
    ofSimplicial.map (invertiblePartLift F hF) ≫ e.hom =
      SegalSpace.groupoidLift 0 (ofSimplicial.map F)
        ((forall_mem_invertibleSimplices_iff hZ F).1 hF) := by
  have h : (ofSimplicial.map (invertiblePartLift F hF) ≫ e.hom) ≫
      groupoidAbove.inclusion 0 (ofSimplicial.obj Z) = ofSimplicial.map F := by
    rw [Category.assoc, he, ← ofSimplicial.map_comp, invertiblePartLift_ι]
  refine NatTrans.ext (funext fun m => ?_)
  ext Δ s
  exact Subtype.ext (congrArg (fun α => (α.app m).app Δ s) h)

end Published3.Links.InvertiblePart
