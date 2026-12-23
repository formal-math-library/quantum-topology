import Canon.Jacobi.Coproduct
import Canon.Lemmas.SharedLemmasB.JacobiReading.TangleSpaces
import Canon.Lemmas.Jacobi.FullWheelingLink
import Canon.Lemmas.Jacobi.GaussianParts.GroupLike

/-!
# Open diagrams as diagrams of one colour

The space of open Jacobi diagrams is the space of the coloured open diagrams with one colour.  Under
this identification the strutless combinations `Jacobi.OpenSpace.strutlessSpan` are those of the
official `Jacobi.strutFreePart`, and the official coproduct `Jacobi.OpenSpace.coproduct` is the
splitting `Jacobi.GaussianParts.splitTensor` of diagrams with any number of colours, for one colour.

## Main results

* `Published3.Links.OneColour.map_strutlessSpan`: the strutless combinations.
* `Published3.Links.OneColour.splitTensor_oneColour`: the splitting.
-/

noncomputable section

open scoped TensorProduct

namespace Published3.Links.OneColour

open Jacobi Jacobi.TangleDiagram SharedLemmasB.JacobiReading

variable (k : Type*) [CommRing k]

/-- Open diagrams are diagrams of one colour. -/
def oneColour : OpenSpace k ≃ₗ[k] TangleSpace k (colourKinds 1) :=
  sitesEquiv k finOneEquiv.symm fun _ => rfl

/-- The class of an open diagram goes to the class of the same diagram with one colour. -/
theorem oneColour_of (D : TangleDiagram Unit) : oneColour k (TangleSpace.of k _ D) =
    TangleSpace.of k _ (D.embedSites (isPartialInv finOneEquiv.symm)) :=
  TangleSpace.embedSites_of k (fun _ : Unit => SiteKind.asterisk) (colourKinds 1)
    (isPartialInv finOneEquiv.symm) (fun _ => rfl) D

/-- Every class of a diagram of one colour comes from the open diagram with the same graph. -/
theorem exists_of_eq (D : TangleDiagram (Colour 1)) : ∃ C : TangleDiagram Unit,
    (D.graph.LegsOnVertices → C.graph.LegsOnVertices) ∧
      oneColour k (TangleSpace.of k _ C) = TangleSpace.of k (colourKinds 1) D := by
  refine ⟨D.embedSites (isPartialInv finOneEquiv), id, ?_⟩
  rw [oneColour_of]
  refine TangleSpace.of_iso (.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..)
  exact congrArg D.legs (Subsingleton.elim _ _)

/-- **The strutless combinations agree.** -/
theorem map_strutlessSpan (k : Type*) [Field k] [CharZero k] :
    (OpenSpace.strutlessSpan k).map (oneColour k).toLinearMap = strutFreePart k 1 := by
  rw [OpenSpace.strutlessSpan, strutFreePart, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨_, hC, oneColour_of k C⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨C, hC, h⟩ := exists_of_eq k D
    exact ⟨_, ⟨C, hC hD, rfl⟩, h⟩

/-- The graph of a part of a diagram does not depend on the names of its sites. -/
theorem graph_part_embedSites (D : TangleDiagram Unit) (c : D.V ⊕ D.L → Fin 2)
    (h : D.IsNodeColoring c)
    (h' : (D.embedSites (isPartialInv finOneEquiv.symm)).IsNodeColoring c) (i : Fin 2) :
    ((D.embedSites (isPartialInv finOneEquiv.symm)).part c h' i).graph = (D.part c h i).graph := by
  refine Diagram.ext fun x => ?_
  apply D.partIncl_injective fun a => c a = i
  have e : ∀ y, D.partIncl (fun a => c a = i) y =
      (D.embedSites (isPartialInv finOneEquiv.symm)).partIncl (fun a => c a = i) y := by
    rintro (⟨v, j⟩ | l) <;> rfl
  exact (e _).trans (((D.embedSites _).partIncl_restrictGraph_pair _ (h'.isPart i) x).trans
    ((congrArg D.graph.pair (e x).symm).trans
      (D.partIncl_restrictGraph_pair _ (h.isPart i) x).symm))

/-- **The splitting of diagrams of one colour is the coproduct of open diagrams.** -/
theorem splitTensor_oneColour (x : OpenSpace k) :
    GaussianParts.splitTensor k 1 (oneColour k x) =
      TensorProduct.map (oneColour k).toLinearMap (oneColour k).toLinearMap
        (OpenSpace.coproduct k x) := by
  refine LinearMap.congr_fun (f := GaussianParts.splitTensor k 1 ∘ₗ (oneColour k).toLinearMap)
    (g := TensorProduct.map (oneColour k).toLinearMap (oneColour k).toLinearMap ∘ₗ
      OpenSpace.coproduct k) (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, oneColour_of,
    GaussianParts.splitTensor, TangleSpace.splitMap_of]
  refine Eq.trans ?_ (congrArg _ (TangleSpace.lift_of _ _ _ _ _ _ D).symm)
  rw [map_sum, splitSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : D.IsNodeColoring c
  · have h' : (D.embedSites (isPartialInv finOneEquiv.symm)).IsNodeColoring c := h
    rw [dif_pos h, dif_pos h', TensorProduct.map_tmul]
    have key : ∀ i, TangleSpace.of k (colourKinds 1)
        ((D.embedSites (isPartialInv finOneEquiv.symm)).part c h' i) =
          oneColour k (TangleSpace.of k _ (D.part c h i)) := fun i => by
      rw [oneColour_of]
      exact TangleSpace.of_iso (.of_same (V := (D.part c h i).V) (L := (D.part c h i).L)
        (graph_part_embedSites D c h h' i) (fun _ => rfl) ..)
    exact congrArg₂ (fun a b => a ⊗ₜ[k] b) (key 0) (key 1)
  · have h' : ¬ (D.embedSites (isPartialInv finOneEquiv.symm)).IsNodeColoring c := h
    rw [dif_neg h, dif_neg h', map_zero]

end Published3.Links.OneColour
