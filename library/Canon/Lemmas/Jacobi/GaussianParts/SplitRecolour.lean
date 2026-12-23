import Canon.Lemmas.Jacobi.GaussianParts.GroupLike
import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.Jacobi.GaussianParts.Vacuum

/-!
# Changing the colours commutes with splitting

A change of the colours of the legs keeps the graph of a diagram, so it keeps the ways of
splitting its components in two.

## Main results

* `Jacobi.GaussianParts.splitMap_recolourHom`: a change of colours commutes with splitting.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [CommRing k] {p q : ℕ}

/-- The parts of a diagram with changed colours are the parts with changed colours. -/
theorem of_part_colouredTangle (D : TangleDiagram (Colour p)) (f : Colour p → Colour q)
    (c : D.V ⊕ D.L → Fin 2) (h : D.IsNodeColoring c)
    (h' : (colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).IsNodeColoring c)
    (i : Fin 2) :
    of k (colourKinds q)
        ((colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).part c h' i) =
      recolourHom f (of k (colourKinds p) (D.part c h i)) := by
  rw [recolourHom, AlgHom.ofLinearMap_apply, recolour_of, of_eq_openClass]
  have hs : ∀ l : (D.part c h i).L,
      ((colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).part c h' i).site l =
        f ((D.part c h i).site l) := fun l => by
    rw [site_part _ c h, show f (D.site l.1) =
      (colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).site l.1 from
      ((colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).site_eq_of_mem
        ((mem_colouredTangle_legs _ _ _ _ _).mpr rfl)).symm]
    exact site_part (colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg) c h' i l
  have hg : ((colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).part c h' i).graph =
      (D.part c h i).graph := by
    ext x
    have hincl : ∀ y, D.partIncl (fun a => c a = i) y =
        (colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).partIncl
          (fun a => c a = i) y := by
      rintro (⟨v, j⟩ | a) <;> rfl
    apply D.partIncl_injective fun a => c a = i
    exact (hincl _).trans <|
      ((colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).partIncl_restrictGraph_pair
        (fun a => c a = i) (h'.isPart i) x).trans <|
      (congrArg D.graph.pair (hincl x).symm).trans
        (D.partIncl_restrictGraph_pair (fun a => c a = i) (h.isPart i) x).symm
  refine Eq.trans (congrArg (fun G : Diagram (D.part c h i).V (D.part c h i).L =>
    openClass k (L := (D.part c h i).L)
      ((colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).part c h' i).site (G.cls k))
    hg) ?_
  exact congrArg (fun s : (D.part c h i).L → Colour q =>
    openClass k s ((D.part c h i).graph.cls k)) (funext hs)

/-- **A change of colours commutes with splitting.** -/
theorem splitMap_recolourHom {M : Type*} [AddCommGroup M] [Module k M]
    (β : TangleSpace k (colourKinds q) →ₗ[k] TangleSpace k (colourKinds q) →ₗ[k] M)
    (f : Colour p → Colour q) (x : TangleSpace k (colourKinds p)) :
    splitMap colourKinds_ne_circledAsterisk β (recolourHom f x) =
      splitMap colourKinds_ne_circledAsterisk
        (β.compl₁₂ (recolourHom f).toLinearMap (recolourHom f).toLinearMap) x := by
  refine LinearMap.congr_fun (f := (splitMap colourKinds_ne_circledAsterisk β).comp
    (recolourHom f).toLinearMap) (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolourHom, AlgHom.ofLinearMap_apply,
    recolour_of, openClass_cls, openValue_of_linked _ D.linked_leg, splitMap_of, splitMap_of]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : D.IsNodeColoring c
  · have h' : (colouredTangle D.graph (fun l => f (D.site l)) D.linked_leg).IsNodeColoring c := h
    rw [dif_pos h', dif_pos h, of_part_colouredTangle D f c h h' 0,
      of_part_colouredTangle D f c h h' 1]
    rfl
  · rw [dif_neg h, dif_neg]
    exact h

end GaussianParts

end Jacobi

end
