import Canon.Jacobi.GluingPairing
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue

/-!
# A two-legged diagram glued to two struts

Two struts from a site to one label, paired with an open diagram with two legs of that label, give
the sum over the two orders of the legs of the diagram placed at the site.

## Main statements

* `Jacobi.gluingPairing_struts_two`: the value of the pairing.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {Y : Type} [Subsingleton Y] [DecidableEq Y]

/-- Two struts from a site, paired with a diagram with two labelled legs, give the diagram at that
site with its legs in their two orders. -/
theorem gluingPairing_struts_two {κ : Unit ⊕ Y → SiteKind} (y : Y)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
      (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y))
    (E : TangleDiagram Y) (D : TangleDiagram Unit)
    (hiso : Iso (fun _ : Unit => SiteKind.asterisk) D E.forgetColours)
    (hD : Fintype.card D.L = 2) :
    gluingPairing k κ hy (of k κ (struts (Sum.inl ()) (Sum.inr y) Sum.inl_ne_inr 2)) (of k _ E) =
      ((D.legs ()).permutations.map fun l =>
        of k (fun s => κ (Sum.inl s)) (D.setLegs () l)).sum := by
  classical
  refine Eq.trans (gluingPairing_of_of k κ hy _ E) ?_
  have hjoin : ∀ C, E.joinSum k κ C = D.diffOp k κ (Sum.inr y) C := fun C => by
    rw [← diffOp_iso_left k κ (Sum.inr y) hiso C, ← glueSum_const, joinSum_eq_glueSum]
    congr 1
    funext l
    exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hfree : ∀ x : TangleSpace k κ,
      skeletonPart k κ (fun z => (hy z).imp id And.left)
          (legFree κ (Sum.inr y) ((hy y).imp id And.left) x) =
        skeletonPart k κ (fun z => (hy z).imp id And.left) x := by
    intro x
    refine LinearMap.congr_fun (f := (skeletonPart k κ fun z => (hy z).imp id And.left).comp
      (legFree κ (Sum.inr y) ((hy y).imp id And.left))) (hom_ext fun C => ?_) x
    rw [LinearMap.comp_apply, legFree_of]
    split_ifs with h
    · rfl
    · rw [map_zero, skeletonPart_of, dif_neg fun h' => h (h' y)]
  rw [hjoin, ← hfree, legFree_diffOp_struts, if_pos hD.symm, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  have h0 : ∀ z, ((D.setLegs () l).placeAt (Sum.inl () : Unit ⊕ Y)).numLegs
      (Sum.inr z) = 0 := fun z => by
    rw [numLegs, placeAt_legs_of_ne _ _ Sum.inr_ne_inl]
    rfl
  change skeletonPart k κ _ (of k κ ((D.setLegs () l).placeAt (Sum.inl ()))) = _
  rw [skeletonPart_of, dif_pos h0]
  refine of_iso (k := k) (κ := fun s => κ (Sum.inl s)) (D := D.setLegs () l)
    (E := ((D.setLegs () l).placeAt (Sum.inl () : Unit ⊕ Y)).skeletonPart h0)
    ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _, fun u => ?_⟩
  exact SiteKind.SameLegs.of_eq _ ((placeAt_legs_self _ _).trans (List.map_id _).symm)

end Jacobi

end
