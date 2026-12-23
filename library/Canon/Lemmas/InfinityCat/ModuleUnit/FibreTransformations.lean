import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Transformations into a fibre

A transformation of maps into a fibre of an inner fibration, given in the total space over the
constant map and with invertible components there, is a natural equivalence of maps into the
fibre.  Restricted to a vertex, the map of a transformation of functors is the edge of its
component.

## Main results

* `InfinityCat.areNaturallyEquivalent_fibre`
* `InfinityCat.const_whiskerRight_nerveHomotopy`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A transformation in the total space over a vertex with invertible components is a natural
equivalence of maps into the fibre. -/
theorem areNaturallyEquivalent_fibre {X S C : SSet.{u}} {q : X ⟶ S} [InnerFibration q]
    {s : S _⦋0⦌} {F G : C ⟶ (fibre q s : SSet.{u})} (h : C ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ h = F ≫ (fibre q s).ι) (h₁ : ι₁ ≫ h = G ≫ (fibre q s).ι)
    (hq : h ≫ q = SSet.const s) (hh : IsInvertibleTransformation h) :
    AreNaturallyEquivalent F G := by
  let h' : C ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift h (range_le_fibre q s h hq)
  have e : h' ≫ (fibre q s).ι = h := Subcomplex.lift_ι _ _
  refine ⟨h', ?_, ?_, fun k => ?_⟩
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, e, h₀]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, e, h₁]
  · obtain ⟨c, hc, hi⟩ := exists_invertible_fibre_edge (q := q) (hh k) (by
      change q.app _ (yonedaEquiv _) = _
      rw [← yonedaEquiv_comp, Category.assoc, hq, comp_const]
      change S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s = _
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => S.map g.op s) (Subsingleton.elim _ _))
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' c) (Subtype.ext ?_) hi
    exact hc.trans ((congrArg SSet.yonedaEquiv (congrArg (lift (SSet.const k) _ ≫ ·) e.symm)).trans
      (yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ h') (fibre q s).ι))

/-- The map of a transformation at a constant object is the edge of the component. -/
theorem const_whiskerRight_nerveHomotopy {J D : Type u} [Category.{0} J] [Category.{0} D]
    {F G : J ⥤ D} (α : F ⟶ G) (j : J) (K : SSet.{u}) :
    (SSet.const (nerveEquiv.symm j) : K ⟶ nerve J) ▷ Δ[1] ≫ nerveHomotopy α =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (α.app j)) := by
  rw [← component_nerveHomotopy α j, Equiv.symm_apply_apply, ← Category.assoc]
  exact congrArg (· ≫ nerveHomotopy α)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp only [whiskerRight_fst, comp_lift, lift_fst]; exact (comp_const _ _).trans (comp_const _ _).symm) (by simp))

end InfinityCat
