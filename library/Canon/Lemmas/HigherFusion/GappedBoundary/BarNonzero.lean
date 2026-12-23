import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.Lemmas.HigherFusion.GappedBoundary.BarTopCells

/-!
# Nonzero cells of the threefold bar construction

When the top cells of a 3-uple simplicial space are labelled by a monoid (`HasLabels`), a
3-morphism is nonzero exactly when some label changes its own, and the only 2-morphism is
nonzero exactly when there are two labels.

## Main results

* `HigherFusion.BarNonzero.isNonzeroTwoMorphism_bar_iff`,
  `HigherFusion.BarNonzero.isNonzeroThreeMorphism_bar_iff`.
-/

namespace HigherFusion.BarNonzero

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation

noncomputable section

variable {A : Type} [AddCommMonoid A] {X : NUpleSimplicialSpace.{0} 3}
  {L : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj → A}

/-- With labelled cells a 3-morphism is nonzero exactly when some label changes its own. -/
theorem HasLabels.isNonzeroThreeMorphism_iff (hL : HasLabels X L) (a : X.Obj)
    (p : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    IsNonzeroThreeMorphism X p ↔ ∃ s, s + L p ≠ L p := by
  constructor
  · rintro ⟨a', b, f, g, θ, θ', v, hv, s, hs⟩
    obtain rfl : objMap (cellMap θ θ') v = p := hL.eq_of_equiv _ _ hv
    exact ⟨L (objMap (cellMap θ θ) s), fun h => hs ((hL.isCompositeArrow_iff s v v).2 h)⟩
  · rintro ⟨x, hx⟩
    let f := X.idHom a
    let θ : (twoHom X f f).Obj := (X.homSpace a a).idHom f
    obtain ⟨v, hv⟩ := (hL.bijective_cell θ θ).2 (L p)
    obtain ⟨s, hs⟩ := (hL.bijective_cell θ θ).2 x
    obtain rfl : objMap (cellMap θ θ) v = p := hL.bijective.1 hv
    refine ⟨a, a, f, f, θ, θ, v, isEquivalentObj_self _ _, s, fun h => hx ?_⟩
    rw [← hs]
    exact (hL.isCompositeArrow_iff s v v).1 h

/-- With labelled cells a 2-morphism is nonzero exactly when there are two labels. -/
theorem HasLabels.isNonzeroTwoMorphism_iff (hL : HasLabels X L) (a : X.Obj)
    (p : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj) : IsNonzeroTwoMorphism X p ↔ Nontrivial A := by
  constructor
  · rintro ⟨a', b, f, g, θ, -, η, hη⟩
    refine not_subsingleton_iff_nontrivial.1 fun hA => hη ?_
    rw [(hL.bijective_cell θ θ).1 (hA.elim (L (objMap (cellMap θ θ) η))
      (L (objMap (cellMap θ θ) ((twoHom X f g).idHom θ))))]
    exact isEquivalentObj_self _ _
  · intro hA
    let f := X.idHom a
    let θ : (twoHom X f f).Obj := (X.homSpace a a).idHom f
    obtain ⟨x, hx⟩ := exists_ne (L (objMap (cellMap θ θ) ((twoHom X f f).idHom θ)))
    obtain ⟨η, hη⟩ := (hL.bijective_cell θ θ).2 x
    have hp : objMap (doubleArrowMap X f f) θ = p :=
      @Subsingleton.elim _ (hL.point _ 2 rfl _) _ _
    refine ⟨a, a, f, f, θ, hp ▸ isEquivalentObj_self _ _, η, fun h => hx ?_⟩
    exact hη.symm.trans (congrArg L
      (hL.eq_of_equiv _ _ (isEquivalentObj_objMap (cellMap θ θ) h)))

/-- The nonzero 2-morphisms of the bar construction of a monoid: all, if it is nontrivial. -/
theorem isNonzeroTwoMorphism_bar_iff (p : (((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    IsNonzeroTwoMorphism (bar 3 A) p ↔ Nontrivial A :=
  hasLabels_bar.isNonzeroTwoMorphism_iff (barSet.zero A _) p

/-- The nonzero 3-morphisms of the bar construction of a monoid: the elements moved by adding. -/
theorem isNonzeroThreeMorphism_bar_iff
    (p : ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    IsNonzeroThreeMorphism (bar 3 A) p ↔ ∃ s, s + label A p ≠ label A p :=
  hasLabels_bar.isNonzeroThreeMorphism_iff (barSet.zero A _) p

end

end HigherFusion.BarNonzero
