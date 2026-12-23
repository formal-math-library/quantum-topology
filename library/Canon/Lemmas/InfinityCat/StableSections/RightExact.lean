import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections

/-!
# Right exact functors into coCartesian sections

Finite colimits of coCartesian sections are detected by the evaluations when the fibres have them
and the transports preserve them, so a functor into coCartesian sections is right exact as soon as
its values at the vertices of the base are.

## Main results

* `InfinityCat.isRightExact_coCartesianSections_of_values`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C K X S : SSet.{u}} [Quasicategory C] [Quasicategory S] {q : X ⟶ S} {M : K ⟶ S}
  {g : K ⊗ Δ[0] ⟶ S}

/-- A functor into coCartesian sections is right exact when its composites with the evaluations
are, the fibres having finite colimits and the transports preserving them. -/
theorem isRightExact_coCartesianSections_of_values [Quasicategory X]
    (hq : IsCoCartesianFibration q) (hg : g = fst _ _ ≫ M)
    [Quasicategory (coCartesianSections q g : SSet.{u})]
    [∀ k, Quasicategory (fibre q (M.app _ k) : SSet.{u})]
    (hcol : ∀ (L : SSet.{u}) [L.Finite] (s : S _⦋0⦌),
      HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ (L : SSet.{u}) [L.Finite] {s t : S _⦋0⦌} (f : Edge s t),
      ∃ F, IsAssociatedFunctor q f F ∧ PreservesColimitsOfShape L F)
    (ev : ∀ k, (coCartesianSections q g : SSet.{u}) ⟶ (fibre q (M.app _ k) : SSet.{u}))
    (hev : ∀ k, ev k ≫ (fibre q (M.app _ k)).ι = coCartesianSectionsEval q g k)
    {Θ : C ⟶ (coCartesianSections q g : SSet.{u})}
    (h : ∀ k, SSet.IsRightExact (Θ ≫ ev k)) : SSet.IsRightExact Θ := by
  refine (isRightExact_iff_isColimitCocone Θ).2 fun L _ c x hc => ?_
  rw [isColimitCocone_coCartesianSections_iff hq hg (hcol L) (hF L) ev hev
    (ι₁_comp_comp_eq_const Θ hc.choose)]
  intro k
  rw [Category.assoc]
  exact (isRightExact_iff_isColimitCocone (Θ ≫ ev k)).1 (h k) L c x hc

end InfinityCat
