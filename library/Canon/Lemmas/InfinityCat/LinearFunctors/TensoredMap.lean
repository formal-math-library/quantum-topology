import Canon.Lemmas.InfinityCat.LinearFunctors.InertArrows

/-!
# The functor of tensored infinity-categories of a linear functor

A linear functor `F : M^⊗ ⟶ N^⊗` over `LM^⊗` applies to the inert edges of `M^⊗`, which gives a
functor `F^⊛ : M^⊛ ⟶ N^⊛` of tensored infinity-categories over `N(Δᵒᵖ)`.

## Main definitions and results

* `InfinityCat.IsOperadicLinearFunctor.tensored`: the functor `F^⊛`.
* `InfinityCat.LinearFunctors.inertArrow_hom_ext`: maps to `M^⊛` are given by their inert edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits

noncomputable section

namespace InfinityCat

open LinearFunctors

variable {M N : SSet.{u}} {q : M ⟶ lmNerve.{u}} {q' : N ⟶ lmNerve.{u}}
  {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} {F : M ⟶ N}

/-- The edges to which a map over `LM^⊗` is applied lie over the same morphisms. -/
theorem IsOperadicLinearFunctor.inertArrow_map (hF : IsOperadicLinearFunctor q q' φ F) :
    (inertArrow q ≫ (ihom (Δ[1] : SSet.{u})).map F) ≫ (ihom _).map q' =
      ((lmNaturalInert q).ι ≫ lmNaturalProj q) ≫
        MonoidalClosed.curry (intervalTimesDeltaOp ≫ lcutGammaNerve) := by
  rw [Category.assoc, ← Functor.map_comp, hF.1, inertArrow, Category.assoc, pullback.condition]
  rfl

/-- A linear functor over `LM^⊗` carries the inert edges that forget the module to such edges. -/
theorem IsOperadicLinearFunctor.range_le (hF : IsOperadicLinearFunctor q q' φ F) :
    Subcomplex.range (pullback.lift _ _ hF.inertArrow_map) ≤ lmNaturalInert q' := by
  rintro n _ ⟨x, rfl⟩ v
  refine (isInertOver_edge_iff q' _).2 ?_
  have h := (isInertOver_edge_iff q _).1 (x.2 v)
  rw [isCoCartesianEdge_comp_lmNerveIso_iff] at h ⊢
  have h' := hF.2.1 _ h
  rw [← ihomEdge_map_app] at h'
  rw [← NatTrans.naturality_apply, ← NatTrans.comp_app_apply, pullback.lift_fst]
  exact h'

/-- The functor `F^⊛ : M^⊛ ⟶ N^⊛` of a linear functor `F` over `LM^⊗`: it applies `F` to the inert
edges. -/
def IsOperadicLinearFunctor.tensored (hF : IsOperadicLinearFunctor q q' φ F) :
    (lmNaturalInert q : SSet.{u}) ⟶ lmNaturalInert q' :=
  Subcomplex.lift _ hF.range_le

theorem IsOperadicLinearFunctor.tensored_inertArrow (hF : IsOperadicLinearFunctor q q' φ F) :
    hF.tensored ≫ inertArrow q' = inertArrow q ≫ (ihom (Δ[1] : SSet.{u})).map F := by
  rw [inertArrow, tensored, Subcomplex.lift_ι_assoc, pullback.lift_fst]

theorem IsOperadicLinearFunctor.tensored_base (hF : IsOperadicLinearFunctor q q' φ F) :
    hF.tensored ≫ operadicTensoredBase q' = operadicTensoredBase q := by
  rw [operadicTensoredBase, tensored, Subcomplex.lift_ι_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ asSmallDown)
    (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))

/-- A map to `M^⊛` is given by its inert edges and its projection to `N(Δᵒᵖ)`. -/
theorem LinearFunctors.inertArrow_hom_ext {X : SSet.{u}} {a b : X ⟶ lmNaturalInert q}
    (h : a ≫ inertArrow q = b ≫ inertArrow q)
    (h' : a ≫ operadicTensoredBase q = b ≫ operadicTensoredBase q) : a = b := by
  rw [← cancel_mono (lmNaturalInert q).ι]
  refine pullback.hom_ext ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)) ?_
  rw [← cancel_mono asSmallDown]
  simpa only [operadicTensoredBase, lmNaturalProj, Category.assoc] using h'

end InfinityCat
