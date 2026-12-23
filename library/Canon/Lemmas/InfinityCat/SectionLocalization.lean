import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.RetractionLocalization

/-!
# Localizing a category over the finite pointed sets at `W^⊗` onto its base

The edges of `W^⊗` lie over identities, so every map to `N(Fin∗)` sends them to invertible edges.
If a category `D` over `Fin∗` has a section `s`, and a transformation from `F ⋙ s` to the
identity of `D` has its components in `W^⊗`, then the map of nerves to `N(Fin∗)` is the
localization at `W^⊗`.

## Main results

* `SSet.isInvertibleEdge_app_of_isTensorWeakEquivalence`.
* `SSet.isLocalizationAt_tensorWeakEquivalence_of_section`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

/-- The structure map sends the edges of `W^⊗` to invertible edges. -/
theorem isInvertibleEdge_app_of_isTensorWeakEquivalence {O : SSet.{u}}
    (p : O ⟶ finPointedNerve.{u}) {W : (underlyingCategory p) _⦋1⦌ → Prop} {e : O _⦋1⦌}
    (he : IsTensorWeakEquivalence p W e) :
    finPointedNerve.{u}.IsInvertibleEdge (p.app _ e) := by
  obtain ⟨n, hn, -⟩ := he
  have h : finStarEdge.{u} (𝟙 (FinPointed.of n)) = finPointedNerve.σ 0 (finStarVertex n) :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  rw [hn, h]
  exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

variable {D : Type} [Category.{0} D]

/-- The map of a natural transformation of endofunctors of `D`, on the universe lift of the
nerve of `D`. -/
def liftedNerveHomotopy {G G' : D ⥤ D} (α : G ⟶ G') :
    uliftFunctor.{0}.obj (nerve D) ⊗ Δ[1] ⟶ uliftFunctor.{0}.obj (nerve D) where
  app n := ↾fun x => ULift.up ((InfinityCat.nerveHomotopy α).app n (x.1.down, x.2))
  naturality _ _ _ := rfl

/-- A category over `Fin∗` with a section, and with a transformation from the composite with
the section to the identity whose components lie in `W^⊗`, has `N(Fin∗)` as its localization at
`W^⊗`. -/
theorem isLocalizationAt_tensorWeakEquivalence_of_section (F : D ⥤ FinPointed)
    [Quasicategory (uliftFunctor.{0}.obj (nerve D))] (s : FinPointed ⥤ D)
    (hs : s ⋙ F = 𝟭 FinPointed) (α : F ⋙ s ⟶ 𝟭 D)
    (W : (underlyingCategory (uliftFunctor.{0}.map (nerveMap F) :
      uliftFunctor.{0}.obj (nerve D) ⟶ finPointedNerve.{0})) _⦋1⦌ → Prop)
    (hα : ∀ d : D, IsTensorWeakEquivalence
      (uliftFunctor.{0}.map (nerveMap F) :
        uliftFunctor.{0}.obj (nerve D) ⟶ finPointedNerve.{0}) W
      (ULift.up (ComposableArrows.mk₁ (α.app d)))) :
    IsLocalizationAt (IsTensorWeakEquivalence (uliftFunctor.{0}.map (nerveMap F) :
        uliftFunctor.{0}.obj (nerve D) ⟶ finPointedNerve.{0}) W)
      (uliftFunctor.{0}.map (nerveMap F) :
        uliftFunctor.{0}.obj (nerve D) ⟶ finPointedNerve.{0}) := by
  have : Quasicategory finPointedNerve.{0} :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  refine isLocalizationAt_of_retraction _ (uliftFunctor.{0}.map (nerveMap s)) ?_
    (fun e he => isInvertibleEdge_app_of_isTensorWeakEquivalence _ he)
    (liftedNerveHomotopy α) ?_ ?_ fun x => ?_
  · ext k σ
    refine ULift.ext _ _ ?_
    change σ.down ⋙ (s ⋙ F) = σ.down
    rw [hs]
    rfl
  · ext k σ
    exact ULift.ext _ _ (congrArg (fun G : nerve D ⟶ nerve D => G.app k σ.down)
      (InfinityCat.ι₀_nerveHomotopy α))
  · ext k σ
    exact ULift.ext _ _ (congrArg (fun G : nerve D ⟶ nerve D => G.app k σ.down)
      (InfinityCat.ι₁_nerveHomotopy α))
  · obtain ⟨x⟩ := x
    obtain ⟨d, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact Eq.subst (motive := fun e => IsTensorWeakEquivalence _ W e)
      (ULift.ext (ULift.up (ComposableArrows.mk₁ (α.app d))) _
        (InfinityCat.component_nerveHomotopy α d).symm) (hα d)

end SSet
