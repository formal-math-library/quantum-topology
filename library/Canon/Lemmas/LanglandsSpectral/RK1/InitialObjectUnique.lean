import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Maps out of a category with an initial object into a left fibration

Two maps over the base from the nerve of a category with an initial object into a left fibration
are equivalent over the base when their values at the initial object are in one component of the
fibre.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_ι₁_comp`
* `LanglandsSpectral.areNaturallyEquivalentOver_of_initial`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- Two homotopies into a left fibration over one cylinder with equivalent initial ends have
equivalent final ends. -/
theorem areNaturallyEquivalentOver_ι₁_comp {Y S D : SSet.{u}} [SSet.Quasicategory S] {q : D ⟶ S}
    (hq : SSet.leftFibrations q) {g : Y ⊗ Δ[1] ⟶ S}
    {H M : Y ⊗ Δ[1] ⟶ D} (hH : H ≫ q = g) (hM : M ≫ q = g)
    (e : AreNaturallyEquivalentOver q (SSet.ι₀ ≫ H) (SSet.ι₀ ≫ M)) :
    AreNaturallyEquivalentOver q (SSet.ι₁ ≫ H) (SSet.ι₁ ≫ M) :=
  CatTransfer.areNaturallyEquivalentOver_comp_left SSet.ι₁
    (SSet.IsLocalAlong.areNaturallyEquivalentOver (T := Over.mk (SSet.ι₀ ≫ g)) (T' := Over.mk g)
      (W := Over.mk q) (g := Over.homMk SSet.ι₀ rfl) hq
      ((SSet.isLocalAlong_iff_isEquivalence_precomp _ _).2
        (isEquivalence_precomp_cylinder_zero hq g rfl))
      (f := Over.homMk H hH) (f' := Over.homMk M hM) e)

/-- Points in one component of a fibre are equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_π₀_eq {S D : SSet.{u}} [SSet.Quasicategory S] {q : D ⟶ S}
    (hq : SSet.leftFibrations q) (s : S _⦋0⦌)
    [SSet.KanComplex (pullback q (SSet.const (X := Δ[0]) s))]
    {x y : Δ[0] ⟶ pullback q (SSet.const (X := Δ[0]) s)}
    (h : SSet.π₀.mk (SSet.yonedaEquiv x) = SSet.π₀.mk (SSet.yonedaEquiv y)) :
    AreNaturallyEquivalentOver q (x ≫ pullback.fst _ _) (y ≫ pullback.fst _ _) := by
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  let K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ pullback q (SSet.const (X := Δ[0]) s) :=
    snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (SSet.const (X := Δ[0]) s))
    (Q := Over.mk q) hq (K ≫ pullback.fst _ _) ?_ ?_ ?_
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) ?_)
    exact (SSet.const_comp _ _).trans ((congrArg SSet.const
      (SSet.yonedaEquiv_symm_edge_app e).1).trans ((SSet.yonedaEquiv_symm_zero _).symm.trans
        (Equiv.symm_apply_apply _ x)))
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) ?_)
    exact (SSet.const_comp _ _).trans ((congrArg SSet.const
      (SSet.yonedaEquiv_symm_edge_app e).2).trans ((SSet.yonedaEquiv_symm_zero _).symm.trans
        (Equiv.symm_apply_apply _ y)))
  · refine ((congrArg (K ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm).trans ?_
    exact congrArg (· ≫ SSet.const s) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **Maps out of a category with an initial object are determined by their value there.** -/
theorem areNaturallyEquivalentOver_of_initial {C : Type u} [Category.{v} C]
    {S D : SSet.{max u v}} [SSet.Quasicategory S] {q : D ⟶ S} (hq : SSet.leftFibrations q)
    {x₀ : C} (hx : IsInitial x₀) {F G : nerve C ⟶ D} (h : G ≫ q = F ≫ q)
    (e : AreNaturallyEquivalentOver q (SSet.const (X := Δ[0]) (nerveEquiv.symm x₀) ≫ F)
      (SSet.const (X := Δ[0]) (nerveEquiv.symm x₀) ≫ G)) :
    AreNaturallyEquivalentOver q F G := by
  let α : (Functor.const C).obj x₀ ⟶ 𝟭 C :=
    { app := fun y => hx.to y
      naturality := fun _ _ _ => hx.hom_ext _ _ }
  have key := areNaturallyEquivalentOver_ι₁_comp hq (g := nerveHomotopy α ≫ F ≫ q)
    (H := nerveHomotopy α ≫ F) (M := nerveHomotopy α ≫ G) (Category.assoc _ _ _)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)) ?_
  · rw [ι₁_nerveHomotopy_assoc, ι₁_nerveHomotopy_assoc] at key
    exact key
  · have hc : nerveMap ((Functor.const C).obj x₀) =
        SSet.stdSimplex.isTerminalObj₀.from (nerve C) ≫
          SSet.const (X := Δ[0]) (nerveEquiv.symm x₀) :=
      (InfinityCat.nerveMap_const x₀).trans (SSet.comp_const _ _).symm
    rw [ι₀_nerveHomotopy_assoc, ι₀_nerveHomotopy_assoc, hc, Category.assoc, Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _ e

end LanglandsSpectral
