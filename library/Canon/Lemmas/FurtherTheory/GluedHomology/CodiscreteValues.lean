import Canon.Lemmas.FurtherTheory.ConicalExcision.ContractibleTarget
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Symmetric monoidal functors to a contractible target

The product of `N(Fin_*)` with the nerve of the codiscrete category on a nonempty type `A` is a
symmetric monoidal ∞-category `CodiscreteTarget.target A`.  A functor to it over `N(Fin_*)` is a
function on the objects with values in `A`.

## Main results

* `FurtherTheory.CodiscreteTarget.exists_hom_funTensor`: a map to the symmetric monoidal functors
  with values in the target is a family of such functions.
* `FurtherTheory.CodiscreteTarget.exists_isColimitCocone_comp`: such a functor sends every cocone to
  a colimit cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat

noncomputable section

namespace FurtherTheory.CodiscreteTarget

variable {A : Type u} {C K : SSet.{u}}

/-- Functions on the objects of `C` that depend on the vertices of `K` form a map from `K` to the
symmetric monoidal functors from `C` to the target. -/
theorem exists_hom_funTensor (p : C ⟶ NFin.{u}) (w : K _⦋0⦌ → C _⦋0⦌ → A) :
    ∃ ψ : K ⟶ (FunTensor p (proj A) : SSet.{u}),
      ∀ k, (homVertexEquiv C (target A)).symm (ψ.app _ k).1 = homOver p (w k) := by
  let φ : K ⟶ (ihom C).obj (target A) :=
    MonoidalClosed.curry (homOver (fst _ _ ≫ p) fun z => w z.2 z.1)
  have hφ : φ ≫ (ihom C).map (proj A) = SSet.const (homVertexEquiv C NFin p) := by
    rw [← MonoidalClosed.curry_natural_right, homOver_proj]
    ext d k
    exact Functor.functorHom_ext fun _ _ => rfl
  have hv (k) : (homVertexEquiv C (target A)).symm (φ.app _ k) = homOver p (w k) := by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hom_ext fun c => ?_)
    · rw [Category.assoc, homOver_proj, lift_fst_assoc, Category.id_comp, homOver_proj]
    · exact (val_homOver (fst C K ≫ p) (fun z => w z.2 z.1) (c, (SSet.const k).app _ c)).trans
        ((congrArg (w · c) (InfinityCat.const_app_vertex k c)).trans (val_homOver p _ c).symm)
  have hT : Subcomplex.range φ ≤ FunTensor p (proj A) := by
    rintro d _ ⟨k, rfl⟩
    refine ⟨range_le_fibre _ _ φ hφ _ ⟨k, rfl⟩, fun v => ?_⟩
    rw [← NatTrans.naturality_apply]
    exact (isSymMonFunctor_iff p _).2 ((congrArg (· ≫ proj A) (hv _)).trans (homOver_proj _ _))
  exact ⟨Subcomplex.lift φ hT, hv⟩

/-- A functor to the target over `N(Fin_*)` sends every cocone of objects to a colimit cocone. -/
theorem exists_isColimitCocone_comp {p : C ⟶ NFin.{u}} {F : C ⟶ target A} (hF : F ≫ proj A = p)
    {g : K ⊗ Δ[1] ⟶ (underlying p : SSet.{u})} {m : (underlying p : SSet.{u}) _⦋0⦌}
    (hm : ι₁ ≫ g = SSet.const m) :
    ∃ (h : K ⊗ Δ[1] ⟶ (underlying (proj A) : SSet.{u}))
      (x : (underlying (proj A) : SSet.{u}) _⦋0⦌),
      h ≫ (underlying (proj A)).ι = g ≫ (underlying p).ι ≫ F ∧ IsColimitCocone h x :=
  ⟨g ≫ underlyingMap F hF, (underlyingMap F hF).app _ m,
    (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (underlyingMap_ι F hF)),
    isColimitCocone_underlying ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ underlyingMap F hF) hm).trans (const_comp _ _)))⟩

end FurtherTheory.CodiscreteTarget

end
