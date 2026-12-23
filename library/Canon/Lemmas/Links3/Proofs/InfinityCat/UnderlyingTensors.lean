import Canon.Bridge.Proofs.InfinityCat.Rectification.GridIndex
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.InfinityCat.DeltaOfSymmetric
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.OneSmash
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderlyingEnMonoidal

/-!
# The `n` tensor products of a symmetric monoidal quasicategory

The proofs write a symmetric monoidal quasicategory as a diagram of quasicategories on Segal's
category, and the `E_n`-monoidal quasicategory under it as the diagram of its values at the sets of
cells. Officially both are maps to nerves. The relative nerve of the second diagram is the pullback
of that of the first along the cut functor, so it comes officially from the symmetric monoidal
structure.

## Main results

* `Published3.Links.UnderlyingTensors.isDeltaOfSymmetric_underlyingEn`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat
open HigherCat.Bridge (diagramBase downFunctor)
open Canon (MultiSimplex SegalGamma SymmetricMonoidalQuasicategory)

namespace Published3.Links.UnderlyingTensors

variable (F : SegalGamma ⥤ SSet.{u}) (n : ℕ)

/-- The projection of the relative nerve of a diagram on Segal's category. -/
def gammaBase : Canon.relativeNerve F ⟶ NFin.{u} where
  app m := ↾fun s => (s.base ⋙ FinPtd.ofSegal : ComposableArrows FinPtd.{u} m.unop.len)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The pointed sets of cells of multi-simplices, in Segal's category. -/
def cells : (MultiSimplex n)ᵒᵖ ⥤ SegalGamma :=
  (DeltaN.lift.{u} n).op ⋙ DeltaN.cut.{u} n ⋙ FinPtd.toSegal

/-- The relative nerve of the values at the sets of cells maps to that of the diagram. -/
def cellNerve : Canon.relativeNerve (cells.{u} n ⋙ F) ⟶ Canon.relativeNerve F where
  app _ := ↾fun s =>
    { base := s.base ⋙ cells.{u} n
      fibre := s.fibre
      compat := s.compat }
  naturality _ _ _ := rfl

/-- The relative nerve of the values at the sets of cells is the pullback of the relative nerve
along the cut functor. -/
theorem isPullback_cellNerve :
    IsPullback (cellNerve F n) (diagramBase (cells.{u} n ⋙ F)) (gammaBase F)
      (NDelta.cut.{u} n) := by
  refine IsPullback.of_forall_isPullback_app fun m =>
    (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun s t h => ?_, fun s c h => ?_⟩
  · obtain ⟨b, f, hf⟩ := s
    obtain ⟨b', f', hf'⟩ := t
    obtain ⟨h₁, h₂⟩ := h
    obtain rfl : b = b' := congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len =>
      y ⋙ (downFunctor.{u} n).op) h₂
    obtain rfl : f = f' := eq_of_heq (Canon.RelativeNerve.Simplex.mk.inj h₁).2
    rfl
  · obtain ⟨b, f, hf⟩ := s
    obtain rfl : b = ((show ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len from c) ⋙
        (downFunctor.{u} n).op) ⋙ cells.{u} n :=
      congrArg (fun y : ComposableArrows FinPtd.{u} m.unop.len => y ⋙ FinPtd.toSegal) h
    exact ⟨⟨(show ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len from c) ⋙ (downFunctor.{u} n).op,
      f, hf⟩, rfl, rfl⟩

/-- Isomorphic diagrams have isomorphic relative nerves. -/
instance isIso_mapNat {G H : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (α : G ≅ H) :
    IsIso (Canon.RelativeNerve.mapNat α.hom) := by
  have key : ∀ {G H : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (α : G ≅ H),
      Canon.RelativeNerve.mapNat α.hom ≫ Canon.RelativeNerve.mapNat α.inv = 𝟙 _ := fun α =>
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      show (Canon.RelativeNerve.mapNat α.inv).app m ((Canon.RelativeNerve.mapNat α.hom).app m s) = s
      from Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom_inv_id_app (s.base.obj i)) _)
          (s.fibre i)))
  exact ⟨_, key α, key α.symm⟩

/-- The diagram of the `n` tensor products consists of the values at the sets of cells. -/
noncomputable def diagramIso (C : SymmetricMonoidalQuasicategory.{u}) :
    (C.gridDiagram n).obj (SegalGamma.mk 1) ≅ cells.{u} n ⋙ C.diagram :=
  asIso (C.oneLabel n) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (ofSimplicesIso.{u} n) FinPtd.toSegal)
      C.diagram

/-- **The `n` tensor products of a symmetric monoidal quasicategory.** The relative nerve of the
`E_n`-monoidal quasicategory under a symmetric monoidal quasicategory `C` comes officially from the
relative nerve of `C`. -/
theorem isDeltaOfSymmetric_underlyingEn (C : SymmetricMonoidalQuasicategory.{u}) (n : ℕ) :
    IsDeltaOfSymmetric (gammaBase C.diagram) (diagramBase (C.underlyingEn n).diagram) := by
  have h : IsPullback (Canon.RelativeNerve.mapNat (diagramIso n C).hom)
      (diagramBase (C.underlyingEn n).diagram) (diagramBase (cells.{u} n ⋙ C.diagram)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  exact ⟨_, Category.id_comp (NDelta.cut.{u} n) ▸ h.paste_horiz (isPullback_cellNerve C.diagram n)⟩

end Published3.Links.UnderlyingTensors
