import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibres
import Canon.Lemmas.FurtherNotions.AffineLine.Paths

/-!
# Deformations from families of edges

A family of edges of points of a prestack that lie over the augmentations `K ⊕ M ⟶ K` and end at
one point is a map to the deformations of this point.  Over each `M` it is the map to the relative
fibre.

## Main definitions and results

* `FurtherNotions.isPullback_valueIncl`: the fibres of a relative nerve.
* `FurtherNotions.deformationsLift`: the map to the deformations.
* `FurtherNotions.isWeakEquivalence_deformationsLift`: when it is a weak equivalence over `M`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open InfinityCat.Monadicity (valueIncl)
open InfinityCat.RelativeLocalization (nerveDownIso)
open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

/-- A value of a diagram is the fibre of its relative nerve. -/
theorem isPullback_valueIncl {A : Type (u + 1)} [Category.{u} A]
    (F : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}) (a : A) :
    IsPullback (valueIncl F (ULiftHom.up.obj a)) (stdSimplex.isTerminalObj₀.from _)
      (relativeNerve.proj F ≫ (nerveDownIso A).hom)
        (SSet.const (X := Δ[0]) (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) := by
  refine (isPullback_fibre_point (relativeNerve.proj F ≫ (nerveDownIso A).hom)
    (ComposableArrows.mk₀ a)).of_iso
      (Monadicity.fibreValueIso F (nerveDownIso A).hom (ULiftHom.up.obj a)).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
  · exact (Category.comp_id _).trans ((Iso.eq_inv_comp _).2 (Subcomplex.lift_ι _
      (range_le_fibre _ _ _ (by
        rw [← Category.assoc, Monadicity.valueIncl_proj, const_comp]))))
  · simp
  · simp

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {R : SSet.{u + 1}} (r : R ⟶ nerve (SimplicialObject (ModuleCat.{u} K)))
  (c : (Δ[1] : SSet.{u + 1}) ⊗ R ⟶ Y.points)
  (hc : c ≫ Y.proj = Δ[1] ◁ r ≫ MonoidalClosed.uncurry (augmentations K))
  (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 R) ≫ c = SSet.const σ)

/-- **A family of edges over the augmentations that end at the point, as deformations.** -/
def deformationsLift : Over.mk r ⟶ deformationsOver K Y σ :=
  Over.homMk (toPaths r c hc h₁) (toPaths_snd r c hc h₁)

/-- The edges of the deformations of a family. -/
theorem whiskerLeft_deformationsLift (M : SimplicialObject (ModuleCat.{u} K)) :
    Δ[1] ◁ overFibreMap (deformationsLift r c hc h₁) (moduleVertex M) ≫
      deformationEdges M Y σ = Δ[1] ◁ pullback.fst _ _ ≫ c := by
  have h : (deformationsLift r c hc h₁).left ≫ (deformations K Y σ).ι = edgesLift r c hc :=
    toPaths_ι r c hc h₁
  rw [deformationEdges, ← MonoidalClosed.uncurry_natural_left, pullback.lift_fst_assoc,
    Category.assoc, reassoc_of% h, edgesLift, pullback.lift_fst,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

/-- **The deformations of a family over `M` are a relative fibre.** -/
theorem isWeakEquivalence_deformationsLift (M : SimplicialObject (ModuleCat.{u} K))
    (hσ : Y.proj.app _ σ = pointVertex K) {L : SSet.{u + 1}} {i : L ⟶ R}
    (hi : IsPullback i (stdSimplex.isTerminalObj₀.from L) r (SSet.const (moduleVertex M)))
    (hp : (Δ[1] ◁ i ≫ c) ≫ Y.obj.hom = fst _ _ ≫ augmentationPath M)
    (hend : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 L) ≫ Δ[1] ◁ i ≫ c =
      stdSimplex.isTerminalObj₀.from L ≫ deformationPoint hσ ≫ pullback.fst _ _)
    (h : HigherCat.IsWeakEquivalence (mapOver.relativeLift (F := Y.obj) (augmentationPath_one M)
      (deformationPoint hσ) (Δ[1] ◁ i ≫ c) hp hend)) :
    HigherCat.IsWeakEquivalence
      (overFibreMap (deformationsLift r c hc h₁) (moduleVertex M)) := by
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso hi.isoPullback.hom)
    (HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso (deformationFibreHom M hσ))
      ((congrArg HigherCat.IsWeakEquivalence ?_).mp h))
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [mapOver.relativeLift, pullback.lift_fst, Category.assoc, deformationFibreHom_fst]
  refine mapOver.hom_ext _ _ ?_
  rw [mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_deformationsLift, ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (fun z => Δ[1] ◁ z ≫ c) hi.isoPullback_hom_fst.symm

end FurtherNotions
