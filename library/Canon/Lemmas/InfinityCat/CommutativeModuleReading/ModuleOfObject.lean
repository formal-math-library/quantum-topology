import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Presentable
import Canon.Lemmas.FurtherNotions.SelfModule.EquivalentAlgebra
import Canon.Lemmas.FurtherNotions.SelfModule.EquivalentFunctors

/-!
# The objects of `Mod_B(Pr^L)` are modules in presentable infinity-categories

Let `q` be the symmetric monoidal infinity-category of an algebra `B` of `Pr^L`.  An object of
`Mod_B(Pr^L)` is the same as a module over `q` in presentable infinity-categories.  Here we show
that each object is read by such a module.

## Main results

* `InfinityCat.PrLTensor.exists_module_isReading`: every object of `Mod_B(Pr^L)` is read by a
  module in presentable infinity-categories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory

namespace InfinityCat

namespace coCartesianArrowsOver

variable {X S W Y : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S} {t : Y ⟶ X}
  {q : Y ⟶ W} {a : (coCartesianArrowsOver p g : SSet.{u}) ⟶ Y}

/-- The starts of the arrows are a trivial fibration onto the base change along them. -/
theorem rlp_of_isPullback_start (hp : IsCoCartesianFibration p)
    (sq : IsPullback t q p (g ≫ arrowEnd S 0)) (ha : a ≫ t = start p g) (haq : a ≫ q = proj p g) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp a := by
  intro A K i hi
  have : Mono i := hi
  refine ⟨fun {σ b} w => ?_⟩
  obtain ⟨σ', h₁, h₂, h₃⟩ := exists_extension hp i σ (b ≫ q) (b ≫ t)
    (by rw [← haq, ← Category.assoc, w.w, Category.assoc])
    (by rw [Category.assoc, sq.w, Category.assoc])
    (by rw [← ha, ← Category.assoc, ← w.w, Category.assoc])
  exact ⟨⟨σ', h₁, sq.hom_ext (by rw [Category.assoc, ha, h₃]) (by rw [Category.assoc, haq, h₂])⟩⟩

end coCartesianArrowsOver

open coCartesianArrowsOver

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  (X : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌)
  (hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 1) (p : Unit → Fin 1)

/-- **Every object of `Mod_B(Pr^L)` is a module in presentable infinity-categories** over the
symmetric monoidal infinity-category of `B`. -/
theorem exists_module_isReading {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {c : catElements (algebraDiagram B) ⟶ V}
    (hc : IsClassifyingEquivalence (algebraDiagram B) q c) :
    ∃ (T : SSet.{u}) (s : T ⟶ NMarked.{u} Unit) (r : T ⟶ V)
      (m : catElements (markedDiagram X hX p) ⟶ T),
      IsPresentableCommutativeModule.{w} q s r ∧ IsReading X hX p q c s r m := by
  let P := catElements.proj (valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of 1)) X hX)
  let g := SemiInertFrom.forgetArrow.{u} p
  have hP := isCoCartesianFibration_catElementsProj
    (valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of 1)) X hX)
  have sqz := isPullback_partOf (algebraDiagram_eq X hX)
  have sqa : IsPullback (partOf (r := nerveMap (SemiInertFrom.marked p))
      (χ := valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of 1)) X hX) rfl)
      (catElements.proj (markedDiagram X hX p)) P (g ≫ arrowEnd _ 0) := by
    rw [SemiInertFrom.forgetArrow_zero]
    exact isPullback_partOf rfl
  let z : markedArrows X hX p ⟶ catElements (algebraDiagram B) :=
    sqz.lift (finish P g) (coCartesianArrowsOver.proj P g ≫ NMarked.collapse)
      (finish_comp.trans ((congrArg (coCartesianArrowsOver.proj P g ≫ ·)
        (SemiInertFrom.forgetArrow_one p)).trans (Category.assoc _ _ _).symm))
  let a : markedArrows X hX p ⟶ catElements (markedDiagram X hX p) :=
    sqa.lift (start P g) (coCartesianArrowsOver.proj P g) start_comp
  have haq : a ≫ catElements.proj (markedDiagram X hX p) = coCartesianArrowsOver.proj P g :=
    sqa.lift_snd _ _ _
  have h := isPresentableCommutativeModule_markedArrows X hX p (z := z) (sqz.lift_fst _ _ _)
    (sqz.lift_snd _ _ _)
  obtain ⟨T, s, r, m, hT, hm, hmr⟩ :=
    FurtherNotions.exists_isPresentableCommutativeModule_of_isEquivalenceOver h hc.1 hc.2
  have hs := h.1.isCoCartesianFibration
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.1.isIsofibration.1
  have := hT.1.isIsofibration.1
  have := hc.1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hD := isCoCartesianFibration_catElementsProj (markedDiagram X hX p)
  have := hD.1
  have hQ : Quasicategory (catElements (markedDiagram X hX p)) :=
    quasicategory_of_innerFibration (catElements.proj _)
  have ha : IsEquivalence a := @FurtherNotions.isEquivalence_of_rlp _ _ hQ _
    (rlp_of_isPullback_start hP sqa (sqa.lift_fst _ _ _) haq)
  obtain ⟨b, hb, hb₁, hb₂⟩ := (ha.isEquivalenceOver_of_isIsofibration
      (isIsofibration_of_isCoCartesianFibration hs)
      (isIsofibration_of_isCoCartesianFibration hD) haq).2
  refine ⟨T, s, r, b ≫ m, hT, ⟨hT.1.isCoCartesianFibration, ?_⟩, a, z, sqa.lift_fst _ _ _,
    sqz.lift_fst _ _ _, ?_⟩
  · exact FurtherNotions.isEquivalenceOver_comp ⟨hb, a, haq,
      LanglandsSpectral.areNaturallyEquivalentOver_symm hb₂,
      LanglandsSpectral.areNaturallyEquivalentOver_symm hb₁⟩ hm
  · have e := hb₁.comp_of_comm (q := q) (z ≫ c) NMarked.collapse
      ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) hc.2.1).trans (sqz.lift_snd _ _ _)))
    rw [Category.id_comp, Category.assoc] at e
    rw [Category.assoc, hmr]
    exact LanglandsSpectral.areNaturallyEquivalentOver_symm e

end PrLTensor

end InfinityCat
