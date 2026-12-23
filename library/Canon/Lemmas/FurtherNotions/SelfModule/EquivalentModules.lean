import Canon.Lemmas.FurtherTheory.LeftTensored.LocallyCoCartesian
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Transfer
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.FurtherNotions.SelfModule.PresentableRestriction

/-!
# What is equivalent to a module is a module

Let an infinity-category be equivalent to a module over a symmetric monoidal infinity-category, over
the algebra and over the finite sets with a marked point.  If its map to these two is an
isofibration, it is a module itself, and one in presentable infinity-categories if the given one is.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `FurtherNotions.isCommutativeModule_of_isEquivalence`
* `FurtherNotions.isPresentableCommutativeModule_of_isEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V M M' : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {E : M' ⟶ M} (hE : IsEquivalence E)

/-- The maps of fibres to the algebra are compatible with a map of modules. -/
theorem fibreMapOver_comp (h : r ≫ q = s ≫ NMarked.collapse)
    (h' : (E ≫ r) ≫ q = (E ≫ s) ≫ NMarked.collapse) (x : (NMarked.{u} Unit) _⦋0⦌) :
    fibreMapOver NMarked.collapse (E ≫ r) h' x =
      fibreMap E rfl x ≫ fibreMapOver NMarked.collapse r h x := by
  have h₁ : fibreMap E rfl x ≫ (fibre s _).ι = (fibre (E ≫ s) _).ι ≫ E := Subcomplex.lift_ι _ _
  have h₂ : fibreMapOver NMarked.collapse r h x ≫ (fibre q _).ι = (fibre s _).ι ≫ r :=
    Subcomplex.lift_ι _ _
  refine (cancel_mono (fibre q _).ι).1 ((Subcomplex.lift_ι _ _).trans ?_)
  rw [Category.assoc, h₂, reassoc_of% h₁]

variable {he : (E ≫ r) ≫ q = (E ≫ s) ≫ NMarked.collapse}
  (hM' : InfinityCat.IsIsofibration (pullback.lift (E ≫ r) (E ≫ s) he))

include hE hM'

/-- **What is equivalent to a module is a module**, if its map to the bases is an isofibration. -/
theorem isCommutativeModule_of_isEquivalence (h : IsCommutativeModule q s r) :
    IsCommutativeModule q (E ≫ s) (E ≫ r) := by
  have hs := h.isCoCartesianFibration
  have hq := h.isSymmetricMonoidal
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hs.1
  have : Quasicategory M := quasicategory_of_innerFibration s
  have : Quasicategory M' := hM'.1
  have hs' : IsCoCartesianFibration (E ≫ s) :=
    FurtherTheory.LeftTensored.isCoCartesianFibration_of_isEquivalence hE hs rfl <| by
      have := hM'.trans ((isIsofibration_of_isCoCartesianFibration
        hq.isCoCartesianFibration).of_isPullback (IsPullback.of_hasPullback q NMarked.collapse))
      rwa [pullback.lift_snd] at this
  have := hs'.1
  have hE' := hE.isEquivalenceOver hs' hs rfl
  have hc : ∀ e, IsCoCartesianEdge (E ≫ s) e → IsCoCartesianEdge s (E.app _ e) := fun e he =>
    (FoundationalLemmas.isCoCartesianEdge_app_iff hE e).2 he
  refine ⟨hq, he, hM', hs', fun e he => h.isCoCartesianEdge_map _ (hc e he), fun n => ?_⟩
  obtain ⟨F, hF, hF'⟩ := h.segal n
  obtain ⟨F', hF''⟩ := hs'.exists_isAssociatedFunctor (NMarked.forgetEdge.{u} Unit n)
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := hq.isCoCartesianFibration.1
  have := fun m => quasicategory_fibre q (NFin.pt.{u} m)
  refine ⟨F', hF'', (isEquivalence_id_tensorHom
    (hE'.isEquivalence_fibreMap (NMarked.pt 0))).of_comp_right ?_⟩
  refine ((hE'.isEquivalence_fibreMap (NMarked.pt n)).comp hF').of_areNaturallyEquivalent ?_
  rw [lift_map, Category.comp_id, comp_lift, fibreMapOver_comp h.comp_eq he]
  exact (areNaturallyEquivalent_refl _).prod_lift
    (hF''.areNaturallyEquivalent_comp_fibreMap hs E rfl hc hF).symm

/-- The same for modules in presentable infinity-categories. -/
theorem isPresentableCommutativeModule_of_isEquivalence
    (h : IsPresentableCommutativeModule.{w} q s r) :
    IsPresentableCommutativeModule.{w} q (E ≫ s) (E ≫ r) := by
  obtain ⟨hm, -⟩ := id h
  have hm' := isCommutativeModule_of_isEquivalence hE hM' hm
  have hs := hm.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hs.1
  have := hm'.isCoCartesianFibration.1
  have := hm.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory M' := hM'.1
  have : Quasicategory M := quasicategory_of_innerFibration s
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre (E ≫ s) (NMarked.pt.{u} (ι := Unit) m)
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  have hc : ∀ e, IsCoCartesianEdge (E ≫ s) e → IsCoCartesianEdge s (E.app _ e) := fun e he =>
    (FoundationalLemmas.isCoCartesianEdge_app_iff hE e).2 he
  have hE₀ := (hE.isEquivalenceOver hm'.isCoCartesianFibration hs rfl).isEquivalence_fibreMap
    (NMarked.pt 0)
  let P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse r hm.comp_eq (NMarked.pt 1)
  let P' : (fibre (E ≫ s) (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse (E ≫ r) hm'.comp_eq (NMarked.pt 1)
  have hP : P' = fibreMap E rfl (NMarked.pt 1) ≫ P := fibreMapOver_comp hm.comp_eq he _
  obtain ⟨⟨_, hp⟩, hT⟩ :=
    (isPresentableCommutativeModule_iff hm (P := P) (Subcomplex.lift_ι _ _)).1 h
  refine (isPresentableCommutativeModule_iff hm' (P := P') (Subcomplex.lift_ι _ _)).2
    ⟨⟨inferInstance, hE₀.isPresentable_iff.2 hp⟩, fun F' D' T' hF' hD' hDT' => ?_⟩
  obtain ⟨F, hF, -, -, Q, hQ, -⟩ := hm.segal 1
  obtain ⟨D, hD⟩ : ∃ D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0), _ :=
    hs.exists_isAssociatedFunctor (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
  obtain ⟨F₁, hF₁, hE₁⟩ := hm'.segal 1
  have hE' : IsEquivalence (lift P' F') := by
    have := hE₁.2.1
    exact hE₁.of_areNaturallyEquivalent ((areNaturallyEquivalent_refl _).prod_lift
      (IsAssociatedFunctor.areNaturallyEquivalent hm'.isCoCartesianFibration rfl hF₁ hF'))
  have hDT : AreNaturallyEquivalent D (lift P F ≫ Q ≫ D) := by
    have := hQ.comp_right D
    rwa [Category.id_comp, Category.assoc] at this
  refine preservesColimitsInEachVariable_of_isEquivalence (fun K hK => hp.hasColimitsOfShape hK)
    (hT F D (Q ≫ D) hF hD hDT) (isEquivalence_of_isIso (𝟙 _)) hE₀ hE₀ (hE'.cancel_left ?_)
  have h₁ : AreNaturallyEquivalent (D' ≫ fibreMap E rfl (NMarked.pt 0))
      (fibreMap E rfl (NMarked.pt 1) ≫ D) :=
    hD'.areNaturallyEquivalent_comp_fibreMap hs E rfl hc hD
  have h₂ : AreNaturallyEquivalent (F' ≫ fibreMap E rfl (NMarked.pt 0))
      (fibreMap E rfl (NMarked.pt 1) ≫ F) :=
    hF'.areNaturallyEquivalent_comp_fibreMap hs E rfl hc hF
  have h₃ := (((areNaturallyEquivalent_refl P').prod_lift h₂).comp_right (Q ≫ D)).symm
  have h₄ := hDT.comp_left (fibreMap E rfl (NMarked.pt 1))
  rw [comp_lift_assoc, ← hP] at h₄
  rw [lift_map_assoc, Category.comp_id, ← Category.assoc]
  exact ((hDT'.comp_right _).symm.trans (h₁.trans h₄)).trans h₃

end FurtherNotions
