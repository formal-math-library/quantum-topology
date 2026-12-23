import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Values
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Arrows
import Canon.Lemmas.InfinityCat.ModuleCategory.Presentable
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors

/-!
# The module of an object of `Mod_B(Pr^L)` is presentable

Let `X` be an object of `Mod_B(Pr^L)^⊗` over `⟨1⟩`.  Its module is a presentable infinity-category,
and the algebra `B` acts on it by a functor that preserves small colimits in each variable, since
the action is a map out of a tensor product of presentable infinity-categories.

## Main results

* `InfinityCat.PrLTensor.isPresentableCommutativeModule_markedArrows`: the coCartesian edges that
  forget the marked point form a module in presentable infinity-categories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory

namespace InfinityCat

open coCartesianArrowsOver

namespace PrLTensor

/-- **Actions among presentable infinity-categories preserve colimits in each variable**: if the
functor of an edge of `Pr^L` over the fold map is the functor `T` out of a product, up to
equivalences of the infinity-categories, then `T` preserves small colimits in each variable. -/
theorem preservesColimitsInEachVariable_of_action {x y₀ y₁ : PrLTensor.{w, u} _⦋0⦌}
    (hx : proj.{w, u}.app _ x = NFin.pt 2) {e₀ : Edge x y₀} {e₁ f : Edge x y₁}
    (he₀ : IsCoCartesianEdge proj.{w, u} e₀.edge) (he₁ : IsCoCartesianEdge proj.{w, u} e₁.edge)
    (hp₀ : proj.{w, u}.app _ e₀.edge = (NFin.rho.{u + 1} 2 0).edge)
    (hp₁ : proj.{w, u}.app _ e₁.edge = (NFin.rho.{u + 1} 2 1).edge)
    (hf : proj.{w, u}.app _ f.edge = (NFin.fold.{u + 1} 2).edge) {A M : SSet.{u}}
    {α : (CatInfty.obj (opValue.app _ y₀)).obj ⟶ A} {μ : (CatInfty.obj (opValue.app _ y₁)).obj ⟶ M}
    (hα : IsEquivalence α) (hμ : IsEquivalence μ) {T : A ⊗ M ⟶ M}
    (hT : AreNaturallyEquivalent ((CatInfty.functor (f.map opValue)).hom ≫ μ)
      (lift (CatInfty.functor (e₀.map opValue)).hom (CatInfty.functor (e₁.map opValue)).hom ≫
        (α ⊗ₘ μ) ≫ T)) : PreservesColimitsInEachVariable.{w} T := by
  obtain ⟨_, _, ν, hμν, hνμ⟩ := id hμ
  obtain ⟨_, _, β, hαβ, hβα⟩ := id hα
  have hν : IsEquivalence ν := ⟨inferInstance, inferInstance, μ, hνμ.symm, hμν.symm⟩
  have hβ : IsEquivalence β := ⟨inferInstance, inferInstance, α, hβα.symm, hαβ.symm⟩
  have hm := preservesColimitsInEachVariable_of_fold hx he₀ he₁ hp₀ hp₁ hf
    (m := (α ⊗ₘ μ) ≫ T ≫ ν) (by
      have e := hT.comp_right ν
      have e' := hμν.comp_left (CatInfty.functor (f.map opValue)).hom
      simp only [Category.assoc] at e
      rw [Category.comp_id] at e'
      exact (e'.trans e).symm)
  refine ModuleAlong.preservesColimitsInEachVariable_of_comp hν
    hβ.preservesSmallColimits hν.preservesSmallColimits hm ?_
  have e := ((hβα.comp_left (fst _ _)).prod_lift (hνμ.comp_left (snd _ _))).comp_right (T ≫ ν)
  rw [Category.comp_id, Category.comp_id] at e
  exact e.symm

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  (X : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌)
  (hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 1) (p : Unit → Fin 1)

/-- **An object of `Mod_B(Pr^L)` is a module in presentable infinity-categories**: the coCartesian
edges that forget the marked point form such a module over the symmetric monoidal infinity-category
of `B`. -/
theorem isPresentableCommutativeModule_markedArrows
    {z : markedArrows X hX p ⟶ catElements (algebraDiagram B)}
    (hz : z ≫ partOf (algebraDiagram_eq X hX) = finish _ _)
    (hzq : z ≫ catElements.proj _ = coCartesianArrowsOver.proj _ _ ≫ NMarked.collapse) :
    IsPresentableCommutativeModule.{w} (catElements.proj (algebraDiagram B))
      (coCartesianArrowsOver.proj _ _) z := by
  have hm := isCommutativeModule_markedArrows X hX p hz hzq
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  let σ := ComposableArrows.mk₀ (FinPtd.of.{u} 1)
  let D := valuesDiagram (σ := σ) X hX
  let g := SemiInertFrom.forgetArrow.{u} p
  let up := SemiInertOver.changeUniverse.{u + 1, u} σ
  let val : SemiInertFrom.{u} 1 → PrLTensor.{w, u} _⦋0⦌ := fun i =>
    (commutativeModulesOver.valuesOver X hX).app _ (nerveEquiv.symm (up.obj i))
  have hv : ∀ i, D.app (op ⦋0⦌) ⟨nerveEquiv.symm i⟩ = opValue.app _ (val i) := fun i =>
    congrArg ((commutativeModulesOver.valuesOver X hX ≫ opValue).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  have hs : ∀ k : (NMarked.{u} Unit) _⦋0⦌, D.app (op ⦋0⦌) ⟨(g ≫ arrowEnd _ 0).app (op ⦋0⦌) k⟩ =
      opValue.app _ (val ((SemiInertFrom.marked p).obj (nerveEquiv k))) := fun k => by
    refine Eq.trans ?_ (hv _)
    refine congrArg (fun j => D.app (op ⦋0⦌) ⟨j⟩) ?_
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) k) (SemiInertFrom.forgetArrow_zero p)).trans ?_
    exact ComposableArrows.ext₀ rfl
  have ht : ∀ k : (NMarked.{u} Unit) _⦋0⦌, D.app (op ⦋0⦌) ⟨(g ≫ arrowEnd _ 1).app (op ⦋0⦌) k⟩ =
      opValue.app _ (val ((SemiInertFrom.nullMap 1).obj (MarkedFin.collapse.obj (nerveEquiv k)))) :=
    fun k => by
      refine Eq.trans ?_ (hv _)
      refine congrArg (fun j => D.app (op ⦋0⦌) ⟨j⟩) ?_
      refine (congrArg (fun φ => φ.app (op ⦋0⦌) k) (SemiInertFrom.forgetArrow_one p)).trans ?_
      exact ComposableArrows.ext₀ rfl
  obtain ⟨a, b, ha, hb, h₁, h₂⟩ := exists_values (g := g) D hs ht
  -- the edges of `Pr^L` from the pair of the algebra and the module to the algebra and to the
  -- module, and the edge of the action
  let E {i j : SemiInertFrom.{u} 1} (φ : i ⟶ j) : Edge (val i) (val j) :=
    (nerve.edgeMk (up.map φ)).map (commutativeModulesOver.valuesOver X hX)
  have hE {i j : SemiInertFrom.{u} 1} (φ : i ⟶ j) : D.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ φ⟩ =
      ((E φ).map opValue).edge := valuesDiagram_edgeMk (σ := σ) X hX φ
  let one : MarkedFin.{u} Unit := MarkedFin.of 1
  let k₁ : one ⟶ MarkedFin.of 0 := fun _ => MarkedPos.base
  let k : one ⟶ MarkedFin.of 0 := fun _ => MarkedPos.marked ()
  let e₀ := E ((SemiInertFrom.forgetMarks p).app one)
  let e₁ := E ((SemiInertFrom.marked p).map k₁)
  let f := E ((SemiInertFrom.marked p).map k)
  have hx : proj.{w, u}.app _ (val ((SemiInertFrom.marked p).obj one)) = NFin.pt 2 :=
    commutativeModulesOver.proj_valuesOver_vertex X _ _
  have hk₁ := SemiInertFrom.keepMap_base.{u + 1} p 1
  have hp₀ : proj.{w, u}.app _ e₀.edge = (NFin.rho.{u + 1} 2 0).edge :=
    (commutativeModulesOver.proj_valuesOver X _ _).trans
      (congrArg (fun φ : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 => (nerve.edgeMk φ).edge)
        (funext fun j => by fin_cases j <;> rfl))
  have hp₁ : proj.{w, u}.app _ e₁.edge = (NFin.rho.{u + 1} 2 1).edge :=
    (commutativeModulesOver.proj_valuesOver X _ _).trans
      (congrArg (fun φ : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 => (nerve.edgeMk φ).edge) hk₁)
  have hf : proj.{w, u}.app _ f.edge = (NFin.fold.{u + 1} 2).edge :=
    (commutativeModulesOver.proj_valuesOver X _ _).trans
      (congrArg (fun φ : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 => (nerve.edgeMk φ).edge)
        (funext fun j => by
          fin_cases j <;> exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  have he₀ : IsCoCartesianEdge proj.{w, u} e₀.edge :=
    commutativeModulesOver.isCoCartesianEdge_valuesOver X _ _ rfl (FinPtd.isInert_fstPart 1 1)
  have he₁ : IsCoCartesianEdge proj.{w, u} e₁.edge :=
    commutativeModulesOver.isCoCartesianEdge_valuesOver X _ _ rfl
      ((congrArg (FinPtd.IsInert (m := FinPtd.of 2) (n := FinPtd.of 1)) hk₁).mpr
        (NFin.isInertEdge_rho _ _))
  obtain ⟨θ, hθ⟩ := exists_iso_finishAt (isPullback_partOf (algebraDiagram_eq X hX))
    (SemiInertFrom.forgetArrow_one p) hz hzq (NMarked.pt 1)
  obtain ⟨_, hM⟩ := isPresentable_of_rho hx e₁ he₁ hp₁
  have := (ha (NMarked.pt 0)).1
  have := (ha (NMarked.pt 0)).2.1
  refine (FurtherNotions.isPresentableCommutativeModule_iff hm
    (P := fibreMapOver NMarked.collapse z hzq (NMarked.pt 1)) (Subcomplex.lift_ι _ _)).2
      ⟨⟨inferInstance, (ha (NMarked.pt 0)).isPresentable_iff.1 hM⟩,
        fun F D' T hF hD hDT => ?_⟩
  have hR := (h₁ (NMarked.pt 1) (e₀.map opValue) ((congrArg (fun j => D.app (op ⦋1⦌) ⟨j⟩)
    (SemiInertFrom.ihomEdge_forgetArrow p one)).trans (hE _))).comp_right θ.inv
  have hR' := (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).trans
    (congrArg (a (NMarked.pt 1) ≫ ·) ((Iso.comp_inv_eq θ).2 hθ.symm))) (Category.assoc _ _ _)).mp hR
  have hk {i j : MarkedFin.{u} Unit} (φ : i ⟶ j) :
      D.app (op ⦋1⦌) ⟨(g ≫ arrowEnd _ 0).app (op ⦋1⦌) (nerve.edgeMk φ).edge⟩ =
        ((E ((SemiInertFrom.marked p).map φ)).map opValue).edge := by
    refine Eq.trans ?_ (hE _)
    refine congrArg (fun j => D.app (op ⦋1⦌) ⟨j⟩) ?_
    refine (congrArg (fun ψ : NMarked.{u} Unit ⟶ nerve (SemiInertFrom.{u} 1) =>
      ψ.app (op ⦋1⦌) (nerve.edgeMk φ).edge) (SemiInertFrom.forgetArrow_zero p)).trans ?_
    exact nerveMap_app_mk₁ _ _
  have key₁ : AreNaturallyEquivalent ((CatInfty.functor (e₁.map opValue)).hom ≫ a (NMarked.pt 0))
    (a (NMarked.pt 1) ≫ F) := h₂ (nerve.edgeMk k₁) _ F (hk k₁) hF
  have key : AreNaturallyEquivalent ((CatInfty.functor (f.map opValue)).hom ≫ a (NMarked.pt 0))
    (a (NMarked.pt 1) ≫ D') := h₂ (nerve.edgeMk k) _ D' (hk k) hD
  have := hm.isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_fibre (catElements.proj (algebraDiagram B))
    ((NMarked.collapse (ι := Unit)).app _ (NMarked.pt 1))
  have hT := (areNaturallyEquivalent_action_iff (ha (NMarked.pt 1)) hR' key₁ key T).1 hDT
  have := (hb (NMarked.pt 1)).2.1
  have hα : IsEquivalence (b (NMarked.pt 1) ≫ θ.inv) :=
    (hb (NMarked.pt 1)).comp (@isEquivalence_of_isIso _ _ θ.inv inferInstance this)
  exact preservesColimitsInEachVariable_of_action hx he₀ he₁ hp₀ hp₁ hf hα (ha (NMarked.pt 0)) hT

end PrLTensor

end InfinityCat
