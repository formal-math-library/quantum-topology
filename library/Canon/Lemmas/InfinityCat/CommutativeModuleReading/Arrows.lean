import Canon.Lemmas.InfinityCat.CommutativeModule.OfArrows
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Values
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Parts
import Canon.Lemmas.InfinityCat.PrLTensor.AlgebraSegal
import Canon.Lemmas.InfinityCat.PrLTensor.LastMember

/-!
# The module of an object of `Mod_B(Pr^L)`

Let `X` be an object of `Mod_B(Pr^L)^⊗` over `⟨1⟩`.  The infinity-categories of `X` at the sets with
a marked point are products of copies of the algebra `B` and of one copy of the module.  The
coCartesian edges that forget the marked point form a module over the symmetric monoidal
infinity-category of `B`.

## Main results

* `InfinityCat.PrLTensor.isEquivalence_lift_functor_valuesDiagram`: the infinity-category of `X` at
  `n` points and the marked one is the product of that of `B` at `n` points and of the module.
* `InfinityCat.PrLTensor.isCommutativeModule_markedArrows`: the coCartesian edges that forget the
  marked point form a module over the symmetric monoidal infinity-category of `B`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory

namespace InfinityCat

namespace SemiInertFrom

variable {ι : Type} {k : ℕ} (p : ι → Fin k)

/-- The edge of a marked set is the map that forgets the added points. -/
theorem ihomEdge_forgetArrow (x : MarkedFin.{u} ι) :
    ihomEdge ((forgetArrow.{u} p).app _ (nerveEquiv.symm x)) =
      ComposableArrows.mk₁ ((forgetMarks.{u} p).app x) := by
  refine (ihomEdge_app (forgetArrow p) _).trans ?_
  rw [forgetArrow, MonoidalClosed.uncurry_curry]
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)).trans
    (component_nerveHomotopy _ x)
  rw [comp_lift, lift_snd, lift_fst]
  rfl

/-- The edges start at the sets with the added points. -/
theorem forgetArrow_zero : forgetArrow.{u} p ≫ arrowEnd _ 0 = nerveMap (marked.{u} p) := by
  rw [forgetArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy (forgetMarks p)

/-- The edges end at the null maps. -/
theorem forgetArrow_one :
    forgetArrow.{u} p ≫ arrowEnd _ 1 = NMarked.collapse ≫ nerveMap (nullMap.{u} k) := by
  rw [forgetArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₁_nerveHomotopy (forgetMarks p)

/-- Forgetting all points but the added one is an inert map. -/
theorem keepMap_base (p : Unit → Fin 1) (n : ℕ) :
    keepMap p (fun _ : Fin n => (MarkedPos.base : MarkedPos Unit 0)) =
      FinPtd.rho.{u} (n + 1) (Fin.last n) := by
  funext i
  induction i using Fin.addCases with
  | left i => exact (Fin.addCases_left i).trans (if_neg (Fin.castSucc_lt_last i).ne).symm
  | right i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (keepMap_natAdd p _ (0 : Fin 1)).trans (if_pos rfl).symm

end SemiInertFrom

open coCartesianArrowsOver

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- The functor between the infinity-categories of the values at a map of semi-inert maps is that of
the edge of the values. -/
theorem valuesDiagram_edgeMk {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}
    (x : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋n⦌)
    (h : (commutativeModulesOver.proj proj.{w, u} B).app _ x = σ ⋙ FinPtd.changeUniverse)
    {a b : SemiInertOver σ} (g : a ⟶ b) :
    (valuesDiagram x h).app (op ⦋1⦌) ⟨(nerve.edgeMk g).edge⟩ =
      (((nerve.edgeMk ((SemiInertOver.changeUniverse σ).map g)).map
        (commutativeModulesOver.valuesOver x h)).map opValue).edge :=
  congrArg ((commutativeModulesOver.valuesOver x h ≫ opValue).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl (by
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm))

variable (X : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌)
  (hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 1) (p : Unit → Fin 1)

/-- **The Segal condition**: the infinity-category of `X` at `n` points and the marked one is the
product of the infinity-category of the algebra at the `n` points and of the module. -/
theorem isEquivalence_lift_functor_valuesDiagram (n : ℕ) :
    IsEquivalence (lift
      (CatInfty.functor ((Ulift.edgeUp (edgeAt (SemiInertFrom.forgetArrow.{u} p)
        (NMarked.pt n))).map (valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of 1)) X hX))).hom
      (CatInfty.functor ((Ulift.edgeUp ((NMarked.forgetEdge.{u} Unit n).map
        (SemiInertFrom.forgetArrow.{u} p ≫ arrowEnd _ 0))).map
          (valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of 1)) X hX))).hom) := by
  let g : (SemiInertFrom.marked.{u} p).obj (MarkedFin.of n) ⟶
    (SemiInertFrom.nullMap 1).obj (FinPtd.of n) :=
      (SemiInertFrom.forgetMarks.{u} p).app (MarkedFin.of n)
  let h := (SemiInertFrom.marked.{u} p).map
    (show MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0 from fun _ => MarkedPos.base)
  refine isEquivalence_lift_functor_congr
    ((valuesDiagram_edgeMk (σ := ComposableArrows.mk₀ (FinPtd.of 1)) X hX g).symm.trans
      (congrArg _ ?_))
    ((valuesDiagram_edgeMk (σ := ComposableArrows.mk₀ (FinPtd.of 1)) X hX h).symm.trans
      (congrArg _ ?_))
    (isEquivalence_lift_functor_of_last (n := n) ?_ ?_ _ _
      (commutativeModulesOver.isCoCartesianEdge_valuesOver X _ _ rfl ?_)
      (commutativeModulesOver.isCoCartesianEdge_valuesOver X _ _ rfl ?_) ?_ ?_
      (commutativeModulesOver.proj_valuesOver X _ _)
      ((commutativeModulesOver.proj_valuesOver X _ _).trans ?_))
  · exact congrArg ULift.up (SemiInertFrom.ihomEdge_forgetArrow.{u} p (MarkedFin.of n)).symm
  · refine congrArg ULift.up ?_
    refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋1⦌) (NMarked.forgetEdge.{u} Unit n).edge)
      (SemiInertFrom.forgetArrow_zero.{u} p)).symm
    exact (nerveMap_app_mk₁ _ _).symm
  · exact commutativeModulesOver.proj_valuesOver_vertex X _ _
  · exact commutativeModulesOver.proj_valuesOver_vertex X _ _
  · exact FinPtd.isInert_fstPart n 1
  · exact (congrArg (FinPtd.IsInert (m := FinPtd.of (n + 1)) (n := FinPtd.of 1))
      (SemiInertFrom.keepMap_base p n)).mpr (NFin.isInertEdge_rho _ _)
  · exact fun i => show MarkedPos.fstPart n 1 (Fin.castAdd 1 i) = some i from Fin.addCases_left i
  · exact show MarkedPos.fstPart n 1 (Fin.natAdd n (0 : Fin 1)) = none from Fin.addCases_right 0
  · exact congrArg (fun φ : FinPtd.of.{u + 1} (n + 1) ⟶ FinPtd.of 1 => (nerve.edgeMk φ).edge)
      (SemiInertFrom.keepMap_base p n)

/-- **An object of `Mod_B(Pr^L)` is a module over the algebra**: the coCartesian edges that forget
the marked point form a module over the symmetric monoidal infinity-category of `B`. -/
theorem isCommutativeModule_markedArrows
    {z : markedArrows X hX p ⟶ catElements (algebraDiagram B)}
    (hz : z ≫ partOf (algebraDiagram_eq X hX) = finish _ _)
    (hzq : z ≫ catElements.proj _ = coCartesianArrowsOver.proj _ _ ≫ NMarked.collapse) :
    IsCommutativeModule (catElements.proj (algebraDiagram B)) (coCartesianArrowsOver.proj _ _)
      z := by
  have hP := isCoCartesianFibration_catElementsProj
    (valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of 1)) X hX)
  refine isCommutativeModule_arrowsOver hP
    (isSymmetricMonoidal_catElementsProj (isOperadMap_algebraSection proj B))
    (isPullback_partOf (algebraDiagram_eq X hX)) (SemiInertFrom.forgetArrow_one p) hz hzq
    fun n => ?_
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    (edgeAt (SemiInertFrom.forgetArrow.{u} p) (NMarked.pt n))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    ((NMarked.forgetEdge.{u} Unit n).map (SemiInertFrom.forgetArrow.{u} p ≫ arrowEnd _ 0))
  exact ⟨G, H, hG, hH, isEquivalence_lift_of_functor _ _ _
    (isEquivalence_lift_functor_valuesDiagram X hX p n) hG hH⟩

end PrLTensor

end InfinityCat
