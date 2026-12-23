import Canon.FurtherTheory.IntervalModules
import Canon.FurtherTheory.CubesProduct
import Canon.Lemmas.ChainFactorization.CubeAlgebras

/-!
# Colours and products at vertices

A family of unions of intervals has one colour for each interval, and the product of two families
of unions of cubes has a member for each pair of members.

## Main results

* `FurtherTheory.intervalModules_app_cubesVertex`, `FurtherTheory.intervalModules_app_edge`.
* `FurtherTheory.cubesProduct_app_cubesVertex`.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat ChainFactorization Opposite MonoidalCategory
open Simplicial SSet

noncomputable section

namespace FurtherTheory

open LittleIntervals

/-- The colours of a family of unions of intervals: one in each interval, numbered member by
member. -/
theorem intervalModules_app_cubesVertex {m : ℕ} (c : Fin m → ℕ) :
    intervalModules.{w}.app (op ⦋0⦌) (cubesVertex (d := 1) c) =
      (ComposableArrows.mk₀ (⟨m, leftModuleOperad.Pair.mk (∑ i, c i) ∅,
        fun a => (finSigmaFinEquiv.symm a).1⟩ : ModuleFamily.{w}) :
        (nerve ModuleFamily.{w}) _⦋0⦌) := by
  have hc : FrFam.Hom.IsRectilinear
      (𝟙 (FrFam.of fun i => Sum.inl (c i) : FrFam.{w} 1)) := fun i => IsRectPair.id (c i)
  let A : RectFam.{w} 1 := ⟨_, hc⟩
  have hin : RectFam.nerveIso.inv.app (op ⦋0⦌) (cubesVertex (d := 1) c) =
      (CoherentNerve.ofNerve (RectFam.{w} 1)).app (op ⦋0⦌) (ComposableArrows.mk₀ A) := by
    rw [← show RectFam.nerveIso.hom.app (op ⦋0⦌) ((CoherentNerve.ofNerve (RectFam.{w} 1)).app _
        (ComposableArrows.mk₀ A)) = cubesVertex (d := 1) c from
        Subtype.ext (FrOp.family_injective rfl)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app RectFam.nerveIso.hom_inv_id _) _
  refine (congrArg (CoherentNerve.toNerveApp isConstantOnEdges_intervalModulesFunctor 0) hin).trans
    ((CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans ?_)
  exact ComposableArrows.ext₀ rfl

/-- The member of an interval. -/
theorem exists_interval_index {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    (∃ j : Fin (∑ i, c i), (finSigmaFinEquiv.symm j).1 = i) ↔ 0 < c i :=
  ⟨fun ⟨j, hj⟩ => hj ▸ Fin.pos (finSigmaFinEquiv.symm j).2,
    fun h => ⟨finSigmaFinEquiv ⟨i, ⟨0, h⟩⟩, congrArg Sigma.fst (Equiv.symm_apply_apply _ _)⟩⟩

/-- On the edge of a morphism the colours are its operation. -/
theorem intervalModules_app_edge {A B : RectFam.{w} 1} (F : A ⟶ B)
    (hm : (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ F.1) ∈
      (cubeFamilies.{w} 1).obj (op ⦋1⦌)) :
    intervalModules.app (op ⦋1⦌) (⟨_, hm⟩ : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) =
      (ComposableArrows.mk₁ (intervalModulesFunctor.1.map F) : (nerve ModuleFamily.{w}) _⦋1⦌) := by
  have hin : RectFam.nerveIso.inv.app (op ⦋1⦌) (⟨_, hm⟩ : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) =
      (CoherentNerve.ofNerve (RectFam.{w} 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ F) := by
    rw [← show RectFam.nerveIso.hom.app (op ⦋1⦌) ((CoherentNerve.ofNerve (RectFam.{w} 1)).app _
        (ComposableArrows.mk₁ F)) = (⟨_, hm⟩ : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) from
        Subtype.ext (RectFam.nerveMap_app_edge F)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app RectFam.nerveIso.hom_inv_id _) _
  refine (congrArg (CoherentNerve.toNerveApp isConstantOnEdges_intervalModulesFunctor 1) hin).trans
    ((CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The product of two families has the products of their numbers of cubes. -/
theorem cubesProduct_app_cubesVertex {k l n : ℕ} (h : k + l = n) {a b : ℕ} (c : Fin a → ℕ)
    (r : Fin b → ℕ) :
    (cubesProduct.{w} h).app (op ⦋0⦌) (cubesVertex (d := k) c, cubesVertex (d := l) r) =
      cubesVertex fun z : Fin (a * b) =>
        c (finProdFinEquiv.symm z).1 * r (finProdFinEquiv.symm z).2 :=
  Subtype.ext (FrOp.family_injective rfl)

end FurtherTheory
