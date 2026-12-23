import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.Absorption

/-!
# Absorption as a family of arrows

On the nerve of the category of simplices of the marked sets, absorption is a family of arrows from
the marked sets of the first vertices to the sets of steps of the intervals of the dimensions.  No
point is sent to the marked one.  Over the intervals these arrows come from arrows of intervals
along the cut functor.

## Main definitions and results

* `FurtherNotions.absorptionArrows`
* `FurtherNotions.ne_marked_of_absorptionArrows`
* `FurtherNotions.lastVerticesArrows_map`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex MonoidalClosed

noncomputable section

namespace FurtherNotions

section Arrows

variable {J D : Type u} [Category.{0} J] [Category.{0} D] {F G : J ⥤ D}

/-- The family of arrows of a natural transformation. -/
abbrev naturalArrows (α : F ⟶ G) : nerve J ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
  curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy α)

/-- The arrows of a natural transformation start at the values of its source. -/
theorem naturalArrows_start (α : F ⟶ G) : naturalArrows α ≫ arrowEnd _ 0 = nerveMap F := by
  rw [curry_arrowEnd, comp_lift_assoc, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy α

/-- The arrows of a natural transformation end at the values of its target. -/
theorem naturalArrows_finish (α : F ⟶ G) : naturalArrows α ≫ arrowEnd _ 1 = nerveMap G := by
  rw [curry_arrowEnd, comp_lift_assoc, lift_snd, lift_fst]
  exact ι₁_nerveHomotopy α

/-- A family of arrows of a category is determined by its ends and its arrows. -/
theorem arrows_hom_ext {K : SSet.{u}} {f g : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)}
    (h₀ : f ≫ arrowEnd _ 0 = g ≫ arrowEnd _ 0) (h₁ : f ≫ arrowEnd _ 1 = g ≫ arrowEnd _ 1)
    (h : ∀ k, ihomEdge (f.app _ k) = ihomEdge (g.app _ k)) : f = g := by
  have hend : ∀ (k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)) (j : Fin 2),
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ (β_ K Δ[1]).hom ≫ uncurry k =
        k ≫ arrowEnd _ j := fun k j => by
    rw [← lift_const_uncurry, ← Category.assoc]
    refine congrArg (· ≫ uncurry k) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  refine uncurry_injective ((cancel_epi (β_ K Δ[1]).hom).1 ?_)
  refine FieldTheoryResults.DefectTriple.nerve_cylinder_hom_ext ((hend f 0).trans (h₀.trans (hend g 0).symm))
    ((hend f 1).trans (h₁.trans (hend g 1).symm)) fun k => ?_
  have e : ∀ j : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D), ((β_ K Δ[1]).hom ≫ uncurry j).app _
      (K.σ 0 k, stdSimplex.objMk₁ 1) = ihomEdge (j.app _ k) := fun j => by
    rw [ihomEdge_app, SSet.yonedaEquiv_comp]
    refine congrArg ((uncurry j).app _) (Prod.ext (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))) ?_)
    exact congrArg (fun s : ⦋1⦌ ⟶ ⦋0⦌ => K.map s.op k) (Subsingleton.elim _ _)
  rw [e, e, h]

end Arrows

/-- On a chain of intervals the step at which a point is absorbed is found with the last
vertices. -/
theorem cut_map_lastVertices (c : (NDelta.{u} 1).Elements) :
    MarkedFin.cut.map (lastVertices.app c) =
      absorption.app ((CategoryOfElements.map NMarked.cut).obj c) := by
  funext p
  refine isAfter_ext (X := DeltaN.of.{u} fun _ => c.1.unop) fun v => ?_
  refine (isAfter_cut_map (lastVertices.app c).unop (.elem p) v).trans ?_
  refine Iff.trans ?_ (isAfter_absorption ((CategoryOfElements.map NMarked.cut).obj c) p v).symm
  exact (isAfter_cut_map (c.2.map (homOfLE (Fin.zero_le v.rev))).unop (.elem p)
    (Fin.last _)).symm.trans isAfter_last_iff

/-- The reversed intervals of the dimensions of a chain of simplices. -/
def reversedShapes (X : SSet.{u}) : nerve X.Elements ⟶ NDelta.{u} 1 :=
  nerveMap (reversedShape X)

/-- The dimensions do not change along a map. -/
theorem elementsMap_reversedShapes {X Y : SSet.{u}} (f : X ⟶ Y) :
    elementsMap f ≫ reversedShapes Y = reversedShapes X :=
  rfl

/-- Absorption, as a family of arrows of marked sets. -/
def absorptionArrows :
    nerve (NMarked.{u} Unit).Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) :=
  naturalArrows absorption

/-- Absorption starts at the first marked set of a chain. -/
theorem absorptionArrows_start : absorptionArrows.{u} ≫ arrowEnd _ 0 = firstVertex _ :=
  (naturalArrows_start absorption).trans (nerveMap_firstObject _)

/-- Absorption ends at the steps of the dimension of a chain. -/
theorem absorptionArrows_finish :
    absorptionArrows.{u} ≫ arrowEnd _ 1 = reversedShapes _ ≫ NMarked.cut :=
  naturalArrows_finish absorption

/-- **Absorption sends no point to the marked one.** -/
theorem ne_marked_of_absorptionArrows (w : (nerve (NMarked.{u} Unit).Elements) _⦋0⦌) (m n : ℕ)
    (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n)
    (h : ihomEdge (absorptionArrows.app _ w) = (nerve.edgeMk f).edge) (i : Fin m) :
    f i ≠ MarkedPos.marked () := by
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective w
  have key : ∀ {X Y : MarkedFin.{u} Unit} (g : X ⟶ Y),
      ComposableArrows.mk₁ g = ComposableArrows.mk₁ f →
        (∀ p, g p ≠ MarkedPos.marked ()) → f i ≠ MarkedPos.marked () := by
    intro X Y g hg hp
    obtain rfl : X = MarkedFin.of m := congrArg (fun F : ComposableArrows _ 1 => F.obj 0) hg
    obtain rfl : Y = MarkedFin.of n := congrArg (fun F : ComposableArrows _ 1 => F.obj 1) hg
    obtain rfl : g = f := eq_of_heq (congr_arg_heq (fun F : ComposableArrows _ 1 => F.map' 0 1) hg)
    exact hp i
  exact key (absorption.app c) ((ihomEdge_curry_nerveHomotopy absorption c).symm.trans h)
    (absorption_ne_marked c)

/-- The last vertices of a chain of intervals, as a family of arrows of intervals. -/
def lastVerticesArrows :
    nerve (NDelta.{u} 1).Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
  naturalArrows lastVertices

/-- The arrows of last vertices start at the first interval of a chain. -/
theorem lastVerticesArrows_start : lastVerticesArrows.{u} ≫ arrowEnd _ 0 = firstVertex _ :=
  (naturalArrows_start lastVertices).trans (nerveMap_firstObject _)

/-- The arrows of last vertices end at the interval of the dimension of a chain. -/
theorem lastVerticesArrows_finish : lastVerticesArrows.{u} ≫ arrowEnd _ 1 = reversedShapes _ :=
  naturalArrows_finish lastVertices

/-- **Over the intervals absorption comes from the last vertices.** -/
theorem lastVerticesArrows_map :
    lastVerticesArrows.{u} ≫ (ihom (Δ[1] : SSet.{u})).map NMarked.cut =
      elementsMap NMarked.cut ≫ absorptionArrows := by
  have h₀ : (lastVerticesArrows.{u} ≫ (ihom (Δ[1] : SSet.{u})).map NMarked.cut) ≫ arrowEnd _ 0 =
      (elementsMap NMarked.cut ≫ absorptionArrows) ≫ arrowEnd _ 0 := by
    rw [Category.assoc, map_arrowEnd, ← Category.assoc, lastVerticesArrows_start, Category.assoc,
      absorptionArrows_start, firstVertex_naturality]
  have h₁ : (lastVerticesArrows.{u} ≫ (ihom (Δ[1] : SSet.{u})).map NMarked.cut) ≫ arrowEnd _ 1 =
      (elementsMap NMarked.cut ≫ absorptionArrows) ≫ arrowEnd _ 1 := by
    rw [Category.assoc, map_arrowEnd, ← Category.assoc, lastVerticesArrows_finish, Category.assoc,
      absorptionArrows_finish, ← Category.assoc, elementsMap_reversedShapes]
  refine arrows_hom_ext h₀ h₁ fun k => ?_
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective k
  refine (ihomEdge_map_app NMarked.cut _).trans ((congrArg (NMarked.cut.app _)
    (ihomEdge_curry_nerveHomotopy lastVertices c)).trans ((nerveMap_app_mk₁ _ _).trans
      ((congrArg ComposableArrows.mk₁ (cut_map_lastVertices c)).trans ?_)))
  exact (ihomEdge_curry_nerveHomotopy absorption _).symm

end FurtherNotions
