import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Components of fibres under a retraction up to homotopy

Maps over a base that are naturally equivalent over it agree on the components of every fibre. So
a map with a retraction up to homotopy over the base is injective on these components.

## Main results

* `InfinityCat.mapπ₀_overFibreMap_eq`
* `InfinityCat.injective_mapπ₀_overFibreMap_of_retraction`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open Opposite SSet

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} {W V : Over B}

/-- Naturally equivalent maps over the base agree on components of the fibres. -/
theorem mapπ₀_overFibreMap_eq {f g : W ⟶ V}
    (h : AreNaturallyEquivalentOver V.hom f.left g.left) (v : B _⦋0⦌) :
    SSet.mapπ₀ (overFibreMap f v) = SSet.mapπ₀ (overFibreMap g v) := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  rw [Over.w f] at hH
  let H' : pullback W.hom (SSet.const (X := Δ[0]) v) ⊗ Δ[1] ⟶
      pullback V.hom (SSet.const (X := Δ[0]) v) :=
    pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ H) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, hH, whiskerRight_fst_assoc, pullback.condition, SSet.comp_const,
        SSet.comp_const, SSet.comp_const])
  have h₀' : ι₀ ≫ H' = overFibreMap f v := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, h₀]
    exact (pullback.lift_fst _ _ _).symm
  have h₁' : ι₁ ≫ H' = overFibreMap g v := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, h₁]
    exact (pullback.lift_fst _ _ _).symm
  funext a
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← h₀', ← h₁']
  refine SSet.π₀.sound (Edge.mk (X := pullback V.hom (SSet.const (X := Δ[0]) v))
    (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H')) ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, comp_lift_assoc,
      SSet.comp_const, Category.comp_id]
    refine (congrArg yonedaEquiv (?_ : _ = SSet.const x ≫ ι₀ ≫ H')).trans ?_
    · rw [← Category.assoc]
      exact congrArg (· ≫ H') (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)
    · rw [SSet.const_comp, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, comp_lift_assoc,
      SSet.comp_const, Category.comp_id]
    refine (congrArg yonedaEquiv (?_ : _ = SSet.const x ≫ ι₁ ≫ H')).trans ?_
    · rw [← Category.assoc]
      exact congrArg (· ≫ H') (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)
    · rw [SSet.const_comp, yonedaEquiv_const]

/-- A map with a retraction up to homotopy over the base is injective on the components of every
fibre. -/
theorem injective_mapπ₀_overFibreMap_of_retraction {z : W ⟶ V} {r : V ⟶ W}
    (h : AreNaturallyEquivalentOver W.hom (z ≫ r).left (𝟙 W.left)) (v : B _⦋0⦌) :
    Function.Injective (SSet.mapπ₀ (overFibreMap z v)) := by
  have e := mapπ₀_overFibreMap_eq (f := z ≫ r) (g := 𝟙 W) h v
  have hid : overFibreMap (𝟙 W) v = 𝟙 _ :=
    pullback.hom_ext (by simp [overFibreMap, pullback.map]) (by simp [overFibreMap, pullback.map])
  have hc : overFibreMap (z ≫ r) v = overFibreMap z v ≫ overFibreMap r v :=
    pullback.hom_ext (by
      erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro a a' ha
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective a'
  have hx := congrFun e (SSet.π₀.mk x)
  have hx' := congrFun e (SSet.π₀.mk x')
  rw [hc, hid, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hx hx'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at ha
  exact hx.symm.trans ((congrArg (SSet.mapπ₀ (overFibreMap r v)) ha).trans hx')

end InfinityCat

end
