/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.SegalSpace

/-!
# The points of the spaces of arrows of a simplicial space

The space of arrows from `x` to `y` has a point over an arrow `e` exactly when level `0` has an
edge from the source of `e` to `x` and an edge from the target of `e` to `y`. When level `0` is
not a Kan complex the direction of these edges matters: in the constant simplicial space on the
nerve of a preordered set there is an arrow from `a` to `b` exactly when `a` and `b` have a common
lower bound.

## Main results

* `Supplements.exists_point_mapSpace_iff`: the points over a given arrow.
* `Supplements.nonempty_mapSpace_const_nerve_iff`: the constant simplicial spaces on preordered
  sets.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace Supplements

/-- An edge of a product of simplicial sets is a pair of edges. -/
theorem nonempty_edge_tensor_iff {K L : SSet.{u}} (a b : (K ⊗ L) _⦋0⦌) :
    Nonempty (SSet.Edge a b) ↔
      Nonempty (SSet.Edge (X := K) a.1 b.1) ∧ Nonempty (SSet.Edge (X := L) a.2 b.2) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨SSet.Edge.map e (fst K L)⟩, ⟨SSet.Edge.map e (snd K L)⟩⟩
  · rintro ⟨⟨e⟩, ⟨f⟩⟩
    exact ⟨SSet.Edge.mk (X := K ⊗ L) (e.edge, f.edge) (Prod.ext e.src_eq f.src_eq)
      (Prod.ext e.tgt_eq f.tgt_eq)⟩

/-- The homotopy fibre product of `f` and `g` has a point over the points `x` and `y` exactly when
there is an edge from the image of `x` to the image of `y`. -/
theorem exists_point_hoPullback_iff {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (x : X _⦋0⦌)
    (y : Y _⦋0⦌) :
    (∃ v : (hoPullback f g) _⦋0⦌, (hoPullback.fst f g).app _ v = x ∧
      (hoPullback.snd f g).app _ v = y) ↔ Nonempty (SSet.Edge (f.app _ x) (g.app _ y)) := by
  rw [← pathSpace.exists_hom_iff_nonempty_edge]
  constructor
  · rintro ⟨v, rfl, rfl⟩
    refine ⟨SSet.yonedaEquiv.symm v ≫ hoPullback.path f g, ?_, ?_⟩
    · rw [Category.assoc, ← hoPullback.condition₀, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_zero]
      rfl
    · rw [Category.assoc, ← hoPullback.condition₁, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_zero]
      rfl
  · rintro ⟨p, h₀, h₁⟩
    refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const x) (SSet.const y) p
      (by rw [SSet.const_comp, h₀]) (by rw [SSet.const_comp, h₁])), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]

/-- The space of arrows from `x` to `y` has a point over the arrow `e` exactly when level `0` has
an edge from the source of `e` to `x` and an edge from the target of `e` to `y`. -/
theorem exists_point_mapSpace_iff (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌)
    (e : (X _⦋1⦌) _⦋0⦌) :
    (∃ v : (mapSpace X x y) _⦋0⦌, (hoPullback.fst _ _).app (op ⦋0⦌) v = e) ↔
      Nonempty (SSet.Edge (edgeSource X e) x) ∧ Nonempty (SSet.Edge (edgeTarget X e) y) := by
  have hp : (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = (x, y) := by
    have h : ∀ z : (X _⦋0⦌) _⦋0⦌, (SSet.const z : Δ[0] ⟶ X _⦋0⦌).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) = z := fun z => by
      change (X _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
      rw [SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0), op_id]
      exact Functor.map_id_apply (X _⦋0⦌) (op ⦋0⦌) z
    exact Prod.ext (h x) (h y)
  have key := exists_point_hoPullback_iff (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌) e
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [hp] at key
  refine Iff.trans ?_ (key.trans (nonempty_edge_tensor_iff (K := X _⦋0⦌) (L := X _⦋0⦌)
    (edgeSource X e, edgeTarget X e) (x, y)))
  exact exists_congr fun v =>
    (and_iff_left (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))).symm

/-- In the constant simplicial space on the nerve of a preordered set there is an arrow from `a`
to `b` exactly when `a` and `b` have a common lower bound: an arrow is a point of the set, with
paths from it to `a` and to `b`. -/
theorem nonempty_mapSpace_const_nerve_iff (P : Type u) [Preorder P] (a b : P) :
    Nonempty ((mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj (nerve P))
      (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b)) _⦋0⦌) ↔ ∃ c : P, c ≤ a ∧ c ≤ b := by
  have key := exists_point_mapSpace_iff ((Functor.const SimplexCategoryᵒᵖ).obj (nerve P))
    (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b)
  have edge : ∀ x y : (nerve P) _⦋0⦌, Nonempty (SSet.Edge x y) ↔ nerveEquiv x ≤ nerveEquiv y :=
    fun x y => ⟨fun ⟨e⟩ => leOfHom (nerve.homEquiv e), fun h => ⟨nerve.homEquiv.symm (homOfLE h)⟩⟩
  constructor
  · rintro ⟨v⟩
    obtain ⟨h₁, h₂⟩ := (key _).1 ⟨v, rfl⟩
    exact ⟨_, (edge _ _).1 h₁, (edge _ _).1 h₂⟩
  · rintro ⟨c, h₁, h₂⟩
    obtain ⟨v, -⟩ := (key (ComposableArrows.mk₀ c)).2 ⟨(edge _ _).2 h₁, (edge _ _).2 h₂⟩
    exact ⟨v⟩

end Supplements
