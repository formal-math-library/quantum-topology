/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CartesianInvertibleBase
import Canon.Lemmas.InfinityCat.PrLExchange.SquarePasting

/-!
# Right adjointable arrows between edges

A square in the base of a fibration is an arrow between two of its edges.  The right adjointable
ones are closed under composition, contain the equivalences, and only depend on their class.

## Main definitions and results

* `InfinityCat.IsAdjointableArrow q e`: the square of the arrow `e` is right adjointable.
* `InfinityCat.IsAdjointableArrow.comp`, `InfinityCat.IsAdjointableArrow.congr`
* `InfinityCat.IsAdjointableArrow.of_comp`: cancellation along arrows that detect Cartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- A simplex of edges, as a prism. -/
def prismOf {n : ℕ} (t : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋n⦌) : Δ[n] ⊗ Δ[1] ⟶ S :=
  (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm t)

/-- The faces of a simplex of edges. -/
theorem δ_prismOf {n : ℕ} (i : Fin (n + 2)) (t : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋n + 1⦌) :
    stdSimplex.δ i ▷ Δ[1] ≫ prismOf t = prismOf (((ihom (Δ[1] : SSet.{u})).obj S).δ i t) := by
  rw [prismOf, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalClosed.uncurry_natural_left,
    stdSimplex.δ_comp_yonedaEquiv_symm]
  rfl

/-- The ends of a simplex of edges. -/
theorem lift_const_prismOf {n : ℕ} (t : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋n⦌)
    (k : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const k) ≫ prismOf t = SSet.yonedaEquiv.symm t ≫ SSet.evalAt S k := by
  rw [comp_evalAt, prismOf, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- An arrow between edges of the base is *right adjointable* when its square is. -/
def IsAdjointableArrow (q : X ⟶ S) {a b : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌} (e : Edge a b) :
    Prop :=
  IsRightAdjointableSquare q (prismOf e.edge)

namespace IsAdjointableArrow

variable [Quasicategory S] (hq : IsCoCartesianFibration q)
  (hq' : IsCoCartesianFibration (opFunctor.map q))
  {a b c : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌} {e : Edge a b} {f : Edge b c} {g : Edge a c}
include hq hq'

/-- Right adjointable arrows compose. -/
theorem comp (he : IsAdjointableArrow q e) (hf : IsAdjointableArrow q f)
    (s : Edge.CompStruct e f g) : IsAdjointableArrow q g := by
  have h := IsRightAdjointableSquare.paste hq hq' (π := prismOf s.simplex)
    (by rwa [δ_prismOf, s.d₂]) (by rwa [δ_prismOf, s.d₀])
  rwa [δ_prismOf, s.d₁] at h

omit hq' in
/-- Equivalences of edges are right adjointable. -/
theorem of_isInvertibleEdge (he : InfinityCat.IsInvertibleEdge e) : IsAdjointableArrow q e := by
  refine isRightAdjointableSquare_of_forall hq fun g hg hgc => ?_
  obtain ⟨s, hs, hs₀, hc⟩ := hq.exists_coCartesian_homotopy g _ hg.symm
  refine ⟨s, hs, hs₀, hc, ?_⟩
  have : Quasicategory X := have := hq.1; quasicategory_of_innerFibration q
  have hi (k : (Δ[1] : SSet.{u}) _⦋0⦌) : S.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const k) ≫ prismOf e.edge)) := by
    rw [lift_const_prismOf, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (isInvertibleEdge_iff_edge _).1 (he.map (SSet.evalAt S k))
  have c₀ := hc (stdSimplex.obj₀Equiv.symm 0)
  have c₁ := hc (stdSimplex.obj₀Equiv.symm 1)
  rw [yonedaEquiv_const_comp] at c₀ c₁
  have hg₀ : IsCoCartesianEdge q (s.app _ (unitSquareEdge 0 0 1 0).edge) := by
    have h : SSet.yonedaEquiv (ι₀ ≫ s) = s.app _ (unitSquareEdge 0 0 1 0).edge :=
      yonedaEquiv_ι_comp s 0
    rw [← h, hs₀]
    refine isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' (SSet.yonedaEquiv g))
      (IsCartesianEdge.isInvertibleEdge_of_base hq.1 (Edge.mk' (SSet.yonedaEquiv g)) hgc ?_)
    change S.IsInvertibleEdge (q.app _ (SSet.yonedaEquiv g))
    rw [← SSet.yonedaEquiv_comp, hg]
    exact hi _
  have face (t : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌) (i : Fin 3) {x} (h : _ = x) :
      X.δ i (s.app _ t) = s.app _ x :=
    (δ_naturality_apply s i t).symm.trans (congrArg (s.app _) h)
  have hd : IsCoCartesianEdge q (s.app _ (unitSquareEdge 0 0 1 1).edge) := by
    have t := unitSquareTriangle.{u} 1 0
    rw [← face t.simplex 1 t.d₁]
    exact IsCoCartesianEdge.long_of_triangle hq.1 _ (face _ 2 t.d₂ ▸ hg₀) (face _ 0 t.d₀ ▸ c₁)
  have hk : IsCoCartesianEdge q (SSet.yonedaEquiv (ι₁ ≫ s)) := by
    have h : SSet.yonedaEquiv (ι₁ ≫ s) = s.app _ (unitSquareEdge 0 1 1 1).edge :=
      yonedaEquiv_ι_comp s 1
    have t := unitSquareTriangle.{u} 0 1
    rw [h, ← face t.simplex 0 t.d₀]
    exact IsCoCartesianEdge.second_of_triangle hq.1 _ (face _ 2 t.d₂ ▸ c₀) (face _ 1 t.d₁ ▸ hd)
  refine isCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' (SSet.yonedaEquiv (ι₁ ≫ s)))
    ((isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hq.1
      (Edge.mk' (SSet.yonedaEquiv (ι₁ ≫ s))) hk ?_))
  change S.IsInvertibleEdge (q.app _ (SSet.yonedaEquiv (ι₁ ≫ s)))
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hs]
  exact hi _

/-- Right adjointability only depends on the class of an arrow. -/
theorem congr (he : IsAdjointableArrow q e) {e' : Edge a b}
    (h : HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated) :
    IsAdjointableArrow q e' := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id b) e').2 (by
    rw [← h]
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  exact comp hq hq' he (of_isInvertibleEdge hq (isInvertibleEdge_id b)) s

/-- **Cancellation** along arrows that detect Cartesian edges. -/
theorem of_comp {ι : Type*} {a : ι → ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌}
    {e : ∀ i, Edge (a i) b} {g : ∀ i, Edge (a i) c} (s : ∀ i, Edge.CompStruct (e i) f (g i))
    (he : ∀ i, IsAdjointableArrow q (e i)) (hg : ∀ i, IsAdjointableArrow q (g i))
    (hd : ∀ k : Δ[1] ⟶ X, k ≫ q = ι₁ ≫ prismOf f.edge → (∀ i, ∃ t : X _⦋2⦌,
      q.app _ t = SSet.yonedaEquiv (ι₁ ≫ prismOf (s i).simplex) ∧ X.δ 0 t = SSet.yonedaEquiv k ∧
        SSet.IsCartesianEdge q (X.δ 2 t) ∧ SSet.IsCartesianEdge q (X.δ 1 t)) →
          SSet.IsCartesianEdge q (SSet.yonedaEquiv k)) : IsAdjointableArrow q f :=
  IsRightAdjointableSquare.of_paste hq hq' (fun i => prismOf (s i).simplex)
    (fun i => by rw [δ_prismOf, (s i).d₀])
    (fun i => by
      rw [δ_prismOf, (s i).d₂]
      exact he i)
    (fun i => by
      rw [δ_prismOf, (s i).d₁]
      exact hg i) hd

end IsAdjointableArrow

end InfinityCat

end
