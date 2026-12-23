import Canon.HigherCat.Cell
import Canon.Lemmas.HigherCat.CoherentYoneda
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Homotopy coherent natural transformations between diagrams of discrete simplicial sets

A homotopy coherent natural transformation between two diagrams of discrete simplicial sets is
determined by its values: a map from a simplex into a discrete simplicial set is constant, and
the coherence identity for the last vertex of the simplex expresses the map of a chain through
the value at the end of the chain. Consequently the simplicial set of homotopy coherent natural
transformations out of the boundary of the `k`-cell admits at most one map from any simplicial
set when the target has at most one multi-simplex over each multi-index that is `⦋0⦌` in one of
the first `k` directions, as is the case for a `k`-fold delooping.

## Main results

* `HigherCat.CoherentFamily.IsCoherent.lift_const_last`: the restriction of the map of a chain
  to the last vertex of the simplex.
* `HigherCat.CoherentFamily.ext_of_evalAt`: a coherent family between diagrams of discrete
  simplicial sets is determined by its values.
* `HigherCat.coherentNat_cellBoundary_hom_ext`: uniqueness of maps into the simplicial set of
  homotopy coherent natural transformations out of the boundary of the `k`-cell.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- For a coherent family, the map of a chain `σ`, restricted to a vertex `x` of the value of
the source at the start of the chain and to the last vertex of the simplex, is the value of the
family at the image of `x` at the end of the chain. -/
theorem CoherentFamily.IsCoherent.lift_const_last {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) {n : ℕ} (σ : ComposableArrows D n)
    (x : F.obj σ.left _⦋0⦌) :
    lift (SSet.const ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 K) ≫
        (lift (SSet.const x) (𝟙 (Δ[n] ⊗ K)) ≫ φ n σ) =
      φ.evalAt σ.right ((F.map σ.hom).app _ x) := by
  have key := h.eq_of_eq (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) σ
    (τ := ComposableArrows.mk₀ σ.right) (ComposableArrows.ext₀ rfl) σ.hom (𝟙 _)
    (Category.comp_id _).symm
    ((Category.id_comp (σ.map (𝟙 (Fin.last n)))).trans (σ.map_id _)).symm
  let L : K ⟶ Δ[0] ⊗ K := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  have hid : φ 0 (ComposableArrows.mk₀ σ.right) ≫ G.map (𝟙 σ.right) =
      φ 0 (ComposableArrows.mk₀ σ.right) :=
    (congrArg (fun t => φ 0 (ComposableArrows.mk₀ σ.right) ≫ t) (G.map_id σ.right)).trans
      (Category.comp_id _)
  have r : lift (SSet.const x) L ≫
      (F.obj σ.left ◁ (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ▷ K) ≫
        φ n σ) =
      lift (SSet.const ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 K) ≫
        (lift (SSet.const x) (𝟙 (Δ[n] ⊗ K)) ≫ φ n σ) := by
    refine (lift_const_whiskerLeft x L _ _).trans ((lift_const_lift x _ _).trans ?_)
    congr 1
  exact ((lift_const_whiskerRight x L (F.map σ.hom) (φ 0 (ComposableArrows.mk₀ σ.right))).trans
    ((congrArg (fun t => lift (SSet.const x) L ≫ (F.map σ.hom ▷ (Δ[0] ⊗ K) ≫ t)) hid.symm).trans
      ((congrArg (fun t => lift (SSet.const x) L ≫ t) key).trans r))).symm

/-- A coherent family between diagrams of discrete simplicial sets is determined by its values:
two coherent families with the same value at every element of the source are equal. -/
theorem CoherentFamily.ext_of_evalAt {P V : D ⥤ Type u} {K : SSet.{u}}
    {φ ψ : CoherentFamily (P ⋙ discrete) (V ⋙ discrete) K} (hφ : φ.IsCoherent)
    (hψ : ψ.IsCoherent)
    (h : ∀ (d : D) (p : P.obj d), φ.evalAt d p = ψ.evalAt d p) : φ = ψ := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  have e : ∀ χ : CoherentFamily (P ⋙ discrete) (V ⋙ discrete) K, χ.IsCoherent →
      lift (SSet.const (Y := discrete.obj (P.obj σ.left)) p) (𝟙 (Δ[n] ⊗ K)) ≫ χ n σ =
        snd Δ[n] K ≫ χ.evalAt σ.right (P.map σ.hom p) := by
    intro χ hχ
    refine (discrete_tensor_left_eq (C := Δ[n]) (K := K) (S := V.obj σ.right)
      (lift (SSet.const (Y := discrete.obj (P.obj σ.left)) p) (𝟙 (Δ[n] ⊗ K)) ≫ χ n σ)
      ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0))).trans ?_
    exact congrArg (fun t => snd Δ[n] K ≫ t) (hχ.lift_const_last σ p)
  rw [e φ hφ, e ψ hψ, h]

/-- There is at most one map from a simplicial set to the simplicial set of homotopy coherent
natural transformations from the boundary of the `k`-cell to a diagram of discrete simplicial
sets that has at most one element over each multi-index with `⦋0⦌` in one of the first `k`
places. -/
theorem coherentNat_cellBoundary_hom_ext {N k : ℕ}
    {V : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hV : ∀ (S : Fin N → SimplexCategory) (i : Fin N), (i : ℕ) < k → S i = ⦋0⦌ →
      Subsingleton (V.obj (op S)))
    {K : SSet.{u}} (φ ψ : K ⟶ coherentNat (representableBoundary.{u} (cellIndex N k)) (V ⋙
        discrete)) : φ = ψ := by
  ext Δ x
  refine Subtype.ext ?_
  refine CoherentFamily.ext_of_evalAt (P :=
      (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor)
    (φ.app Δ x).2 (ψ.app Δ x).2 fun d p => ?_
  obtain ⟨f, S, g, e, hlt, hf⟩ := p
  obtain ⟨i, -, hSi⟩ := Finset.exists_lt_of_sum_lt hlt
  have hi : (i : ℕ) < k := by
    by_contra hn
    simp [cellIndex, hn] at hSi
  have hS : S i = ⦋0⦌ := SimplexCategory.ext (by simpa [cellIndex, hi] using hSi)
  let p' : (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor.obj (op S) :=
    ⟨ULift.up e, S, 𝟙 S, e, hlt, (Category.id_comp e).symm⟩
  have hp : (⟨f, S, g, e, hlt, hf⟩ : (representableBoundaryPresheaf.{u} (cellIndex N
      k)).toFunctor.obj d) =
      (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor.map g.op p' :=
    Subtype.ext (ULift.ext _ _ hf)
  have hsub : Subsingleton (V.obj (op S)) := hV S i hi hS
  have hev : ∀ χ : CoherentFamily (representableBoundary.{u} (cellIndex N k)) (V ⋙ discrete)
      (SSet.stdSimplex.obj Δ.unop), χ.IsCoherent →
      χ.evalAt d ((representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor.map g.op p') =
        χ.evalAt (op S) p' ≫ (V ⋙ discrete).map g.op :=
    fun χ hχ => hχ.evalAt_map g.op (hasConstantPaths_discrete _) p'
  rw [hp]
  refine (hev _ (φ.app Δ x).2).trans (Eq.trans ?_ (hev _ (ψ.app Δ x).2).symm)
  congr 1
  exact discrete_hom_ext fun t => Subsingleton.elim (α := V.obj (op S)) _ _

end HigherCat
