import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Doubling

/-!
# The two copies partition a doubled tuple

Keeping either of two copies of a pointed finite set is inert and every point survives exactly
one of the two maps.  Over a vertex of the parameters the transports along them lie over these
maps in the fibre of the parameters.

## Main results

* `InfinityCat.PointwiseTensor.isInert_copy` and `existsUnique_copy_ne_none`.
* `InfinityCat.PointwiseTensor.doubleMap_app_pt` and `operationMap_app_pt`, over `tupleEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.PointwiseTensor

/-- Keeping a copy is inert. -/
theorem isInert_copy (j : Fin 2) (n : ℕ) :
    FinPtd.IsInert ((copy.{u} j).app (FinPtd.of n) : FinPtd.of (2 * n) ⟶ FinPtd.of n) := by
  intro (z : Fin n)
  refine ⟨finProdFinEquiv (j, z), ?_, fun (i : Fin (2 * n)) hi => ?_⟩
  · change (if (finProdFinEquiv.symm (finProdFinEquiv (j, z))).1 = j then
      some (finProdFinEquiv.symm (finProdFinEquiv (j, z))).2 else none) = some z
    rw [Equiv.symm_apply_apply, if_pos rfl]
  · change (if (finProdFinEquiv.symm i).1 = j then some (finProdFinEquiv.symm i).2 else none) =
      some z at hi
    by_cases hj : (finProdFinEquiv.symm i).1 = j
    · rw [if_pos hj, Option.some.injEq] at hi
      obtain rfl := hj
      obtain rfl := hi
      exact (finProdFinEquiv.apply_symm_apply i).symm
    · rw [if_neg hj] at hi
      exact absurd hi nofun

/-- Every point survives exactly one of the two maps. -/
theorem existsUnique_copy_ne_none (n : ℕ) (i : Fin (2 * n)) :
    ∃! c : ULift.{u} (Fin 2),
      ((copy.{u} c.down).app (FinPtd.of n) : FinPtd.of (2 * n) ⟶ FinPtd.of n) i ≠ none := by
  refine ⟨⟨(finProdFinEquiv.symm i).1⟩, ?_, fun c hc => ?_⟩
  · change (if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).1 then
      some (finProdFinEquiv.symm i).2 else none) ≠ none
    rw [if_pos rfl]
    exact nofun
  · change (if (finProdFinEquiv.symm i).1 = c.down then some (finProdFinEquiv.symm i).2
      else none) ≠ none at hc
    by_cases hj : (finProdFinEquiv.symm i).1 = c.down
    · exact ULift.ext _ _ hj.symm
    · rw [if_neg hj] at hc
      exact absurd rfl hc

/-- The map of tuples given by a natural map from two copies to one. -/
def tupleEdge (α : double.{u} ⟶ 𝟭 FinPtd.{u}) (n : ℕ) :
    SSet.Edge (NFin.pt.{u} (2 * n)) (NFin.pt n) :=
  nerve.edgeMk (α.app (FinPtd.of n) : FinPtd.of (2 * n) ⟶ FinPtd.of n)

variable {S : SSet.{u}} (s : S _⦋0⦌)

/-- Two copies of a tuple of `n` objects are a tuple of `2 * n`. -/
theorem doubleMap_app_pt (n : ℕ) :
    (doubleMap S).app _
        ((CartesianMonoidalCategory.lift (SSet.const s) (𝟙 NFin.{u})).app _ (NFin.pt n)) =
      (CartesianMonoidalCategory.lift (SSet.const s) (𝟙 NFin.{u})).app _ (NFin.pt (2 * n)) := by
  refine Prod.ext ?_ (ComposableArrows.ext₀ rfl)
  rfl

/-- Over a vertex of the parameters a transport is over the map of tuples. -/
theorem operationMap_app_pt (α : double.{u} ⟶ 𝟭 FinPtd.{u}) (n : ℕ) :
    SSet.yonedaEquiv (CartesianMonoidalCategory.lift
        (SSet.const ((CartesianMonoidalCategory.lift (SSet.const s) (𝟙 NFin.{u})).app _
          (NFin.pt n))) (𝟙 Δ[1]) ≫ operationMap (𝟙 (S ⊗ NFin.{u})) α) =
      (CartesianMonoidalCategory.lift (SSet.const s) (𝟙 NFin.{u})).app _
        (tupleEdge α n).edge := by
  have hb : (CartesianMonoidalCategory.lift (SSet.const s) (𝟙 NFin.{u})).app _ (NFin.pt n) =
      (s, NFin.pt n) :=
    Prod.ext (const_app_zero s (NFin.pt n)) rfl
  rw [hb]
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (const_app_one (A := NFin.{u}) s
      (tupleEdge α n).edge).symm
    exact congrArg Prod.fst (const_app_one (A := (Δ[1] : SSet.{u})) (K := S ⊗ NFin.{u})
      (s, NFin.pt n) (SSet.yonedaEquiv (𝟙 _)))
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.comp_id _

end InfinityCat.PointwiseTensor
