import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# Multiplying the last entry of a family

An object of the action of a monoid on itself from the left over `[n]` is a family of `n + 1`
elements, with the last one marked.  Multiplying the marked element from the right is natural in
the base.

## Main definitions and results

* `FurtherTheory.IntegralTransform.mulLast`: multiply the last entry of a family from the right.
* `FurtherTheory.IntegralTransform.barMap_mulLast`: this is natural in the base.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open MonoidalClosed

open InfinityCat InfinityCat.MonoidNerve

namespace FurtherTheory.IntegralTransform

/-- The value of a map into the edges at a vertex, as a map out of `Δ[1]`. -/
theorem uncurry_app_vertex {K X : SSet.{u}} (f : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (k : K _⦋0⦌) (a : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (uncurry f).app _ (a, k) = (SSet.yonedaEquiv.symm (ihomEdge (f.app _ k))).app _ a := by
  rw [ihomEdge_app, Equiv.symm_apply_apply, NatTrans.comp_app_apply]
  refine congrArg ((uncurry f).app _) (Prod.ext rfl ?_)
  exact (InfinityCat.const_app_vertex k a).symm

/-- A constant family, as a vertex of the maps. -/
theorem curry_fst_comp {L L' T : SSet.{u}} (F : L ⟶ L') :
    curry (fst L T ≫ F) = SSet.const (homVertexEquiv L L' F) := by
  ext m t
  apply Functor.functorHom_ext
  intro Y g
  rfl

variable {M : Type u} [Monoid M]

/-- Ordered products of equal entries are equal. -/
theorem segProd_congr {n : ℕ} {x y : Fin n → M} {a b : ℕ}
    (h : ∀ i : Fin n, a ≤ (i : ℕ) → (i : ℕ) < b → x i = y i) :
    segProd x a b = segProd y a b := by
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  have := List.mem_range'_1.1 hi
  by_cases h' : i < n
  · simp only [dif_pos h']
    exact h ⟨i, h'⟩ this.1 (show i < b by omega)
  · simp only [dif_neg h']

/-- Multiply the last entry of a family from the right by `k`. -/
def mulLast {n : ℕ} (k : M) (z : Fin (n + 1) → M) : Fin (n + 1) → M :=
  fun i => if (i : ℕ) = n then z i * k else z i

/-- Below the last entry nothing changes. -/
theorem segProd_mulLast_of_le {n : ℕ} (k : M) (z : Fin (n + 1) → M) {a b : ℕ} (hb : b ≤ n) :
    segProd (mulLast k z) a b = segProd z a b :=
  segProd_congr fun _ _ hi => if_neg (by omega)

/-- A product up to the last entry is multiplied by `k`. -/
theorem segProd_mulLast_last {n : ℕ} (k : M) (z : Fin (n + 1) → M) {a : ℕ} (ha : a ≤ n) :
    segProd (mulLast k z) a (n + 1) = segProd z a (n + 1) * k := by
  rw [← segProd_mul _ ha (Nat.le_succ n), ← segProd_mul z ha (Nat.le_succ n),
    segProd_mulLast_of_le k z le_rfl, segProd_succ _ n (Nat.lt_succ_self n),
    segProd_succ _ n (Nat.lt_succ_self n), mulLast, if_pos rfl, mul_assoc]

/-- Right multiplication of the marked element is natural in the base. -/
theorem barMap_mulLast {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (k : M)
    (z : Fin (n + 1) → M) :
    barMap (SimplexCategory.addTop.map φ).toOrderHom (mulLast k z) =
      mulLast k (barMap (SimplexCategory.addTop.map φ).toOrderHom z) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [mulLast, if_pos (Fin.val_last m)]
    change segProd _ _ _ = segProd _ _ _ * k
    rw [Fin.succ_last]
    erw [SimplexCategory.addTop_map_apply_last, SimplexCategory.addTop_map_apply_castSucc]
    exact segProd_mulLast_last k z (Nat.lt_succ_iff.1 (φ.toOrderHom (Fin.last m)).isLt)
  · rw [mulLast, if_neg (by simp [Fin.val_castSucc]; omega)]
    have ha := congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc φ i.castSucc)
    have hb := congrArg Fin.val
      ((congrArg (SimplexCategory.addTop.map φ).toOrderHom (Fin.castSucc_succ i).symm).trans
        (SimplexCategory.addTop_map_apply_castSucc φ i.succ))
    exact (congrArg₂ (segProd (mulLast k z)) ha hb).trans
      ((segProd_mulLast_of_le k z (Nat.lt_succ_iff.1 (φ.toOrderHom i.succ).isLt)).trans
        (congrArg₂ (segProd z) ha hb).symm)

end FurtherTheory.IntegralTransform
