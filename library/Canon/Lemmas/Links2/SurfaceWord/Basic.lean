/-
The surface word under substitutions of its letters.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# The surface word under substitutions

## Main results

* `Published2.Links.SurfaceWord.lift_relator`: the value of the surface word on given elements.
* `Published2.Links.SurfaceWord.prod_ofFn_eq`: a product of elements does not change when two
  adjacent factors are replaced by two others with the same product.
-/

open commutatorElement

namespace Published2.Links.SurfaceWord

variable {G : Type*} [Group G]

/-- The value of the surface word on the elements `A k`, `B k` of a group. -/
theorem lift_relator {g : ℕ} (A B : Fin g → G) :
    FreeGroup.lift (Sum.elim A B) (SurfaceGroup.relator g) =
      (List.ofFn fun k => ⁅A k, B k⁆).prod := by
  rw [SurfaceGroup.relator, map_list_prod, List.map_ofFn]
  congr 2
  funext k
  simp [map_commutatorElement]

/-- A product of elements does not change when two adjacent factors are replaced by two others with
the same product. -/
theorem prod_ofFn_eq {n : ℕ} {i : Fin n} {f f' : Fin (n + 1) → G}
    (h : f i.castSucc * f i.succ = f' i.castSucc * f' i.succ)
    (h' : ∀ k, k ≠ i.castSucc → k ≠ i.succ → f k = f' k) :
    (List.ofFn f).prod = (List.ofFn f').prod := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ (f := f), List.ofFn_succ (f := f'), List.prod_cons, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, List.ofFn_succ (f := fun k => f' k.succ),
        List.prod_cons, ← mul_assoc]
      refine congrArg₂ _ h (congrArg _ (congrArg _ (funext fun k => h' _ (Fin.succ_ne_zero _) ?_)))
      exact fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h)
    | succ i =>
      rw [h' 0 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        ih (i := i) (f := fun k => f k.succ) (f' := fun k => f' k.succ) h fun k hk hk' => h' _
          (fun h => hk (Fin.succ_injective _ h)) fun h => hk' (Fin.succ_injective _ h)]

end Published2.Links.SurfaceWord
