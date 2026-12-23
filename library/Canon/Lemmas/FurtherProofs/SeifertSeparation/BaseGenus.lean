/-
The group of a Seifert fibration over a surface of positive genus has a quotient of order two.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators
import Mathlib.Data.ZMod.Basic

/-!
# The genus of the base of a Seifert fibred homology sphere

The group of a Seifert fibred manifold maps onto the group of its base surface.  So it has a
subgroup of index two when the genus of the base is positive.

## Main result

* `FurtherProofs.SeifertSeparation.genus_eq_zero`: the genus is zero if there is no non-trivial
  homomorphism to a group of order two.
-/

open NormalSurfaces.SeifertClass

namespace FurtherProofs.SeifertSeparation

variable {ε : Bool} {g r : ℕ}

/-- The map to the group of order two that is non-trivial on the generators of the first handle, or
of the first crosscap. -/
def genusFun (ε : Bool) (g r : ℕ) : Option (Gen ε g r) → Multiplicative (ZMod 2)
  | none => 1
  | some (Sum.inl _) => 1
  | some (Sum.inr (j, _)) => if (j : ℕ) = 0 then Multiplicative.ofAdd 1 else 1

/-- The map kills the relator of the surface. -/
theorem lift_genusFun_surfaceWord :
    FreeGroup.lift (genusFun ε g r) (liftWord (surfaceWord ε g r)) = 1 := by
  cases ε <;> rw [surfaceWord, map_list_prod, map_list_prod, List.map_map, List.map_map] <;>
    refine List.prod_eq_one fun x hx => ?_ <;>
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  · simp only [liftWord, Function.comp_apply, map_pow, FreeGroup.map.of, FreeGroup.lift_apply_of]
    exact (by decide : ∀ y : ZMod 2, 2 • y = 0) _
  · simp only [liftWord, Function.comp_apply, map_mul, map_inv, FreeGroup.map.of,
      FreeGroup.lift_apply_of]
    rw [mul_comm (genusFun true g r (some (Sum.inr (j, false)))), mul_inv_cancel_right,
      mul_inv_cancel]

/-- The map kills the relators of the group of a Seifert fibred manifold. -/
theorem lift_genusFun_eq_one {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}
    {W : FreeGroup (Option (Gen ε g r))} (h : W ∈ seifertRels ε g α β b) :
    FreeGroup.lift (genusFun ε g r) W = 1 := by
  have hf : FreeGroup.lift (genusFun ε g r) fibreGen = 1 := by
    rw [fibreGen, FreeGroup.lift_apply_of]
    rfl
  have hc : ∀ i, FreeGroup.lift (genusFun ε g r) (liftWord (FreeGroup.of (cone i))) = 1 :=
    fun i => by
      rw [liftWord, FreeGroup.map.of, FreeGroup.lift_apply_of]
      rfl
  rcases h with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
  · simp only [map_mul, map_inv, map_zpow, hf, one_zpow, mul_one, mul_inv_cancel]
  · rw [map_mul, map_zpow, hf, one_zpow, mul_one, baseWord, map_mul, map_mul,
      lift_genusFun_surfaceWord, mul_one, map_list_prod, map_list_prod, List.map_map, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hc i
  · rw [map_mul, map_zpow, hf, one_zpow, mul_one, coneWord, map_pow, map_pow, hc, one_pow]

/-- **The genus of the base is zero** if the group of the Seifert fibred manifold has no non-trivial
homomorphism to a group of order two. -/
theorem genus_eq_zero {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}
    (h : ∀ f : SeifertGroup ε g α β b →* Multiplicative (ZMod 2), f = 1) : g = 0 := by
  by_contra hg
  let f : SeifertGroup ε g α β b →* Multiplicative (ZMod 2) :=
    PresentedGroup.toGroup (f := genusFun ε g r) fun _ hW => lift_genusFun_eq_one hW
  obtain ⟨x⟩ : Nonempty (cond ε Bool Unit) := by cases ε; exacts [⟨()⟩, ⟨false⟩]
  have h1 := DFunLike.congr_fun (h f)
    (PresentedGroup.of (some (Sum.inr (⟨0, Nat.pos_of_ne_zero hg⟩, x))))
  rw [PresentedGroup.toGroup.of] at h1
  exact absurd h1 (by simp [genusFun])

end FurtherProofs.SeifertSeparation
