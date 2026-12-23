/-
The characters of a surface group and their cup product.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface

/-!
# The characters of a surface group

A character of the surface group has arbitrary values at the generators.  The cup product of two
characters is a sum over the handles.

## Main results

* `FurtherTheory.Faithful.exists_relatorCharacter`: the characters.
* `FurtherTheory.Faithful.sum_character_cross`: the cup product of two characters.
-/

open FlatConnection LowDimensionalTopology.TwistedHodge Goldman
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g : ℕ}

/-- Characters have the value one at the products of commutators. -/
theorem character_commutatorPrefix {A : Type*} [CommGroup A]
    (u : FreeGroup (Fin g × Fin 2) →* A) (n : ℕ) :
    u (commutatorPrefix handleA handleB n) = 1 := by
  rw [commutatorPrefix, map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hy)
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- A character of the surface group with given values at the generators. -/
theorem exists_relatorCharacter {A : Type*} [CommGroup A] (f : Fin g × Fin 2 → A) :
    ∃ α : RelatorGroup g →* A, ∀ x, α (PresentedGroup.of x) = f x :=
  ⟨PresentedGroup.toGroup (f := f) (by
    rintro r rfl
    rw [← handleWord_self, mk_handleWord le_rfl, character_commutatorPrefix]), fun x => by simp⟩

/-- **The cup product of two characters** on the relator, with arbitrary constants. -/
theorem sum_character_cross (u v : FreeGroup (Fin g × Fin 2) →* Multiplicative ℝ) (p q : ℝ) :
    ∑ l ∈ Finset.range (surfaceWord g).length,
      ((p + (u (FreeGroup.mk ((surfaceWord g).take l))).toAdd) *
          (q + (v (FreeGroup.mk ((surfaceWord g).take (l + 1)))).toAdd) -
        (p + (u (FreeGroup.mk ((surfaceWord g).take (l + 1)))).toAdd) *
          (q + (v (FreeGroup.mk ((surfaceWord g).take l))).toAdd)) =
      2 * ∑ i, ((u (handleA i)).toAdd * (v (handleB i)).toAdd -
        (u (handleB i)).toAdd * (v (handleA i)).toAdd) := by
  have h := prefixSum_surfaceWord (g := g) fun x y =>
    (p + (u x).toAdd) * (v y).toAdd - (u y).toAdd * (q + (v x).toAdd)
  rw [handleSum, ← Finset.sum_add_distrib] at h
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_)
    (h.trans (Finset.sum_congr rfl fun i _ => ?_))
  · simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
    ring
  · simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, character_commutatorPrefix, toAdd_one]
    ring

end FurtherTheory.Faithful
