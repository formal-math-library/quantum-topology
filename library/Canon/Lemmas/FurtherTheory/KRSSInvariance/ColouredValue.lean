import Canon.Lemmas.FurtherTheory.KRSSInvariance.CableStabilisation
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.Stabilisation

/-!
# The value of a braid in a colour

The Poincaré polynomial of the reduced coloured homology of a word depends only on its braid and
does not change under a stabilisation inside the word when the closure is a knot.

## Main definitions

* `FurtherTheory.colouredValue K r w`: the Poincaré polynomial of a word.
* `FurtherTheory.braidValue K r β`: that of a braid.

## Main results

* `FurtherTheory.braidValue_stabilisation`.
-/

noncomputable section

namespace FurtherTheory

open Soergel KnotsQuivers Braid Braid.BraidGroup FoamCat

variable {n : ℕ}

/-- The Poincaré polynomial of the reduced homology of a word in the colour `r`, in the framing
zero gradings. -/
def colouredValue (K : (l : ℕ) → BimoduleComplex ℚ l) (r : ℕ)
    (w : List (Fin (n - 1) × Bool)) : AQTField :=
  ∑ᶠ x : ℤ × ℤ × ℤ,
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2) •
      colouredMonomial n (Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w)))) r
        x.1 x.2.1 x.2.2

/-- The permutation of the braid is one cycle: it closes to a knot. -/
def IsCyclicBraid (β : BraidGroup n) : Prop :=
  ∀ i j : Fin n, (toPerm n β).SameCycle i j

/-- Every braid is the class of a word. -/
theorem exists_mk_mk (β : BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), mk n (FreeGroup.mk w) = β := by
  obtain ⟨x, rfl⟩ := mk_surjective n β
  exact ⟨x.toWord, by rw [FreeGroup.mk_toWord]⟩

/-- The value of a word of the braid. -/
def braidValue (K : (l : ℕ) → BimoduleComplex ℚ l) (r : ℕ) (β : BraidGroup n) : AQTField :=
  colouredValue K r (exists_mk_mk β).choose

/-- The braid of a word is cyclic when the permutation of the strands of the word is one cycle. -/
theorem isCyclicBraid_mk_iff (w : List (Fin (n - 1) × Bool)) :
    IsCyclicBraid (mk n (FreeGroup.mk w)) ↔ ∀ i j : Fin n, (strandPerm w).SameCycle i j := by
  simp only [IsCyclicBraid, strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv]

/-- A conjugate of a cyclic braid is cyclic. -/
theorem IsCyclicBraid.conj {β : BraidGroup n} (h : IsCyclicBraid β) (g : BraidGroup n) :
    IsCyclicBraid (g * β * g⁻¹) := fun i j => by
  rw [map_mul, map_mul, map_inv]
  exact Equiv.Perm.sameCycle_conj.mpr (h _ _)

variable (K : (l : ℕ) → BimoduleComplex ℚ l) (r : ℕ)

/-- Words of the same braid have the same value. -/
theorem colouredValue_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : mk n (FreeGroup.mk w) = mk n (FreeGroup.mk w')) :
    colouredValue K r w = colouredValue K r w' :=
  finsum_congr fun x => by
    obtain ⟨e⟩ := reducedBlockHomology_equiv_of_mk_eq (r := r) K h x.1 x.2.1 x.2.2
    rw [e.finrank_eq, h]

/-- The value of the braid of a word is the value of the word. -/
theorem braidValue_mk (w : List (Fin (n - 1) × Bool)) :
    braidValue K r (mk n (FreeGroup.mk w)) = colouredValue K r w :=
  colouredValue_eq_of_mk_eq K r (exists_mk_mk _).choose_spec

variable {K r}

/-- **A stabilisation inside a word does not change the value.** -/
theorem braidValue_stabilisation (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r) {m : ℕ}
    (β γ : BraidGroup (m + 1)) (h : IsCyclicBraid (β * γ)) (e : Bool) :
    braidValue K r (inclSucc (m + 1) β *
        (if e then σNat (m + 2) m else (σNat (m + 2) m)⁻¹) * inclSucc (m + 1) γ) =
      braidValue K r (β * γ) := by
  obtain ⟨u, rfl⟩ := exists_mk_mk β
  obtain ⟨v, rfl⟩ := exists_mk_mk γ
  have hletter : (if e then σNat (m + 2) m else (σNat (m + 2) m)⁻¹) =
      mk (m + 2) (FreeGroup.mk [((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), e)]) := by
    rw [σNat_of_lt (show m < m + 2 - 1 by omega)]
    cases e <;> rfl
  rw [inclSucc_mk_mk, inclSucc_mk_mk, hletter, ← map_mul, ← map_mul, ← map_mul, FreeGroup.mul_mk,
    FreeGroup.mul_mk, FreeGroup.mul_mk, List.append_assoc, List.singleton_append]
  rw [← map_mul, FreeGroup.mul_mk, isCyclicBraid_mk_iff] at h
  refine (braidValue_mk K r _).trans (Eq.trans ?_ (braidValue_mk K r _).symm)
  have hexp : Multiplicative.toAdd (exponentSum (m + 1 + 1) (mk (m + 1 + 1) (FreeGroup.mk
      (addStrand u ++ ((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), e) :: addStrand v)))) =
      Multiplicative.toAdd (exponentSum (m + 1) (mk (m + 1) (FreeGroup.mk (u ++ v)))) +
        if e then 1 else -1 := by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    simp only [map_mul, toAdd_mul]
    rw [show mk (m + 1 + 1) (FreeGroup.mk (addStrand u)) =
        inclSucc (m + 1) (mk (m + 1) (FreeGroup.mk u)) from (inclSucc_mk_mk _ u).symm,
      show mk (m + 1 + 1) (FreeGroup.mk (addStrand v)) =
        inclSucc (m + 1) (mk (m + 1) (FreeGroup.mk v)) from (inclSucc_mk_mk _ v).symm,
      exponentSum_inclSucc, exponentSum_inclSucc]
    cases e
    · rw [show FreeGroup.mk [((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), false)] =
        (FreeGroup.of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)))⁻¹ from rfl, map_inv, map_inv,
        mk_of, exponentSum_σ]
      simp only [toAdd_inv, toAdd_ofAdd, Bool.false_eq_true, if_false]
      ring
    · rw [show FreeGroup.mk [((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), true)] =
        FreeGroup.of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)) from rfl, mk_of, exponentSum_σ]
      simp only [toAdd_ofAdd, if_true]
      ring
  refine (finsum_congr fun x => ?_).trans (finsum_comp_equiv
    (Equiv.addRight (stabilisationShift r e)))
  obtain ⟨E⟩ := reducedBlockHomology_middleStabilisation hK hr (n := m + 1) (Nat.succ_pos m) u v h
    e x.1 x.2.1 x.2.2
  exact congrArg₂ (· • ·) E.finrank_eq
    (((congrArg (fun y => colouredMonomial (m + 1 + 1) y r x.1 x.2.1 x.2.2) hexp)).trans
      (colouredMonomial_middleStabilisation (m + 1) _ r e x.1 x.2.1 x.2.2))

end FurtherTheory
