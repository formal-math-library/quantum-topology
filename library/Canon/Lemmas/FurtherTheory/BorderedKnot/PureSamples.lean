/-
Samples of pure elements of slice algebras.
-/
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.OperationsBridge

/-!
# Samples of pure elements

When every interval of a slice is occupied, no monomial vanishes, and products of exterior
generators are not closed.  When one of two intervals is occupied, a pure element leads from it to
the other.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `FurtherTheory.exteriorProduct`: the product of given exterior generators.

## Main results

* `FurtherTheory.differential_exteriorProduct_ne_zero`: its differential is not zero.
* `FurtherTheory.exists_shift`: a pure element between different states.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra SliceState

variable {m : ℕ} {S J : Finset ℕ}

/-- The state with every interval occupied. -/
def fullState (m : ℕ) : IdemState m (m + 1) :=
  ⟨Finset.range (m + 1), Finset.mem_powersetCard.2 ⟨subset_rfl, Finset.card_range _⟩⟩

/-- With every interval occupied no monomial vanishes. -/
theorem not_vanishes_fullState (W : ℕ → ℕ) : ¬ Vanishes m (fullState m).1 (fullState m).1 W := by
  rintro (h | ⟨i, j, hij, hj, hi, -⟩)
  · exact h (Close.refl _)
  · exact hi (by simp [fullState]; omega)

/-- The product of the exterior generators at the points `J`. -/
def exteriorProduct (J : Finset ℕ) (h : J ⊆ S ∩ Finset.Icc 1 m) : PureElement m (m + 1) S where
  left := fullState m
  right := fullState m
  weight _ := 0
  gens := J
  min_le t := by simp
  parity t := by simp
  support _ _ := rfl
  gens_subset := h
  not_vanishes := not_vanishes_fullState _

/-- Products of exterior generators are not closed. -/
theorem differential_exteriorProduct_ne_zero (h : J ⊆ S ∩ Finset.Icc 1 m) (hJ : J.Nonempty) :
    differential (basisElem (exteriorProduct J h)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hJ
  have hd : ∀ j ∈ J, ∃ q, PureElement.deriv j (exteriorProduct J h) = some q ∧ q.gens = J.erase j :=
    fun j hj => by
      have hW : PureElement.IsAllowed m S (fullState m).1 (fullState m).1
          (SlicePure.raise j fun _ => 0) (J.erase j) :=
        ⟨fun t => by simp, fun t => by simp only [SlicePure.raise]; split <;> simp,
          fun t ht => by
            have := Finset.mem_Icc.1 (Finset.mem_inter.1 (h hj)).2
            simp only [SlicePure.raise]
            rw [if_neg (by omega)],
          (Finset.erase_subset _ _).trans h, not_vanishes_fullState _⟩
      refine ⟨_, (if_pos hj).trans (dif_pos hW), rfl⟩
  obtain ⟨q, hq, hg⟩ := hd i hi
  intro e
  have h1 : coeff (differential (basisElem (exteriorProduct J h))) q = 1 := by
    rw [coeff_eq, differential_basisElem, map_sum, Finsupp.finsetSum_apply]
    refine (Finset.sum_eq_single i (fun j hj hne => ?_) fun h => absurd hi h).trans ?_
    · by_contra h0
      obtain ⟨q', hq', hg'⟩ := hd j hj
      have hqq := eq_some_of_coeff_ne_zero (o := PureElement.deriv j (exteriorProduct J h))
        (b := q) h0
      rw [hq', Option.some.injEq] at hqq
      have hJ : J.erase j = J.erase i := by rw [← hg', hqq, hg]
      exact absurd (hJ ▸ Finset.mem_erase.2 ⟨hne, hj⟩ : j ∈ J.erase j) (Finset.notMem_erase j J)
    · rw [hq]
      exact Finsupp.single_eq_same
  rw [e] at h1
  exact zero_ne_one h1

/-- A pure element leads from one of two intervals to the other. -/
theorem exists_shift : ∃ p : PureElement 1 1 ∅, p.left ≠ p.right := by
  have hz : ∀ (x : IdemState 1 1) (t : ℕ), 1 < t → countFrom x.1 t = 0 := fun x t ht =>
    countFrom_of_bound x.le ht
  have hne : (⟨{0}, by decide⟩ : IdemState 1 1) ≠ ⟨{1}, by decide⟩ := by decide
  let W : ℕ → ℕ := fun t => if t = 1 then 1 else 0
  refine ⟨⟨⟨{0}, by decide⟩, ⟨{1}, by decide⟩, W, ∅, fun t => ?_, fun t => ?_, fun t ht => ?_,
    by simp, ?_⟩, hne⟩
  · match t with
    | 0 => decide
    | 1 => decide
    | t + 2 => simp [W, hz ⟨{0}, by decide⟩ (t + 2) (by omega),
        hz ⟨{1}, by decide⟩ (t + 2) (by omega)]
  · match t with
    | 0 => decide
    | 1 => decide
    | t + 2 => simp [W, hz ⟨{0}, by decide⟩ (t + 2) (by omega),
        hz ⟨{1}, by decide⟩ (t + 2) (by omega)]
  · simp only [W]; split <;> omega
  · rintro (hc | ⟨i, j, hij, -, -, -, hW⟩)
    · refine hc fun a => ?_
      match a with
      | 0 => decide
      | 1 => decide
      | a + 2 => simp [hz ⟨{0}, by decide⟩ _ (show 1 < a + 2 by omega),
          hz ⟨{1}, by decide⟩ _ (show 1 < a + 2 by omega),
          hz ⟨{0}, by decide⟩ _ (show 1 < a + 2 + 1 by omega),
          hz ⟨{1}, by decide⟩ _ (show 1 < a + 2 + 1 by omega)]
    · have := (hW j hij le_rfl).2
      simp only [W] at this
      split at this <;> omega

end FurtherTheory
