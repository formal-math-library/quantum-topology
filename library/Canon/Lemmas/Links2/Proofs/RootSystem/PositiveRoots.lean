/-
Lists of positive roots and the positive roots of a Cartan datum.
-/
import Canon.Lemmas.LieAlgebra.Classification.ExceptionalE8
import Canon.RootSystem.Basic

/-!
# Lists of positive roots

The proofs write down the positive roots of type `E₈` as a list of 120 integer vectors, the
coefficients on the simple roots, and check conditions that characterise such a list.  Officially
the positive roots of a Cartan datum are the conjugates of the simple roots under the Weyl group
with nonnegative coefficients.  The two agree, for `E₈` and for every list that passes the check.

The two conventions for the Cartan matrix are transposed to each other: the entry at `i`, `j` is the
pairing of the `i`-th simple root with the `j`-th coroot for the lists, and that of the `j`-th
simple root with the `i`-th coroot for Cartan data.

## Main results

* `Published2.Links.PositiveRoots.positiveRoots_eq_of_isPositiveRootList`: every certified list.
* `Published2.Links.PositiveRoots.positiveRoots_E₈`: type `E₈`.
-/

open CartanMatrix QuantumGroup

namespace Published2.Links.PositiveRoots

variable {n : ℕ} {C : CartanDatum (Fin n)}

/-- The pairing of an element of the root lattice with a simple coroot is the same for lists and
for Cartan data. -/
theorem toWeight_apply (β : Fin n → ℤ) (i : Fin n) :
    C.toWeight β i = corootPairing C.cartan.transpose i β := by
  simp [CartanDatum.toWeight, CartanDatum.simpleRoot, corootPairing, Finset.sum_apply]

/-- The simple reflections of the root lattice are the same for lists and for Cartan data. -/
theorem isSimpleReflection_iff {β γ : Fin n → ℤ} :
    C.IsSimpleReflection β γ ↔ ∃ i, γ = simpleReflection C.cartan.transpose i β := by
  refine exists_congr fun i => ?_
  rw [toWeight_apply]
  refine ⟨fun h => funext fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · rw [hj, h.1, simpleReflection, if_pos rfl]
    · rw [h.2 j hj, simpleReflection, if_neg hj]
  · rintro rfl
    exact ⟨if_pos rfl, fun j hj => if_neg hj⟩

/-- A simple reflection is an involution. -/
theorem simpleReflection_simpleReflection (i : Fin n) (β : Fin n → ℤ) :
    simpleReflection C.cartan.transpose i (simpleReflection C.cartan.transpose i β) = β := by
  have h : corootPairing C.cartan.transpose i (simpleReflection C.cartan.transpose i β) =
      -corootPairing C.cartan.transpose i β := by
    have hsub (z : ℤ) : corootPairing C.cartan.transpose i (β - z • Pi.single i 1) =
        corootPairing C.cartan.transpose i β - z * 2 := by
      simp [corootPairing, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, C.cartan_diag]
    rw [simpleReflection_eq, hsub]
    ring
  rw [simpleReflection_eq _ _ (simpleReflection _ _ _), h, simpleReflection_eq]
  simp

/-- A list of integer vectors that passes the check for the Cartan matrix of a Cartan datum consists
of the positive roots of the datum. -/
theorem positiveRoots_eq_of_isPositiveRootList {R : List (Fin n → ℤ)}
    (hR : IsPositiveRootList C.cartan.transpose R) : C.positiveRoots = {β | β ∈ R} := by
  have hroot {β : Fin n → ℤ} (hβ : β ∈ C.roots) : β ∈ R ∨ -β ∈ R := by
    obtain ⟨α, ⟨i, hi, hα⟩, h⟩ := hβ
    induction h with
    | refl =>
      refine Or.inl (?_ : α ∈ R)
      rw [show α = Pi.single i 1 from funext fun j => by
        by_cases hj : j = i
        · rw [hj, hi, Pi.single_eq_same]
        · rw [hα j hj, Pi.single_eq_of_ne hj]]
      exact hR.single_mem i
    | tail _ h ih =>
      obtain ⟨j, rfl⟩ := isSimpleReflection_iff.1 h
      exact hR.simpleReflection_mem ih j
  have hzero : (0 : Fin n → ℤ) ∉ R := fun h => by
    obtain ⟨j, hj⟩ | ⟨j, hj, -⟩ := hR.lower 0 h
    · simpa using congrFun hj j
    · simp [corootPairing] at hj
  refine Set.ext fun β => ⟨fun ⟨hβ, h0⟩ => (hroot hβ).resolve_right fun h => hzero ?_, fun hβ =>
    ⟨?_, hR.nonneg β hβ⟩⟩
  · rwa [show β = 0 from le_antisymm (neg_nonneg.1 (hR.nonneg _ h)) h0, neg_zero] at h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ∑ i, β i ≤ k := ⟨_, Int.self_le_toNat _⟩
    induction k generalizing β with
    | zero =>
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hR.nonneg β hβ i).1
        (le_antisymm hk (Finset.sum_nonneg fun i _ => hR.nonneg β hβ i))
      exact absurd (show β = 0 from funext fun i => h0 i (Finset.mem_univ i)) fun h =>
        hzero (h ▸ hβ)
    | succ k ih =>
      obtain ⟨j, rfl⟩ | ⟨j, hj, hm⟩ := hR.lower β hβ
      · exact ⟨_, ⟨j, Pi.single_eq_same j _, fun i hi => Pi.single_eq_of_ne hi _⟩, .refl⟩
      · obtain ⟨α, hα, h⟩ := ih _ hm (by
          rw [sum_simpleReflection]
          push_cast at hk
          omega)
        exact ⟨α, hα, h.tail
          (isSimpleReflection_iff.2 ⟨j, (simpleReflection_simpleReflection j β).symm⟩)⟩

/-- **The positive roots of type `E₈`.**  For every Cartan datum with the Cartan matrix of type `E₈`
the positive roots are the members of the list of the proofs. -/
theorem positiveRoots_E₈ {C : CartanDatum (Fin 8)} (h : C.cartan = CartanMatrix.E₈) :
    C.positiveRoots = {β | β ∈ positiveRootsE₈} := by
  refine positiveRoots_eq_of_isPositiveRootList ?_
  rw [h, show CartanMatrix.E₈.transpose = CartanMatrix.E₈ by decide]
  exact isPositiveRootList_E₈

end Published2.Links.PositiveRoots
