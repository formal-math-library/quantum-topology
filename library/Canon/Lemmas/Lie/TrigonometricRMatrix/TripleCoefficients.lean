import Canon.Algebra.Lie.BelavinDrinfeld.Triple
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators

/-!
# Coefficients moved along a triple

A triple moves coefficients supported on the first set of labels to the second one. Only boundedly
many such steps can follow one another.

## Main definitions

* `LieAlgebra.BelavinDrinfeldTriple.pushCoeff`, `pullCoeff`: the two moves.

## Main results

* `LieAlgebra.BelavinDrinfeldTriple.exists_push_bound`: the bound on the number of steps.
-/

noncomputable section

namespace LieAlgebra.BelavinDrinfeldTriple

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Φ : LinearMap.BilinForm K V} {α : ι → V} (T : BelavinDrinfeldTriple Φ α)

open Classical in
/-- The coefficients on the second set of labels of coefficients on the first. -/
def pushCoeff (c : ι → ℤ) (o : ι) : ℤ :=
  if h : o ∈ T.target then c (T.map.symm ⟨o, h⟩) else 0

open Classical in
/-- The coefficients on the first set of labels of coefficients on the second. -/
def pullCoeff (c : ι → ℤ) (o : ι) : ℤ :=
  if h : o ∈ T.source then c (T.map ⟨o, h⟩) else 0

theorem pushCoeff_map (c : ι → ℤ) (γ : T.source) : T.pushCoeff c (T.map γ) = c γ := by
  simp [pushCoeff]

theorem pushCoeff_of_notMem (c : ι → ℤ) {o : ι} (h : o ∉ T.target) : T.pushCoeff c o = 0 :=
  dif_neg h

theorem pullCoeff_coe (c : ι → ℤ) (γ : T.source) : T.pullCoeff c γ = c (T.map γ) := by
  simp [pullCoeff]

theorem pullCoeff_of_notMem (c : ι → ℤ) {o : ι} (h : o ∉ T.source) : T.pullCoeff c o = 0 :=
  dif_neg h

theorem pushCoeff_pullCoeff {c : ι → ℤ} (hc : ∀ o ∉ T.target, c o = 0) :
    T.pushCoeff (T.pullCoeff c) = c := by
  funext o
  by_cases h : o ∈ T.target
  · simp [pushCoeff, h, pullCoeff]
  · rw [T.pushCoeff_of_notMem _ h, hc o h]

theorem pullCoeff_pushCoeff {c : ι → ℤ} (hc : ∀ o ∉ T.source, c o = 0) :
    T.pullCoeff (T.pushCoeff c) = c := by
  funext o
  by_cases h : o ∈ T.source
  · simp [pullCoeff, h, pushCoeff]
  · rw [T.pullCoeff_of_notMem _ h, hc o h]

theorem pushCoeff_add (c d : ι → ℤ) :
    T.pushCoeff (c + d) = T.pushCoeff c + T.pushCoeff d := by
  funext o
  by_cases h : o ∈ T.target <;> simp [pushCoeff, h]

theorem pushCoeff_neg (c : ι → ℤ) : T.pushCoeff (-c) = -T.pushCoeff c := by
  funext o
  by_cases h : o ∈ T.target <;> simp [pushCoeff, h]

variable [Fintype ι] {M : Type*} [AddCommGroup M]

/-- Sums against moved coefficients. -/
theorem sum_pushCoeff (c : ι → ℤ) (f : ι → M) :
    ∑ o, T.pushCoeff c o • f o = ∑ γ : T.source, c γ • f (T.map γ) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ T.target) (fun o _ ho ↦ by
    rw [T.pushCoeff_of_notMem c ho, zero_smul]), ← Finset.sum_coe_sort,
    ← Equiv.sum_comp T.map]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [T.pushCoeff_map]

/-- Sums against coefficients on the first set. -/
theorem sum_source {c : ι → ℤ} (hc : ∀ o ∉ T.source, c o = 0) (f : ι → M) :
    ∑ o, c o • f o = ∑ γ : T.source, c γ • f γ := by
  rw [← Finset.sum_subset (Finset.subset_univ T.source) (fun o _ ho ↦ by
    rw [hc o ho, zero_smul]), ← Finset.sum_coe_sort]

theorem sum_pushCoeff_eq {c : ι → ℤ} (hc : ∀ o ∉ T.source, c o = 0) :
    ∑ o, T.pushCoeff c o = ∑ o, c o := by
  simpa using (T.sum_pushCoeff c fun _ ↦ (1 : ℤ)).trans (T.sum_source hc fun _ ↦ (1 : ℤ)).symm

theorem sum_pullCoeff_eq {c : ι → ℤ} (hc : ∀ o ∉ T.target, c o = 0) :
    ∑ o, T.pullCoeff c o = ∑ o, c o := by
  rw [← T.sum_pushCoeff_eq (fun o ho ↦ T.pullCoeff_of_notMem c ho), T.pushCoeff_pullCoeff hc]

omit [Fintype ι] in
theorem exists_orbit_of_pushCoeff {k : ℕ} {c : ι → ℤ} {o : ι}
    (hs : ∀ i < k, ∀ p ∉ T.source, (T.pushCoeff^[i] c) p = 0) (ho : (T.pushCoeff^[k] c) o ≠ 0) :
    ∃ f : ℕ → ι, f k = o ∧
      ∀ i < k, ∃ hi : f i ∈ T.source, (T.map ⟨f i, hi⟩ : ι) = f (i + 1) := by
  induction k generalizing o with
  | zero => exact ⟨fun _ ↦ o, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at ho
    by_cases ht : o ∈ T.target
    swap
    · exact absurd (T.pushCoeff_of_notMem _ ht) ho
    obtain ⟨γ, hγ⟩ := T.map.surjective ⟨o, ht⟩
    obtain rfl : (T.map γ : ι) = o := congrArg Subtype.val hγ
    rw [T.pushCoeff_map] at ho
    obtain ⟨f, hf, hch⟩ := ih (fun i hi ↦ hs i (hi.trans (Nat.lt_succ_self k))) ho
    refine ⟨fun i ↦ if i ≤ k then f i else T.map γ, by simp, fun i hi ↦ ?_⟩
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with h1 | rfl
    · simp only [h1.le, Nat.succ_le_of_lt h1, if_true]
      exact hch i h1
    · simp only [le_refl, Nat.not_succ_le_self, if_true, if_false, hf]
      exact ⟨γ.2, trivial⟩

omit [Fintype ι] in
/-- Coefficients that can be moved long enough are zero at the end. -/
theorem exists_push_bound : ∃ M : ℕ, ∀ c : ι → ℤ,
    (∀ i < M, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0) → T.pushCoeff^[M] c = 0 := by
  classical
  choose len ch hch0 hstep hout using T.nilpotent
  refine ⟨Finset.univ.sup len + 2, fun c hc ↦ ?_⟩
  funext o
  by_contra ho
  obtain ⟨f, -, hf⟩ := T.exists_orbit_of_pushCoeff hc ho
  obtain ⟨h0, -⟩ := hf 0 (by omega)
  set γ : T.source := ⟨f 0, h0⟩
  have hlen : len γ ≤ Finset.univ.sup len := Finset.le_sup (Finset.mem_univ γ)
  have key : ∀ i (hi : i < len γ + 1), (ch γ ⟨i, hi⟩ : ι) = f i := by
    intro i
    induction i with
    | zero => intro hi; exact congrArg Subtype.val (hch0 γ)
    | succ i ih =>
      intro hi
      obtain ⟨hfi, hnext⟩ := hf i (by omega)
      have h1 := hstep γ ⟨i, by omega⟩
      rw [show (⟨i + 1, hi⟩ : Fin (len γ + 1)) = (⟨i, by omega⟩ : Fin (len γ)).succ from rfl,
        ← h1, ← hnext]
      exact congrArg (fun j ↦ (T.map j : ι)) (Subtype.ext (ih (by omega)))
  obtain ⟨hl, hnext⟩ := hf (len γ) (by omega)
  obtain ⟨hl', -⟩ := hf (len γ + 1) (by omega)
  refine hout γ ?_
  rw [show ch γ (Fin.last (len γ)) = ⟨f (len γ), hl⟩ from
    Subtype.ext (key (len γ) (Nat.lt_succ_self _)), hnext]
  exact hl'

end LieAlgebra.BelavinDrinfeldTriple

end
