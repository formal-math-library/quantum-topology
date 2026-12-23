/-
Trajectories which monopoles lose at the ends of a bordism.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Parity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses

/-!
# Lost trajectories

At the end of a family of dimension one the monopoles on a bordism lose a trajectory at one of the
ends.  The numbers of these pairs are given by the differentials of the ends.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.lossNumber`: the number of pairs of a monopole and
  a trajectory at an end.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.sum_lossNumber_inl`,
  `FurtherProofs.MonopoleKnot.Bordism.sum_lossNumber_inr`: the differentials of the ends.
-/

open scoped Manifold ContDiff
open Set Function Manifold
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

open Classical in
/-- The number of pairs of a monopole and a trajectory which is lost at the end `k`.  There are
`m x` monopoles with the limits `x`, and `n k s t` trajectories from `s` to `t`. -/
def SpincBundle.Ends.lossNumber {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)
    (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2)
    (n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℤ) (m : (∀ k, (N k).CriticalClass) → ℤ)
    (x : ∀ k, (N k).CriticalClass) (k : κ) : ℤ :=
  ∑ᶠ s, W.changeSign r d x k s * (if 0 < ε k then n k s (x k) else n k (x k) s) * m (update x k s)

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  (W : S.Cobordism (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum)

/-- The numbers of trajectories at the ends. -/
def trajectories (N : ∀ i, (Y i).FloerData) (N' : ∀ i, (Y' i).FloerData) :
    ∀ k, (slices N N' k).CriticalClass → (slices N N' k).CriticalClass → ℤ
  | .inl i => (N i).count
  | .inr i => (N' i).count

private theorem update_limits_inl {_ : DecidableEq (Fin m ⊕ Fin n)} (x : ∀ i, (N i).CriticalClass)
    (y : ∀ i, (N' i).CriticalClass) (i : Fin m) (s : (N i).CriticalClass) :
    update (limits x y) (.inl i) s = limits (update x i s) y := by
  funext k
  rcases k with j | j
  · by_cases hj : j = i
    · subst hj
      exact (update_self ..).trans (update_self j s x).symm
    · exact (update_of_ne (fun h => hj (Sum.inl.inj h)) _ _).trans (update_of_ne hj _ _).symm
  · exact update_of_ne (by simp) _ _

private theorem update_limits_inr {_ : DecidableEq (Fin m ⊕ Fin n)} (x : ∀ i, (N i).CriticalClass)
    (y : ∀ i, (N' i).CriticalClass) (i : Fin n) (s : (N' i).CriticalClass) :
    update (limits x y) (.inr i) s = limits x (update y i s) := by
  funext k
  rcases k with j | j
  · exact update_of_ne (by simp) _ _
  · by_cases hj : j = i
    · subst hj
      exact (update_self ..).trans (update_self j s y).symm
    · exact (update_of_ne (fun h => hj (Sum.inr.inj h)) _ _).trans (update_of_ne hj _ _).symm

/-- The sign of an order of the ends. -/
private theorem pow_sum_val {ι : Type*} (s : Finset ι) (d : ι → ZMod 2) :
    ((-1) ^ (∑ i ∈ s, d i).val : ℤ) = ∏ i ∈ s, paritySign (d i) := by
  have h (a b : ZMod 2) : ((-1) ^ (a + b).val : ℤ) = paritySign a * (-1) ^ b.val := by
    revert a b
    decide
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi h1 => rw [Finset.sum_insert hi, Finset.prod_insert hi, h, h1]

variable (x : ∀ i, (N i).CriticalClass) (y : ∀ i, (N' i).CriticalClass)

private theorem changeSign_inl {i : Fin m} {s : (N i).CriticalClass}
    (hs : (N i).parity (x i) = (N i).parity s + 1) :
    W.changeSign (Sum.elim Fin.val Fin.val) degree (limits x y) (.inl i) s =
      ∏ j ∈ Finset.Iio i, paritySign ((N j).parity (x j)) := by
  have h : degree (.inl i) (limits x y (.inl i)) + degree (N' := N') (.inl i) s = 1 := by
    change (N i).parity (x i) + (N i).parity s = 1
    rw [hs, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  unfold SpincBundle.Ends.changeSign
  rw [h, one_mul, ← pow_sum_val, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  norm_num [finsum_eq_if, ← Finset.filter_gt_eq_Iio, Finset.sum_filter]
  rfl

private theorem changeSign_inr {i : Fin n} {s : (N' i).CriticalClass}
    (hs : (N' i).parity s = (N' i).parity (y i) + 1) :
    W.changeSign (Sum.elim Fin.val Fin.val) degree (limits x y) (.inr i) s =
      ∏ j ∈ Finset.Iio i, paritySign ((N' j).parity (y j)) := by
  have h : degree (.inr i) (limits x y (.inr i)) + degree (N := N) (.inr i) s = 1 := by
    change (N' i).parity (y i) + (N' i).parity s = 1
    rw [hs, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  unfold SpincBundle.Ends.changeSign
  rw [h, one_mul, ← pow_sum_val, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  norm_num [finsum_eq_if, ← Finset.filter_gt_eq_Iio, Finset.sum_filter]
  rfl

variable (c : (∀ k, (slices N N' k).CriticalClass) → ℤ)

/-- **Lost trajectories at the incoming ends.** -/
theorem sum_lossNumber_inl : ∑ i, W.lossNumber (Sum.elim Fin.val Fin.val) degree
    (trajectories N N') c (limits x y) (.inl i) =
      (mapOfMatrix (fun x y => c (limits x y)) ∘ₗ boundary N) (Finsupp.single x 1) y := by
  classical
  have (i : Fin m) := (N i).isRegular.finite_criticalClass
  have (i : Fin n) := (N' i).isRegular.finite_criticalClass
  have := Fintype.ofFinite (∀ i, (N i).CriticalClass)
  have (i : Fin m) := Fintype.ofFinite (N i).CriticalClass
  have h0 (z) : boundary N (Finsupp.single x 1) z = familyCount (fun i => (N i).parity)
      (fun i => (N i).count) x z := (mapOfMatrix_single_apply _ _ _ _).trans (one_mul _)
  rw [LinearMap.comp_apply, mapOfMatrix_apply]
  simp only [h0, familyCount, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (finsum_eq_sum_of_fintype (α := (N i).CriticalClass) _).trans ?_
  refine Fintype.sum_of_injective (fun s => update x i s) (update_injective x i) _ _
    (fun z hz => ?_) fun s => ?_
  · rw [if_neg fun h => hz ⟨_, h⟩, zero_mul]
  · have h1 : ¬0 < (Sum.elim (fun _ => -1) fun _ => 1 : Fin m ⊕ Fin n → ℝ) (.inl i) := by norm_num
    rw [if_neg h1, update_limits_inl, if_pos (by simp)]
    by_cases h2 : (N i).count (x i) s = 0
    · simp [trajectories, limits, h2]
    · rw [changeSign_inl W x y (FramedSlice.FloerData.parity_of_count_ne_zero h2)]
      simp [trajectories, limits]

/-- **Lost trajectories at the outgoing ends.** -/
theorem sum_lossNumber_inr : ∑ i, W.lossNumber (Sum.elim Fin.val Fin.val) degree
    (trajectories N N') c (limits x y) (.inr i) =
      (boundary N' ∘ₗ mapOfMatrix fun x y => c (limits x y)) (Finsupp.single x 1) y := by
  classical
  have (i : Fin n) := (N' i).isRegular.finite_criticalClass
  have := Fintype.ofFinite (∀ i, (N' i).CriticalClass)
  have (i : Fin n) := Fintype.ofFinite (N' i).CriticalClass
  rw [LinearMap.comp_apply, boundary, mapOfMatrix_apply]
  simp only [mapOfMatrix_single_apply, one_mul, familyCount, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (finsum_eq_sum_of_fintype (α := (N' i).CriticalClass) _).trans ?_
  refine Fintype.sum_of_injective (fun s => update y i s) (update_injective y i) _ _
    (fun z hz => ?_) fun s => ?_
  · exact mul_eq_zero_of_right _ (if_neg fun h => hz ⟨z i,
      (congrArg (update · i (z i)) h).symm.trans (by rw [update_idem, update_eq_self])⟩)
  · have h1 : 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Fin m ⊕ Fin n → ℝ) (.inr i) := by norm_num
    rw [if_pos h1, update_limits_inr, if_pos (by simp)]
    have h3 : ∏ j ∈ Finset.Iio i, paritySign ((N' j).parity (update y i s j)) =
        (∏ j ∈ Finset.Iio i, paritySign ((N' j).parity (y j)) : ℤ) :=
      Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_Iio.1 hj).ne]
    rw [h3, update_self, mul_comm]
    by_cases h2 : (N' i).count s (y i) = 0
    · simp [trajectories, limits, h2]
    · rw [changeSign_inr W x y (FramedSlice.FloerData.parity_of_count_ne_zero h2)]
      rfl

end Bordism

end FurtherProofs.MonopoleKnot
