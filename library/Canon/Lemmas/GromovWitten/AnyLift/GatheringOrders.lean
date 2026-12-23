/-
Orders in one variable of sums over gatherings.
-/
import Canon.Lemmas.Combinatorics.GraphSum.GatheringAdd
import Canon.Lemmas.GromovWitten.AnyLift.Orders

/-!
# Orders of gatherings

If the functions of a multiset have at most the order of its cardinality, so have their split
product and the sum over the gatherings into vertices, and the leading terms are the split product
and the sum for the leading terms.

## Main results

* `GromovWitten.AnyLift.splitMul_mem_orderLE`, `GromovWitten.AnyLift.leading_splitMul`: products.
* `GromovWitten.AnyLift.gatheringSum_mem_orderLE`, `GromovWitten.AnyLift.leading_gatheringSum`: the
  sum over the gatherings.
* `GromovWitten.AnyLift.leading_splitMul_prod`: leading terms that are products over the elements.
-/

noncomputable section

open GraphSum SplitProduct

namespace GromovWitten.AnyLift

variable {F A : Type*} [CommRing F] {m n : ℤ} {f g : Multiset A → LaurentSeries (LaurentSeries F)}
  {M : Multiset A}

/-- The order of a split product. -/
theorem splitMul_mem_orderLE (hf : ∀ S ≤ M, f S ∈ orderLE (m + S.card))
    (hg : ∀ S ≤ M, g S ∈ orderLE (n + S.card)) : splitMul f g M ∈ orderLE (m + n + M.card) := by
  refine AddSubgroup.multiset_sum_mem _ _ fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
  obtain rfl := Multiset.mem_antidiagonal.1 hp
  have h := mul_mem_orderLE (hf _ (Multiset.le_add_right _ _)) (hg _ (Multiset.le_add_left _ _))
  rwa [Multiset.card_add, Nat.cast_add, add_add_add_comm]

/-- The leading term of a split product. -/
theorem leading_splitMul (hf : ∀ S ≤ M, f S ∈ orderLE (m + S.card))
    (hg : ∀ S ≤ M, g S ∈ orderLE (n + S.card)) :
    leading (m + n + M.card) (splitMul f g M) =
      splitMul (fun S => leading (m + S.card) (f S)) (fun S => leading (n + S.card) (g S)) M := by
  rw [splitMul, map_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
  obtain rfl := Multiset.mem_antidiagonal.1 hp
  have h := leading_mul (hf _ (Multiset.le_add_right _ _)) (hg _ (Multiset.le_add_left _ _))
  rwa [Function.comp_apply, Multiset.card_add, Nat.cast_add, add_add_add_comm]

/-- **Leading terms that are products** over the elements. -/
theorem leading_splitMul_prod {ι : Type*} {s : Finset ι} {t : ι → LaurentSeries F}
    {u : A → LaurentSeries F} {v : ι → A → LaurentSeries F}
    (hf : ∀ S ≤ M, f S ∈ orderLE S.card) (hu : ∀ S ≤ M, leading S.card (f S) = (S.map u).prod)
    (hg : ∀ S ≤ M, g S ∈ orderLE (n + S.card))
    (hv : ∀ S ≤ M, leading (n + S.card) (g S) = ∑ i ∈ s, t i * (S.map (v i)).prod) :
    splitMul f g M ∈ orderLE (n + M.card) ∧ leading (n + M.card) (splitMul f g M) =
      ∑ i ∈ s, t i * (M.map fun a => u a + v i a).prod := by
  have h1 := splitMul_mem_orderLE (m := 0) (by simpa using hf) hg
  have h2 := leading_splitMul (m := 0) (by simpa using hf) hg
  rw [zero_add] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  rw [splitMul_congr (f' := fun S => (S.map u).prod) (fun S hS => by rw [zero_add, hu S hS]) hv,
    splitMul_comm, splitMul_finsetSum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [splitMul_const_mul_left, splitMul_comm]
  exact congrArg _ Multiset.prod_map_add.symm

variable [Algebra ℚ F]

private theorem gatheringSum_order (h0 : f 0 = 0) (hf : ∀ S ≤ M, f S ∈ orderLE S.card) :
    gatheringSum f M ∈ orderLE M.card ∧ leading M.card (gatheringSum f M) =
      gatheringSum (fun S => leading S.card (f S)) M := by
  have h0' : leading (0 : Multiset A).card (f 0) = 0 := by rw [h0, map_zero]
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | _ k ih =>
    induction M using Multiset.induction_on with
    | empty =>
      subst hn
      simp only [gatheringSum_zero, Multiset.card_zero, Nat.cast_zero]
      have h1 : (1 : LaurentSeries (LaurentSeries F)) = Homfly.TorusKnot.laurentMap
        (HahnSeries.ofPowerSeries ℤ F) 1 := (map_one _).symm
      rw [h1]
      exact ⟨mem_orderLE_zero_iff.2 ⟨1, rfl⟩, by rw [leading_zero_laurentMap, map_one]⟩
    | cons a M _ =>
      have hk : M.card < k := by rw [← hn, Multiset.card_cons]; exact M.card.lt_succ_self
      have ha : ∀ S ≤ M, f (a ::ₘ S) ∈ orderLE (1 + S.card) := fun S hS => by
        have h := hf (a ::ₘ S) ((Multiset.cons_le_cons_iff a).2 hS)
        rwa [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm] at h
      have hr : ∀ S ≤ M, gatheringSum f S ∈ orderLE S.card ∧ leading S.card (gatheringSum f S) =
          gatheringSum (fun S => leading S.card (f S)) S := fun S hS =>
        ih S.card ((Multiset.card_le_card hS).trans_lt hk)
          (fun T hT => hf T (hT.trans (hS.trans (Multiset.le_cons_self M a)))) rfl
      have h1 := splitMul_mem_orderLE (n := 0) ha fun S hS => by simpa using (hr S hS).1
      have h2 := leading_splitMul (n := 0) ha fun S hS => by simpa using (hr S hS).1
      rw [add_zero, add_comm, ← Nat.cast_one, ← Nat.cast_add, ← Multiset.card_cons a M] at h1 h2
      rw [← hn, gatheringSum_cons h0, gatheringSum_cons h0', h2]
      refine ⟨h1, splitMul_congr (fun S _ => ?_) fun S hS => ?_⟩
      · rw [Multiset.card_cons, add_comm, Nat.cast_add, Nat.cast_one]
      · rw [zero_add, (hr S hS).2]

/-- The order of the sum over the gatherings. -/
theorem gatheringSum_mem_orderLE (h0 : f 0 = 0) (hf : ∀ S ≤ M, f S ∈ orderLE S.card) :
    gatheringSum f M ∈ orderLE M.card :=
  (gatheringSum_order h0 hf).1

/-- The leading term of the sum over the gatherings. -/
theorem leading_gatheringSum (h0 : f 0 = 0) (hf : ∀ S ≤ M, f S ∈ orderLE S.card) :
    leading M.card (gatheringSum f M) = gatheringSum (fun S => leading S.card (f S)) M :=
  (gatheringSum_order h0 hf).2

end GromovWitten.AnyLift
