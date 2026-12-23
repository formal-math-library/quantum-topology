/-
Sums in complete filtered modules of series.
-/
import Canon.FieldTheory.WeissDescent.Completed

/-!
# Sums in a complete filtration

A family with finitely many members outside each step of a complete filtration has a sum.  When the
elements are series and the filtration is by the weights of the coefficients, the sum is taken
coefficient by coefficient.

* `FurtherNotions.PrefactorizationAlgebra.filteredSum_eq`: a limit of the finite sums is the sum.
* `FurtherNotions.PrefactorizationAlgebra.filteredSum_apply`: the coefficients of a sum.
-/

open Filter Topology TopologicalSpace

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

/-- An element that all large finite sums of a family approach is the sum of the family. -/
theorem filteredSum_eq {A : Type*} [AddCommGroup A] {N : ℕ → Set A}
    (hN : ∀ k, ∃ H : AddSubgroup A, (H : Set A) = N k) (hsep : ∀ a, (∀ k, a ∈ N k) → a = 0)
    {ι : Type*} {f : ι → A} {s : A}
    (h : ∀ k, ∃ t : Finset ι, ∀ t' ⊇ t, ∑ j ∈ t', f j - s ∈ N k) : filteredSum N f = s := by
  have hadd : ∀ {k a b}, a ∈ N k → b ∈ N k → a + b ∈ N k := fun {k a b} ha hb => by
    obtain ⟨H, hH⟩ := hN k
    rw [← hH] at ha hb ⊢
    exact H.add_mem ha hb
  have hneg : ∀ {k a}, a ∈ N k → -a ∈ N k := fun {k a} ha => by
    obtain ⟨H, hH⟩ := hN k
    rw [← hH] at ha ⊢
    exact H.neg_mem ha
  let : TopologicalSpace A := .generateFrom {W | ∃ k a, W = {b | b - a ∈ N k}}
  have : T2Space A := ⟨fun x y hxy => by
    obtain ⟨k, hk⟩ : ∃ k, x - y ∉ N k := by
      by_contra! hall
      exact hxy (sub_eq_zero.1 (hsep _ hall))
    refine ⟨{b | b - x ∈ N k}, {b | b - y ∈ N k}, isOpen_generateFrom_of_mem ⟨k, x, rfl⟩,
      isOpen_generateFrom_of_mem ⟨k, y, rfl⟩, ?_, ?_, ?_⟩
    · obtain ⟨H, hH⟩ := hN k
      simp [← hH]
    · obtain ⟨H, hH⟩ := hN k
      simp [← hH]
    · refine Set.disjoint_left.2 fun b hb hb' => hk ?_
      have := hadd hb' (hneg hb)
      rwa [show b - y + -(b - x) = x - y by abel] at this⟩
  refine HasSum.tsum_eq (show HasSum f s from ?_)
  refine tendsto_nhds_generateFrom_iff.2 ?_
  rintro _ ⟨k, a, rfl⟩ hs
  obtain ⟨t, ht⟩ := h k
  refine Filter.mem_of_superset (mem_atTop t) fun t' ht' => ?_
  have := hadd (ht t' ht') hs
  rwa [show ∑ j ∈ t', f j - s + (s - a) = ∑ j ∈ t', f j - a by abel] at this

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {α : Type u}
  {P : α → Type*} [∀ a, AddCommGroup (P a)] [Module R (∀ a, P a)]
  {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ a, P a}
  {wt : α → ℕ}

/-- **The coefficients of a sum.**  In a complete filtration by the weights of coefficients, a
family with finitely many members outside each step has the sum whose coefficients are the sums of
the coefficients. -/
theorem filteredSum_apply
    (hS : IsCompleteFiltration F fun k U p => {x | ∀ a, wt a < k → e U p x a = 0})
    {U : Opens X} {p : ℤ} {ι : Type*} {f : ι → (F.obj U).X p}
    (hf : ∀ k, {j | ¬ ∀ a, wt a < k → e U p (f j) a = 0}.Finite) (a : α) :
    e U p (filteredSum (fun k => {x | ∀ a, wt a < k → e U p x a = 0}) f) a =
      ∑ᶠ j, e U p (f j) a := by
  classical
  set N : ℕ → Set ((F.obj U).X p) := fun k => {x | ∀ a, wt a < k → e U p x a = 0} with hN
  have hsub : ∀ k, ∃ H : AddSubgroup ((F.obj U).X p), (H : Set _) = N k := fun k =>
    (hS.exists_submodule k U p).imp' Submodule.toAddSubgroup fun _ h => h
  have hmono : ∀ j k, j ≤ k → N k ⊆ N j := fun j k hjk x hx a ha => hx a (ha.trans_le hjk)
  have hsum : ∀ k (t : Finset ι), (∀ j ∈ t, f j ∈ N k) → ∑ j ∈ t, f j ∈ N k := fun k t ht => by
    obtain ⟨H, hH⟩ := hsub k
    rw [← hH] at ht ⊢
    exact H.sum_mem ht
  let T : ℕ → Finset ι := fun k => (hf k).toFinset
  have hT : ∀ {k j}, j ∈ T k ↔ f j ∉ N k := fun {k j} => (hf k).mem_toFinset
  have hdiff : ∀ k t, T k ⊆ t → ∑ j ∈ t, f j - ∑ j ∈ T k, f j ∈ N k := fun k t hkt => by
    rw [← Finset.sum_sdiff hkt, add_sub_cancel_right]
    exact hsum k _ fun j hj => by simpa [hT] using (Finset.mem_sdiff.1 hj).2
  obtain ⟨b, hb⟩ := hS.exists_limit U p (fun k => ∑ j ∈ T k, f j) fun k =>
    hdiff k _ fun j hj => hT.2 fun h => hT.1 hj (hmono k (k + 1) k.le_succ h)
  have hbs : filteredSum N f = b := filteredSum_eq hsub (hS.eq_zero U p) fun k =>
    ⟨T k, fun t ht => by
      obtain ⟨H, hH⟩ := hsub k
      have h1 := hdiff k t ht
      have h2 := hb k
      change b - ∑ j ∈ T k, f j ∈ N k at h2
      rw [← hH] at h1 h2 ⊢
      have := H.sub_mem h1 h2
      rwa [sub_sub_sub_cancel_right] at this⟩
  rw [hbs]
  have h0 : e U p (b - ∑ j ∈ T (wt a + 1), f j) a = 0 := hb (wt a + 1) a (Nat.lt_succ_self _)
  rw [map_sub, map_sum, Pi.sub_apply, sub_eq_zero, Finset.sum_apply] at h0
  rw [h0, finsum_eq_sum_of_support_subset _ (s := T (wt a + 1))]
  intro j hj
  rw [Finset.mem_coe, hT]
  exact fun h => hj (h a (Nat.lt_succ_self _))

end FurtherNotions.PrefactorizationAlgebra
