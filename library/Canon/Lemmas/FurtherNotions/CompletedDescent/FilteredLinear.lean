/-
The completed Čech complex of a cover is linear.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.FilteredSum

/-!
# Linearity of the completed Čech complex

Sums in a complete filtration are linear.  So the differential of the completed Čech complex of a
cover and its map to the complex of the whole are linear on cochains.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.filteredSum_smul_add`: sums are linear.
* `FurtherNotions.PrefactorizationAlgebra.cechDifferential_smul_add`,
  `FurtherNotions.PrefactorizationAlgebra.cechAugmentation_smul_add`: so are the maps.
-/

open TopologicalSpace

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)}
  (hS : IsCompleteFiltration F S)
include hS

/-- The large finite sums of a family with finitely many members outside each step approach its
sum. -/
theorem exists_sum_sub_filteredSum_mem {U : Opens X} {p : ℤ} {ι : Type*} {f : ι → (F.obj U).X p}
    (hf : ∀ k, {j | f j ∉ S k U p}.Finite) (k : ℕ) :
    ∃ t : Finset ι, ∀ t' ⊇ t, ∑ j ∈ t', f j - filteredSum (fun k => S k U p) f ∈ S k U p := by
  classical
  choose N hN using fun k => hS.exists_submodule k U p
  have hmem (k : ℕ) (a : (F.obj U).X p) : a ∈ S k U p ↔ a ∈ N k := by rw [← hN, SetLike.mem_coe]
  have hout (k : ℕ) {t : Finset ι} (ht : (hf k).toFinset ⊆ t) :
      ∑ j ∈ t, f j - ∑ j ∈ (hf k).toFinset, f j ∈ S k U p := by
    rw [← Finset.sum_sdiff_eq_sub ht, hmem]
    exact sum_mem fun j hj => by simpa [hmem] using (Finset.mem_sdiff.1 hj).2
  obtain ⟨b, hb⟩ := hS.exists_limit U p (fun k => ∑ j ∈ (hf k).toFinset, f j) fun k =>
    hout k (Set.Finite.toFinset_mono fun j hj h => hj (hS.succ_subset k U p h))
  have hb' (k : ℕ) : ∃ t : Finset ι, ∀ t' ⊇ t, ∑ j ∈ t', f j - b ∈ S k U p :=
    ⟨(hf k).toFinset, fun t' ht' => by
      simpa only [hmem, sub_sub_sub_cancel_right] using
        (N k).sub_mem ((hmem k _).1 (hout k ht')) ((hmem k _).1 (hb k))⟩
  rw [filteredSum_eq (fun k => ⟨(N k).toAddSubgroup, hN k⟩) (hS.eq_zero U p) hb']
  exact hb' k

/-- **Sums in a complete filtration are linear.** -/
theorem filteredSum_smul_add {U : Opens X} {p : ℤ} {ι : Type*} {f g : ι → (F.obj U).X p}
    (hf : ∀ k, {j | f j ∉ S k U p}.Finite) (hg : ∀ k, {j | g j ∉ S k U p}.Finite) (r : R) :
    filteredSum (fun k => S k U p) (fun j => r • f j + g j) =
      r • filteredSum (fun k => S k U p) f + filteredSum (fun k => S k U p) g := by
  classical
  refine filteredSum_eq (fun k => (hS.exists_submodule k U p).imp' Submodule.toAddSubgroup
    fun _ h => h) (hS.eq_zero U p) fun k => ?_
  obtain ⟨N, hN⟩ := hS.exists_submodule k U p
  obtain ⟨t, ht⟩ := exists_sum_sub_filteredSum_mem hS hf k
  obtain ⟨s, hs⟩ := exists_sum_sub_filteredSum_mem hS hg k
  refine ⟨t ∪ s, fun t' ht' => ?_⟩
  have h1 := ht t' (Finset.subset_union_left.trans ht')
  have h2 := hs t' (Finset.subset_union_right.trans ht')
  rw [← hN] at h1 h2 ⊢
  have h := N.add_mem (N.smul_mem r h1) h2
  rwa [smul_sub, Finset.smul_sum, sub_add_sub_comm, ← Finset.sum_add_distrib] at h

variable {ι : Type w} {V : ι → Opens X} {m : ℤ} {c c' : CechFamily F V}

/-- The extensions respect a complete filtration. -/
theorem extend_mem_filtration {U W : Opens X} (h : U ≤ W) {q : ℤ} {k : ℕ} {a : (F.obj U).X q}
    (ha : a ∈ S k U q) : (F.extend h).f q a ∈ S k W q := by
  rw [← F.one_mul h, ← zero_add k]
  exact hS.mul_mem _ _ _ _ 0 k _ ((hS.zero ⊥ 0).ge trivial) a ha

/-- The members of a cochain with a given vertex added are finitely many outside each step of a
complete filtration. -/
theorem finite_extend_notMem (hc : IsCompletedCechCochain F S V m c) (p : ℕ) (i : Fin (p + 1) → ι)
    (r : Fin (p + 2)) (q : ℤ) (k : ℕ) :
    {j | (F.extend (iInf_insertNth_le r j i)).f q (c (p + 1) (Fin.insertNth r j i) q) ∉
      S k _ q}.Finite := by
  by_cases hq : q = m + (p + 1 : ℕ)
  · subst hq
    refine ((hc.2 k).preimage (f := fun j => (⟨p + 1, Fin.insertNth r j i⟩ :
      Σ p : ℕ, Fin (p + 1) → ι)) fun j _ j' _ h => ?_).subset fun j hj h =>
        hj (extend_mem_filtration hS _ h)
    simpa using congrFun (eq_of_heq (Sigma.mk.inj h).2) r
  · refine Set.finite_empty.subset fun j hj => hj ?_
    obtain ⟨N, hN⟩ := hS.exists_submodule k (⨅ j, V (i j)) q
    rw [hc.1 _ _ _ hq, map_zero, ← hN]
    exact N.zero_mem

/-- The single members of a cochain are finitely many outside each step of a complete filtration. -/
theorem finite_single_notMem {U : Opens X} (hV : ∀ i, V i ≤ U)
    (hc : IsCompletedCechCochain F S V m c) (q : ℤ) (k : ℕ) :
    {j | (F.extend ((iInf_le _ 0).trans (hV j))).f q (c 0 (fun _ => j) q) ∉ S k U q}.Finite := by
  by_cases hq : q = m + (0 : ℕ)
  · subst hq
    exact ((hc.2 k).preimage (f := fun j => (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι))
      fun j _ j' _ h => congrFun (eq_of_heq (Sigma.mk.inj h).2) 0).subset fun j hj h =>
        hj (extend_mem_filtration hS _ h)
  · refine Set.finite_empty.subset fun j hj => hj ?_
    obtain ⟨N, hN⟩ := hS.exists_submodule k U q
    rw [hc.1 _ _ _ hq, map_zero, ← hN]
    exact N.zero_mem

/-- The elements of the completed Čech complex form a module. -/
theorem isCompletedCechCochain_smul_add (hc : IsCompletedCechCochain F S V m c)
    (hc' : IsCompletedCechCochain F S V m c') (r : R) :
    IsCompletedCechCochain F S V m (r • c + c') := by
  refine ⟨fun p i q hq => ?_, fun k => ((hc.2 k).union (hc'.2 k)).subset fun σ hσ => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      hc.1 p i q hq, hc'.1 p i q hq, smul_zero, add_zero]
  · by_contra h
    rw [Set.mem_union, not_or] at h
    obtain ⟨N, hN⟩ := hS.exists_submodule k (⨅ j, V (σ.2 j)) (m + σ.1)
    have h1 := not_not.1 h.1
    have h2 := not_not.1 h.2
    refine hσ ?_
    rw [← hN] at h1 h2 ⊢
    exact N.add_mem (N.smul_mem r h1) h2

/-- **The differential of the completed Čech complex is linear.** -/
theorem cechDifferential_smul_add (hc : IsCompletedCechCochain F S V m c)
    (hc' : IsCompletedCechCochain F S V m c') (r : R) :
    cechDifferential F S V m (r • c + c') =
      r • cechDifferential F S V m c + cechDifferential F S V m c' := by
  funext p i q
  simp only [cechDifferential, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    filteredSum_smul_add hS (finite_extend_notMem hS hc p i _ q)
      (finite_extend_notMem hS hc' p i _ q) r, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    smul_comm r]
  exact add_add_add_comm _ _ _ _

/-- **The map of the completed Čech complex to the complex of the whole is linear.** -/
theorem cechAugmentation_smul_add {U : Opens X} (hV : ∀ i, V i ≤ U)
    (hc : IsCompletedCechCochain F S V m c) (hc' : IsCompletedCechCochain F S V m c') (r : R) :
    cechAugmentation F S V hV (r • c + c') =
      r • cechAugmentation F S V hV c + cechAugmentation F S V hV c' := by
  funext q
  simp only [cechAugmentation, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  exact filteredSum_smul_add hS (finite_single_notMem hS hV hc q)
    (finite_single_notMem hS hV hc' q) r

end FurtherNotions.PrefactorizationAlgebra
