/-
Words of transpositions by the points that they reach, and cumulants.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Reached
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Series
import Canon.Lemmas.Homfly.TorusKnot.LogCumulant
import Canon.Lemmas.Homfly.TorusKnot.RecursionLocal

/-!
# Words of transpositions and cumulants

Let the cycles of `σ` be the fibres of `c`.  A word of transpositions with product `σ` splits into
the letters that move the points reached from `x₀` and the other ones.  So the words that reach all
points have the cumulants of the series of all words as their series.

## Main definitions

* `GromovWitten.seriesOver`: the series of the words with product `σ` over a set of labels.
* `GromovWitten.connectedSeriesOver`: the series of those words that reach all points over it.

## Main results

* `GromovWitten.sum_connectedSeriesOver_mul`: words by the points that they reach.
* `GromovWitten.cumulant_eq_of_powerset`: cumulants by sums over subsets.
-/

open Equiv Finset Homfly.TorusKnot

namespace GromovWitten

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]

open Classical in
/-- The series of the words of transpositions of points with labels in `U` whose product is `σ` on
these points. -/
noncomputable def seriesOver (σ : Perm α) (c : α → ι) (U : Finset ι) : PowerSeries ℂ :=
  wordSeries (transpositionsOver c U) fun v => if ∀ x, c x ∈ U → v.prod x = σ x then 1 else 0

open Classical in
/-- The series of those words which reach all these points from `x₀`. -/
noncomputable def connectedSeriesOver (σ : Perm α) (c : α → ι) (x₀ : α) (U : Finset ι) :
    PowerSeries ℂ :=
  wordSeries (transpositionsOver c U) fun v =>
    if (∀ x, c x ∈ U → v.prod x = σ x) ∧ reached v x₀ = {x | c x ∈ U} then 1 else 0

variable {σ : Perm α} {c : α → ι}

/-- **Words by the points that they reach.** -/
theorem sum_connectedSeriesOver_mul (hσ : ∀ x y, c x = c y ↔ σ.SameCycle x y)
    (hc : Function.Surjective c) {x₀ : α} {W : Finset ι} (hW : c x₀ ∉ W) :
    ∑ J ∈ W.powerset, connectedSeriesOver σ c x₀ (insert (c x₀) J) * seriesOver σ c (W \ J) =
      seriesOver σ c (insert (c x₀) W) := by
  classical
  set U := insert (c x₀) W with hU
  have h1 : ∀ J ∈ W.powerset,
      connectedSeriesOver σ c x₀ (insert (c x₀) J) * seriesOver σ c (W \ J) =
        wordSeries (transpositionsOver c U) fun v => if (∀ x, c x ∈ U → v.prod x = σ x) ∧
          reached v x₀ = {x | c x ∈ insert (c x₀) J} then 1 else 0 := fun J hJ => by
    have hJW := mem_powerset.1 hJ
    have hd : Disjoint (insert (c x₀) J) (W \ J) := by
      refine disjoint_left.2 fun i hi hi' => ?_
      rw [mem_sdiff] at hi'
      rcases mem_insert.1 hi with rfl | hi
      exacts [hW hi'.1, hi'.2 hi]
    have hun : insert (c x₀) J ∪ W \ J = U := by
      rw [insert_union, union_sdiff_of_subset hJW]
    rw [connectedSeriesOver, seriesOver,
      wordSeries_mul_wordSeries (disjoint_transpositionsOver hd)]
    refine wordSeries_congr ?_ (fun v hv => ?_) fun v hv h0 τ hτ => ?_
    · exact union_subset (transpositionsOver_subset (hun ▸ subset_union_left))
        (transpositionsOver_subset (hun ▸ subset_union_right))
    · have hv' := fun τ hτ => union_comm (transpositionsOver c (insert (c x₀) J)) _ ▸ hv τ hτ
      rw [← hun, reached_filter hd hv (mem_insert_self _ _), mul_ite, mul_one, mul_zero, ← ite_and]
      refine if_congr ⟨fun ⟨h2, h1, h3⟩ => ⟨fun x hx => ?_, h3⟩, fun ⟨h, h3⟩ =>
        ⟨fun x hx => ?_, fun x hx => ?_, h3⟩⟩ rfl rfl
      · rcases mem_union.1 hx with hx | hx
        · exact (prod_filter_apply hd hv hx).1 ▸ h1 x hx
        · exact (prod_filter_apply hd.symm hv' hx).1 ▸ h2 x hx
      · exact (prod_filter_apply hd.symm hv' hx).1.trans (h x (mem_union_right _ hx))
      · exact (prod_filter_apply hd hv hx).1.trans (h x (mem_union_left _ hx))
    · have h0 := Set.ext_iff.1 (ite_ne_right_iff.1 h0).1.2
      obtain ⟨x, y, hxy, rfl⟩ := (mem_transpositionsOver.1 (hv τ hτ)).1
      have hg := Subgroup.subset_closure (k := {τ | τ ∈ v}) hτ
      have h1 : c x ∈ insert (c x₀) J ↔ c y ∈ insert (c x₀) J := by
        refine ((h0 x).symm.trans ⟨fun h => ?_, fun h => ?_⟩).trans (h0 y)
        · simpa using apply_mem_reached hg h
        · simpa using apply_mem_reached hg h
      have h2 := (swap_mem_transpositionsOver hxy).1 (hv _ hτ)
      rw [mem_union, swap_mem_transpositionsOver hxy, swap_mem_transpositionsOver hxy]
      rw [← hun, mem_union, mem_union] at h2
      tauto
  rw [sum_congr rfl h1]
  ext r
  simp only [seriesOver, wordSeries, map_sum, PowerSeries.coeff_mk, ← sum_div]
  rw [sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun v hv => ?_)
  by_cases h : ∀ x, c x ∈ U → v.prod x = σ x
  · obtain ⟨J, hJ, hv⟩ := exists_reached_eq hσ (mem_words.1 hv).2 h (mem_insert_self _ _)
    have hx : c x₀ ∈ J := (Set.ext_iff.1 hv x₀).1 self_mem_reached
    rw [if_pos h, sum_eq_single_of_mem (J.erase (c x₀)), insert_erase hx, if_pos ⟨h, hv⟩]
    · exact mem_powerset.2 (subset_insert_iff.1 hJ)
    · refine fun J' hJ' hne => if_neg fun h' => hne ?_
      have h2 : insert (c x₀) J' = J := by
        ext i
        obtain ⟨x, rfl⟩ := hc i
        exact Set.ext_iff.1 (h'.2.symm.trans hv) x
      rw [← h2, erase_insert fun h3 => hW (mem_powerset.1 hJ' h3)]
  · simp only [h, false_and, if_false, sum_const_zero]

omit [Fintype α] [DecidableEq α] in
/-- The cumulants of a symmetric function at lists without repetition are determined by sums over
subsets. -/
theorem cumulant_eq_of_powerset {A : Type*} [CommRing A] {G : List ι → A} (hG1 : G [] = 1)
    (hG : ∀ L L' : List ι, L.Perm L' → G L = G L') {T : Finset ι → A} {i : ι}
    (hT : ∀ W : Finset ι, i ∉ W → ∑ J ∈ W.powerset, T J * G (W \ J).toList = G (i :: W.toList))
    {K : List ι} (hK : (i :: K).Nodup) : cumulant G i K = T K.toFinset := by
  induction hn : K.length using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    obtain ⟨hi, hK'⟩ := List.nodup_cons.1 hK
    have hF := sum_splits K hK' (fun S T => if T = [] then 0 else cumulant G i S * G T)
      fun S S' T T' hS hT => by
        have h : T = [] ↔ T' = [] := ⟨fun h => List.nil_perm.1 (h ▸ hT), fun h =>
          List.perm_nil.1 (h ▸ hT)⟩
        simp only [h, cumulant_perm G hG i hS, hG _ _ hT]
    have hW := hT K.toFinset (by simpa using hi)
    have hp : (i :: K.toFinset.toList).Perm (i :: K) :=
      (List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _) hK' (toList_toFinset _)).cons i
    rw [hG _ _ hp] at hW
    rw [cumulant, connectedPart_eq, ← hW]
    refine (congrArg _ hF).trans ?_
    rw [← sum_sub_distrib, sum_eq_single_of_mem K.toFinset (mem_powerset_self _)]
    · simp [hG1]
    · intro J hJ hne
      have hJ' := (mem_powerset.1 hJ).ssubset_of_ne hne
      have hlt : J.toList.length < n := by
        rw [length_toList, ← hn, ← List.toFinset_card_of_nodup hK']
        exact card_lt_card hJ'
      have hi' : (i :: J.toList).Nodup := List.nodup_cons.2
        ⟨fun h => hi (List.mem_toFinset.1 (hJ'.1 (mem_toList.1 h))), nodup_toList J⟩
      rw [if_neg (by simpa [toList_eq_nil] using hJ'.2), ih _ hlt hi' rfl, toList_toFinset,
        sub_self]

end GromovWitten
