/-
Words of transpositions by the orbits of their letters.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Connected

/-!
# Words of transpositions by their orbits

Let the cycles of `σ` be the fibres of `c`.  A word of transpositions with product `σ` is made of
words that reach all points of its orbits.  So the words whose orbits are the fibres of a map have
as their series the product of the series of the words that reach all points of one fibre.

## Main results

* `GromovWitten.prod_wordSeries`: words in several alphabets.
* `GromovWitten.prod_connectedSeriesOver`: words with given orbits.
-/

open Equiv Finset

namespace GromovWitten

/-- **Words in several disjoint alphabets.** -/
theorem prod_wordSeries {X κ K : Type*} [Field K] [CharZero K] [DecidableEq X] [DecidableEq κ]
    (s : Finset κ) (S : κ → Finset X) (hS : (s : Set κ).PairwiseDisjoint S) (F : κ → List X → K) :
    ∏ u ∈ s, wordSeries (S u) (F u) =
      wordSeries (s.biUnion S) fun w => ∏ u ∈ s, F u (w.filter (· ∈ S u)) := by
  induction s using Finset.induction_on with
  | empty =>
    ext r
    cases r <;> simp [wordSeries, words, PowerSeries.coeff_one]
  | insert u s hu ih =>
    have hd : Disjoint (S u) (s.biUnion S) := (disjoint_biUnion_right _ _ _).2 fun v hv =>
      hS (mem_insert_self u s) (mem_insert_of_mem hv) fun h => hu (h ▸ hv)
    rw [prod_insert hu, ih (hS.subset (by simp)), wordSeries_mul_wordSeries hd, biUnion_insert]
    congr 1
    funext w
    rw [prod_insert hu]
    refine congrArg _ (prod_congr rfl fun v hv => congrArg _ ?_)
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    have : x ∈ S v → x ∈ s.biUnion S := fun h => mem_biUnion.2 ⟨v, hv, h⟩
    by_cases h : x ∈ S v <;> simp [h, this]

variable {α ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {σ : Perm α} {c : α → ι}

open Classical in
/-- **Words with given orbits.** -/
theorem prod_connectedSeriesOver (p : ι → κ) {x : κ → α} (hx : ∀ u, p (c (x u)) = u) :
    ∏ u, connectedSeriesOver σ c (x u) {i | p i = u} = wordSeries (transpositions α) fun v =>
      if v.prod = σ ∧ ∀ u, reached v (x u) = {y | p (c y) = u} then 1 else 0 := by
  let U : κ → Finset ι := fun u => {i | p i = u}
  have hU : ∀ {u i}, i ∈ U u ↔ p i = u := fun {u i} => by simp [U]
  have hd : ((univ : Finset κ) : Set κ).PairwiseDisjoint fun u => transpositionsOver c (U u) :=
    fun u _ u' _ h => disjoint_transpositionsOver (disjoint_left.2 fun i hi hi' =>
      h ((hU.1 hi).symm.trans (hU.1 hi')))
  refine (prod_wordSeries univ (fun u => transpositionsOver c (U u)) hd _).trans
    (wordSeries_congr (fun τ hτ => ?_) (fun v hv => ?_) fun v hv h0 τ hτ => ?_)
  · obtain ⟨u, -, h⟩ := mem_biUnion.1 hτ
    exact mem_transpositions.2 (mem_transpositionsOver.1 h).1
  · have hv' : ∀ u, ∀ τ ∈ v, τ ∈ transpositionsOver c (U u) ∪ transpositionsOver c (univ \ U u) :=
      fun u τ hτ => by
        obtain ⟨u', -, h⟩ := mem_biUnion.1 (hv τ hτ)
        by_cases hu : u' = u
        · exact mem_union_left _ (hu ▸ h)
        · exact mem_union_right _ (transpositionsOver_subset (fun i hi =>
            mem_sdiff.2 ⟨mem_univ i, fun hi' => hu ((hU.1 hi).symm.trans (hU.1 hi'))⟩) h)
    have hD : ∀ u, Disjoint (U u) (univ \ U u) := fun u => disjoint_sdiff
    have hl : ∀ u, (∀ y, c y ∈ U u →
        (v.filter (· ∈ transpositionsOver c (U u))).prod y = v.prod y) ∧
        reached (v.filter (· ∈ transpositionsOver c (U u))) (x u) = reached v (x u) := fun u =>
      ⟨fun y hy => (prod_filter_apply (hD u) (hv' u) hy).1,
        reached_filter (hD u) (hv' u) (hU.2 (hx u))⟩
    by_cases h : v.prod = σ ∧ ∀ u, reached v (x u) = {y | p (c y) = u}
    · rw [if_pos h]
      refine prod_eq_one fun u _ => if_pos ⟨fun y hy => ?_, (hl u).2.trans ((h.2 u).trans ?_)⟩
      · exact ((hl u).1 y hy).trans (congrArg (· y) h.1)
      · exact Set.ext fun y => hU.symm
    · rw [if_neg h]
      by_contra h0
      have h1 := fun u => ite_ne_right_iff.1 (prod_ne_zero_iff.1 h0 u (mem_univ u))
      refine h ⟨Perm.ext fun y => ?_, fun u => ?_⟩
      · exact ((hl _).1 y (hU.2 rfl)).symm.trans ((h1 _).1.1 y (hU.2 rfl))
      · exact (hl u).2.symm.trans ((h1 u).1.2.trans (Set.ext fun y => hU))
  · obtain ⟨y, z, hyz, rfl⟩ := mem_transpositions.1 (hv τ hτ)
    have h := (ite_ne_right_iff.1 h0).1.2 (p (c y))
    have hy : y ∈ reached v (x (p (c y))) := h ▸ rfl
    have hz := apply_mem_reached (Subgroup.subset_closure hτ) hy
    rw [swap_apply_left, h] at hz
    exact mem_biUnion.2 ⟨p (c y), mem_univ _,
      (swap_mem_transpositionsOver hyz).2 ⟨hU.2 rfl, hU.2 hz⟩⟩

end GromovWitten
