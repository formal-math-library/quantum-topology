/-
The basis of dotted discs with a sign for the negative parallels.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.CableBasis

/-!
# Signs of dotted discs

With the factor `-1` for each dot on a negative parallel, the cobordism `⌣ ∘ ⌢` is the difference
of the identity and the exchange of the pair on the basis of dotted discs.  So all permutations of
the parallels permute the basis, as far as the colimit of the cables is concerned.

## Main results

* `FurtherNotions.exists_discBasis`: the basis and the maps.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna StatementNotions
open Knot.SphereTube (tube)

noncomputable section

namespace FurtherNotions

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2} {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- The sign of a set of parallels: a factor `-1` for each negative one. -/
def dotSign (k : Type) [Field k] (s : Finset (Strand c)) : kˣ :=
  ∏ a ∈ s, if a.2.isLeft then 1 else -1

omit [CharZero k] in
/-- The signs of sets with one of a new pair of parallels more. -/
theorem dotSign_insert_new {i : Fin 1} {t : Finset (Strand (addPair c i))} :
    (Strand.newPos c i ∉ t → dotSign k (insert (Strand.newPos c i) t) = dotSign k t) ∧
      (Strand.newNeg c i ∉ t → dotSign k (insert (Strand.newNeg c i) t) = -dotSign k t) :=
  ⟨fun h => (Finset.prod_insert h).trans (one_mul _),
    fun h => (Finset.prod_insert h).trans (neg_one_mul _)⟩

/-- **The signed basis of dotted discs** and the maps of the cobordisms of cables on it. -/
theorem exists_discBasis (hA : A.HasUnlinkValues) :
    ∃ w : ∀ c : (Fin 1 → ℕ) × (Fin 1 → ℕ),
        Module.Basis (Finset (Strand c)) k (⨁ d, A.space (cable (tube 0) c) d),
      (∀ c s, ∃ v, w c s = DirectSum.of (fun q => A.space (cable (tube 0) c) q)
        (0, 2 * (s.card : ℤ) - Fintype.card (Strand c)) v) ∧
      (∀ c (β : CableBraid c) (E : Diagram (fun _ : Unit => cable (tube 0) c) (cable (tube 0) c)),
        E.IsBraid (tube 0) β → ∀ s, A.totalMap E (w c s) =
          w c (s.map β.perm.onStrands.toEmbedding)) ∧
      (∀ c i (E : Diagram (fun _ : Unit => cable (tube 0) (addPair c i))
          (cable (tube 0) (addPair c i))), IsCapCup (tube 0) i E → ∀ s, A.totalMap E (w _ s) =
        w _ s - w _ (s.map (Equiv.swap (Strand.newPos c i) (Strand.newNeg c i)).toEmbedding)) ∧
      ∀ c i, ∃ μ : k, μ ≠ 0 ∧ ∀ E x, FurtherTheory.IsDottedAnnulusCobordism A (tube 0) i E x →
        ∀ s, A.dotMap E x (w c s) = μ • w (addPair c i) (insert (Strand.newPos c i)
          (insert (Strand.newNeg c i) (s.map ⟨Strand.old i, Strand.old_injective⟩))) := by
  obtain ⟨b, hdeg, hbraid, hcap, hann⟩ := exists_dotBasis hA
  have hw : ∀ (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (s : Finset (Strand c)),
      (b c).unitsSMul (dotSign k) s = (dotSign k s : k) • b c s := fun c s =>
    Module.Basis.unitsSMul_apply s
  refine ⟨fun c => (b c).unitsSMul (dotSign k), fun c s => ?_, fun c β E hE s => ?_,
    fun c i E hE s => ?_, fun c i => ?_⟩
  · obtain ⟨v, hv⟩ := hdeg c s
    refine ⟨(dotSign k s : k) • v, ?_⟩
    rw [hw, hv, ← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k, map_smul]
  · rw [hw, hw, map_smul, hbraid c β E hE]
    congr 2
    rw [dotSign, dotSign, Finset.prod_map]
    refine Finset.prod_congr rfl fun a _ => ?_
    obtain ⟨j, a | a⟩ := a <;> rfl
  · rw [hw, hw, map_smul, hcap c i E hE]
    by_cases hp : Strand.newPos c i ∈ s <;> by_cases hq : Strand.newNeg c i ∈ s
    · rw [if_pos (by simp [hp, hq]), map_swap_of_iff (by simp [hp, hq]), smul_zero, sub_self]
    · obtain ⟨t, ht, rfl⟩ : ∃ t, Strand.newPos c i ∉ t ∧ insert (Strand.newPos c i) t = s :=
        ⟨_, Finset.notMem_erase _ s, Finset.insert_erase hp⟩
      have hq' : Strand.newNeg c i ∉ t := fun h => hq (Finset.mem_insert_of_mem h)
      rw [if_neg (by simp [hp, hq]), map_swap_insert ht hq', dotSign_insert_new.1 ht,
        dotSign_insert_new.2 hq']
      simp [smul_add]
    · obtain ⟨t, ht, rfl⟩ : ∃ t, Strand.newNeg c i ∉ t ∧ insert (Strand.newNeg c i) t = s :=
        ⟨_, Finset.notMem_erase _ s, Finset.insert_erase hq⟩
      have hp' : Strand.newPos c i ∉ t := fun h => hp (Finset.mem_insert_of_mem h)
      rw [if_neg (by simp [hp, hq]), Equiv.swap_comm, map_swap_insert ht hp',
        dotSign_insert_new.1 hp', dotSign_insert_new.2 ht]
      simp [smul_add, sub_eq_add_neg]
    · rw [if_pos (by simp [hp, hq]), map_swap_of_iff (by simp [hp, hq]), smul_zero, sub_self]
  · obtain ⟨μ, hμ, h⟩ := hann c i
    refine ⟨-μ, neg_ne_zero.2 hμ, fun E x hE s => ?_⟩
    have hsign : dotSign k (s.map ⟨Strand.old i, Strand.old_injective⟩) = dotSign k s := by
      rw [dotSign, dotSign, Finset.prod_map]
      refine Finset.prod_congr rfl fun a _ => ?_
      obtain ⟨j, a | a⟩ := a <;> rfl
    rw [hw, hw, map_smul, h E x hE, dotSign_insert_new.1 ?_, dotSign_insert_new.2 ?_, hsign]
    · rw [Units.val_neg, neg_smul, neg_smul, smul_neg, neg_neg, smul_comm]
      rfl
    · intro h
      obtain ⟨a, -, e⟩ := Finset.mem_map.1 h
      exact Strand.old_ne_born a false e
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · cases h
      · obtain ⟨a, -, e⟩ := Finset.mem_map.1 h
        exact Strand.old_ne_born a true e

end FurtherNotions

end
