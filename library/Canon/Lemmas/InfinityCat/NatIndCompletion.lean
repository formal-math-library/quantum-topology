import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.NerveCompact
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Countable.Small

/-!
# The extended natural numbers as an Ind-completion

Nonempty sets of extended natural numbers compute their suprema, so natural numbers are compact,
and `⊤` is the colimit of all of them: the inclusion of the natural numbers in the extended
natural numbers exhibits an Ind-completion.

## Main results

* `InfinityCat.NatIndCompletion.isIndCompletion`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat.NerveCompact
open scoped Cardinal

namespace InfinityCat.NatIndCompletion

/-- Each natural number lies under a member of a nonempty set of extended natural numbers under
whose least upper bound it lies. -/
theorem exists_le_of_le_isLUB {S : Set ℕ∞} {a : ℕ∞} (hne : S.Nonempty) (ha : IsLUB S a) {n : ℕ}
    (hn : (n : ℕ∞) ≤ a) : ∃ s ∈ S, (n : ℕ∞) ≤ s := by
  by_contra! h
  obtain ⟨s, hs⟩ := hne
  cases n with
  | zero => exact absurd (h s hs) (by simp)
  | succ m =>
    have hm : a ≤ (m : ℕ∞) := ha.2 fun t ht => ENat.lt_natCast_add_one_iff.1 (by
      simpa using h t ht)
    exact absurd (hn.trans hm) (by exact_mod_cast Nat.not_succ_le_self m)

/-- The natural numbers, as an order embedding in the extended natural numbers. -/
def embedding : ℕ ↪o ℕ∞ where
  toFun n := (n : ℕ∞)
  inj' _ _ h := ENat.natCast_inj.1 h
  map_rel_iff' := ENat.natCast_le_natCast

/-- The inclusion of the natural numbers in the extended natural numbers exhibits an
Ind-completion. -/
theorem isIndCompletion :
    IsIndCompletion.{w} (nerveMap embedding.monotone.functor) := by
  refine ⟨inferInstance, inferInstance, fun K _ p _ => ?_, isFullyFaithful_nerveMap embedding,
    fun a => ?_, fun Q hQ hcl x => ?_⟩
  · exact (NerveColimit.exists_isColimitCocone_iff p).2 ⟨_, isLUB_sSup _⟩
  · obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective a
    change SSet.IsCardinalCompact.{w} ℵ₀ (X := nerve ℕ∞) (nerveEquiv.symm (embedding n))
    exact isCardinalCompact_nerve (x := embedding n) fun S a hne _ ha hn =>
      exists_le_of_le_isLUB hne ha hn
  · obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective x
    induction t using ENat.recTopCoe with
    | coe n => exact hQ (nerveEquiv.symm n)
    | top =>
      let p := nerveMap embedding.monotone.functor
      have hl : IsLUB (Set.range fun k : (nerve ℕ) _⦋0⦌ => nerveEquiv (p.app _ k))
          (⊤ : ℕ∞) := by
        refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
        refine le_of_eq (ENat.eq_top_iff_forall_ge.2 fun n => ?_).symm
        exact hb ⟨nerveEquiv.symm n, rfl⟩
      obtain ⟨c, hc⟩ := (NerveColimit.exists_isColimitCocone_iff p).2 ⟨⊤, hl⟩
      have htop : nerveEquiv (coconeApex c) = ⊤ :=
        ((NerveLimit.isColimitCocone_iff_isLUB p c).1 hc).unique hl
      have hQc := hcl (nerve ℕ) (fun n => small_nerve_obj.{w} ℕ n) p c
        (isCardinalFiltered_nerve_nat) hc hQ
      have e : coconeApex c = nerveEquiv.symm (⊤ : ℕ∞) :=
        nerveEquiv.injective (htop.trans (Equiv.apply_symm_apply nerveEquiv _).symm)
      exact e ▸ hQc

end InfinityCat.NatIndCompletion
