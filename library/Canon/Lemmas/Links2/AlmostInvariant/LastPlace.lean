import Canon.Lemmas.Links2.AlmostInvariant.Basic
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.ZMod.Basic

/-!
# A group with infinitely many ends

The finite sequences of zeros and ones form a group under addition. Each infinite set of places with
an infinite complement gives a nontrivial almost invariant set over the trivial subgroup: the
sequences with the last one at such a place.

## Main results

* `Published2.AlmostInvariant.isNontrivial_lastPlace`
-/

open Set
open scoped Pointwise

namespace Published2.AlmostInvariant

open RelativeEnds

/-- The largest place at which a finite sequence of zeros and ones has a one, and `0` if there is
none. -/
def lastPlace (f : ℕ →₀ ZMod 2) : ℕ :=
  f.support.sup id

/-- There are finitely many sequences with ones up to a given place only. -/
theorem finite_lastPlace_le (n : ℕ) : {f | lastPlace f ≤ n}.Finite := by
  refine (((Finset.range (n + 1)).finsupp fun _ => Finset.univ).finite_toSet).subset fun f hf => ?_
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  refine ⟨fun k hk => ?_, fun _ _ => Finset.mem_univ _⟩
  exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hk).trans hf))

/-- The last one of a sum is that of the longer sequence. -/
theorem lastPlace_add {f g : ℕ →₀ ZMod 2} (h : lastPlace g < lastPlace f) :
    lastPlace (f + g) = lastPlace f := by
  obtain ⟨n, hn, e⟩ : ∃ n ∈ f.support, lastPlace f = n :=
    Finset.exists_mem_eq_sup _ (by
      rw [Finset.nonempty_iff_ne_empty]
      intro e
      simp [lastPlace, e] at h) id
  have hg : g n = 0 := by
    by_contra hg
    exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hg)) (not_le.2 (e ▸ h))
  refine le_antisymm (Finset.sup_le fun k hk => ?_) ?_
  · rcases Finset.mem_union.1 (Finsupp.support_add hk) with hk | hk
    exacts [Finset.le_sup (f := id) hk, (Finset.le_sup (f := id) hk).trans h.le]
  · rw [e]
    exact Finset.le_sup (f := id) (by simpa [hg] using hn)

/-- The sequence with a single one. -/
theorem lastPlace_single (n : ℕ) : lastPlace (Finsupp.single n 1) = n := by
  simp [lastPlace]

/-- There are infinitely many sequences with the last one at a place in an infinite set. -/
theorem not_isHFinite_lastPlace {S : Set ℕ} (hS : S.Infinite) :
    ¬ IsHFinite ⊥ {g : Multiplicative (ℕ →₀ ZMod 2) | g • (0 : ℕ →₀ ZMod 2) ∈
      {f : ℕ →₀ ZMod 2 | lastPlace f ∈ S}} := by
  rw [isHFinite_bot]
  refine (hS.image (f := fun n => Multiplicative.ofAdd (Finsupp.single n 1))
    fun m _ n _ h => ?_).mono ?_
  · simpa [lastPlace_single] using congrArg (fun g => lastPlace g.toAdd) h
  · rintro _ ⟨n, hn, rfl⟩
    change lastPlace (Finsupp.single n 1 + 0) ∈ S
    rwa [add_zero, lastPlace_single]

/-- For an infinite set of places with an infinite complement, the sequences with the last one at
such a place form a nontrivial almost invariant set over the trivial group. -/
theorem isNontrivial_lastPlace {S : Set ℕ} (hS : S.Infinite) (hS' : Sᶜ.Infinite) :
    IsNontrivial (⊥ : Subgroup (Multiplicative (ℕ →₀ ZMod 2)))
      {f : ℕ →₀ ZMod 2 | lastPlace f ∈ S} := by
  refine ⟨⟨fun h hh => by rw [Subgroup.mem_bot.1 hh, one_smul], fun x y => isHFinite_bot.2 ?_⟩, 0,
    not_isHFinite_lastPlace hS, not_isHFinite_lastPlace hS'⟩
  refine ((finite_lastPlace_le (max (lastPlace x) (lastPlace y))).image
    Multiplicative.ofAdd).subset fun g hg => ⟨g.toAdd, ?_, rfl⟩
  by_contra h
  have h' : ¬ lastPlace g.toAdd ≤ max (lastPlace x) (lastPlace y) := h
  obtain ⟨hx, hy⟩ := max_lt_iff.1 (not_le.1 h')
  have h₁ : lastPlace (g.toAdd + x) ∈ S := hg.1
  have h₂ : lastPlace (g.toAdd + y) ∉ S := hg.2
  rw [lastPlace_add hx] at h₁
  rw [lastPlace_add hy] at h₂
  exact h₂ h₁

end Published2.AlmostInvariant
