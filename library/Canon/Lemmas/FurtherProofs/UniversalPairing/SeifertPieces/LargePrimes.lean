/-
Finite quotients of vertex groups that are seen by the whole group.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.PowerGluing
import Mathlib.Order.Filter.Finite

/-!
# Quotients of vertex groups at large primes

Let a group act on a tree so that the vertex groups have finite quotients which see the groups of
the edges exactly modulo `n`-th powers, for most products `n` of two large primes.  Then a
homomorphism of a vertex group to a finite group that kills the `p`-th powers in the groups of the
edges, for a large prime `p`, is trivial on a normal subgroup of finite index of the whole group.

## Main definitions

* `UniversalPairing.SeesLargePrimes`: vertices with this property.

## Main results

* `UniversalPairing.seesLargePrimes_of_isPowerSubgroup`
-/

open MulAction

namespace UniversalPairing

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

variable (G) in
/-- At large primes `p` the homomorphisms of the group of the vertex `a` to finite groups that kill
the `p`-th powers in the groups of the edges are trivial on a normal subgroup of finite index of
`G`. -/
def SeesLargePrimes (T : SimpleGraph α) (a : α) : Prop :=
  ∃ m : ℕ, ∀ p : ℕ, p.Prime → m ≤ p → ∀ (F : Type) [Group F] [Finite F] (f : stabilizer G a →* F),
    (∀ b, T.Adj a b → ∀ y : stabilizer G a, (y : G) • b = b → f y ^ p = 1) →
      ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧ ∀ y : stabilizer G a, (y : G) ∈ M → f y = 1

/-- **Quotients of a vertex group at large primes** are seen by the whole group. -/
theorem seesLargePrimes_of_isPowerSubgroup (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a) [Finite (orbitRel.Quotient G α)]
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
    (hpow : ∀ a : α, ∀ᶠ n in Nat.primePairs, ∃ K, IsPowerSubgroup T (⊤ : Subgroup G) n a K)
    (a : α) : SeesLargePrimes G T a := by
  obtain ⟨m, hm⟩ := Nat.eventually_primePairs.1 ((Filter.eventually_all.2
    fun i : orbitRel.Quotient G α => hpow i.out).and (hpow a))
  refine ⟨m, fun p hp hmp F _ _ f hf => ?_⟩
  obtain ⟨m', hm'⟩ := hm p hp hmp
  obtain ⟨q, hmq, hq⟩ := Nat.exists_infinite_primes m'
  obtain ⟨hreps, L, hL⟩ := hm' q hq hmq
  obtain ⟨M, hM, hM', hMK⟩ := exists_normal_inf_stabilizer_le (N := ⊤) (n := p * q) hT hadj hinv
    hloc hreps (a := a) (K := f.ker.map (stabilizer G a).subtype ⊓ L)
    { le := inf_le_right.trans hL.le
      relIndex_ne_zero := Subgroup.relIndex_inf_ne_zero (by
        rw [Subgroup.relIndex, Subgroup.subgroupOf,
          Subgroup.comap_map_eq_self_of_injective (stabilizer G a).subtype_injective]
        exact Subgroup.FiniteIndex.index_ne_zero) hL.relIndex_ne_zero
      conj_mem := by
        rintro h hh _ ⟨⟨y, hy, rfl⟩, hyL⟩
        exact ⟨⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, f.normal_ker.conj_mem y hy ⟨h, hh⟩, rfl⟩,
          hL.conj_mem h hh _ hyL⟩
      mem_iff := fun b hb y hy => by
        refine ⟨fun h => (hL.mem_iff b hb y hy).1 h.2, fun h => ⟨?_, (hL.mem_iff b hb y hy).2 h⟩⟩
        obtain ⟨z, hz, -, rfl⟩ := h
        refine ⟨⟨z, hz.1⟩ ^ (p * q), ?_, rfl⟩
        change f _ = 1
        rw [map_pow, pow_mul, hf b hb ⟨z, hz.1⟩ hz.2, one_pow] }
  refine ⟨M, hM, hM', fun y hy => ?_⟩
  obtain ⟨⟨z, hz, hzy⟩, -⟩ := hMK ⟨hy, y.2⟩
  obtain rfl : z = y := Subtype.ext hzy
  exact hz

end UniversalPairing
