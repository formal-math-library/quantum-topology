/-
Finite quotients meeting peripheral subgroups in their (q p)-th powers.
-/
import Canon.Lemmas.GroupTheory.CongruenceGluing.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Group

/-!
# Finite quotients that cut peripheral subgroups in their `q * p`-th powers

The pieces of a graph of groups need quotients at common exponents.  Quotients at large primes
are not always there, so the exponents are the products `q * p` of a large prime `q` and a prime
`p` that is large after `q`; they form the filter `Nat.primePairs`.

* `Nat.primePairs`: the filter of these exponents.
* `Group.HasPairPowerQuotients`: quotients for most of them.
* `Group.HasPowerQuotients.pair`: for commutative peripheral subgroups, quotients at primes give
  quotients at pairs.
-/

open Filter

/-- The filter of the products `q * p` of a large prime `q` and a prime `p` that is large after
`q`. -/
def Nat.primePairs : Filter ℕ :=
  (atTop ⊓ 𝓟 {q : ℕ | q.Prime}).bind fun q => (atTop ⊓ 𝓟 {p : ℕ | p.Prime}).map (q * ·)

/-- What holds for most products of two large primes. -/
theorem Nat.eventually_primePairs {P : ℕ → Prop} :
    (∀ᶠ n in Nat.primePairs, P n) ↔
      ∃ N, ∀ q, q.Prime → N ≤ q → ∃ M, ∀ p, p.Prime → M ≤ p → P (q * p) := by
  simp only [Nat.primePairs, eventually_bind, eventually_map, eventually_inf_principal,
    eventually_atTop, Set.mem_ofPred_eq]
  exact ⟨fun ⟨N, h⟩ => ⟨N, fun q hq hN => (h q hN hq).imp fun M h p hp hM => h p hM hp⟩,
    fun ⟨N, h⟩ => ⟨N, fun q hN hq => (h q hq hN).imp fun M h p hM hp => h p hp hM⟩⟩

instance Nat.neBot_primePairs : Nat.primePairs.NeBot := by
  refine ⟨fun h => ?_⟩
  have h' : ∀ᶠ n in Nat.primePairs, False := by rw [h]; exact eventually_bot
  obtain ⟨N, hN⟩ := Nat.eventually_primePairs.1 h'
  obtain ⟨q, hNq, hq⟩ := Nat.exists_infinite_primes N
  obtain ⟨M, hM⟩ := hN q hq hNq
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes M
  exact hM p hp hMp

namespace Group

variable {H : Type*} [Group H] {J : Type*}

/-- For most products `n` of two primes there are finite quotients of `H` whose kernels meet each
`P j` in the `n`-th powers of its elements and which separate prescribed elements from `1` and
from the `P j`. -/
def HasPairPowerQuotients (P : J → Subgroup H) : Prop :=
  ∀ (S : Finset H) (T : Finset (J × H)), 1 ∉ S → (∀ q ∈ T, q.2 ∉ P q.1) →
    ∀ᶠ n in Nat.primePairs, ∃ K : Subgroup H, K.Normal ∧ K.FiniteIndex ∧
      (∀ j, ∀ x ∈ P j, x ∈ K ↔ ∃ y ∈ P j, y ^ n = x) ∧
      (∀ s ∈ S, s ∉ K) ∧ ∀ q ∈ T, q.2 ∉ K ⊔ P q.1

namespace HasPairPowerQuotients

variable {P : J → Subgroup H}

/-- Pair quotients for a family are pair quotients for every reindexed family. -/
theorem comp {J' : Type*} (h : HasPairPowerQuotients P) (σ : J' → J) :
    HasPairPowerQuotients (P ∘ σ) := by
  classical
  intro S T hS hT
  refine (h S (T.image fun q => (σ q.1, q.2)) hS ?_).mono ?_
  · intro q hq
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    exact hT q hq'
  · rintro n ⟨K, hn, hf, hP, hKS, hKT⟩
    exact ⟨K, hn, hf, fun j => hP (σ j), hKS,
      fun q hq => hKT (σ q.1, q.2) (Finset.mem_image_of_mem _ hq)⟩

/-- Pair quotients are carried by isomorphisms. -/
theorem map {H' : Type*} [Group H'] (h : HasPairPowerQuotients P) (e : H ≃* H') :
    HasPairPowerQuotients fun j => (P j).map e.toMonoidHom := by
  classical
  intro S T hS hT
  refine (h (S.image e.symm) (T.image fun q => (q.1, e.symm q.2)) ?_ ?_).mono ?_
  · intro h1
    obtain ⟨s, hs, hs1⟩ := Finset.mem_image.1 h1
    exact hS (e.symm.map_eq_one_iff.1 hs1 ▸ hs)
  · intro q hq
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    exact fun hm => hT q hq' ⟨_, hm, e.apply_symm_apply _⟩
  · rintro n ⟨K, hn, hf, hP, hKS, hKT⟩
    have hmem : ∀ (L : Subgroup H) (y : H'), y ∈ L.map e.toMonoidHom ↔ e.symm y ∈ L :=
      fun L y => Subgroup.mem_map_equiv
    refine ⟨K.map e.toMonoidHom, hn.map _ e.surjective, ?_, fun j x hx => ?_, fun s hs hsK => ?_,
      fun q hq hqK => ?_⟩
    · exact ⟨Subgroup.index_map_equiv K e ▸ hf.index_ne_zero⟩
    · rw [hmem, hP j _ ((hmem _ x).1 hx)]
      refine ⟨fun ⟨y, hy, e'⟩ => ⟨e y, Subgroup.mem_map_of_mem _ hy, ?_⟩,
        fun ⟨y, hy, e'⟩ => ⟨e.symm y, (hmem _ y).1 hy, by rw [← e', map_pow]⟩⟩
      rw [← map_pow, e', e.apply_symm_apply]
    · exact hKS _ (Finset.mem_image_of_mem _ hs) ((hmem _ s).1 hsK)
    · rw [← Subgroup.map_sup, hmem] at hqK
      exact hKT _ (Finset.mem_image_of_mem _ hq) hqK

end HasPairPowerQuotients

/-- For commutative peripheral subgroups quotients at all large primes give quotients at most
products of two primes, as kernels may be intersected. -/
theorem HasPowerQuotients.pair {P : J → Subgroup H} (h : HasPowerQuotients P)
    (hP : ∀ j, ∀ x ∈ P j, ∀ y ∈ P j, Commute x y) : HasPairPowerQuotients P := by
  intro S T hS hT
  obtain ⟨N, hN⟩ := h S T hS hT
  refine Nat.eventually_primePairs.2 ⟨N, fun q hq hNq => ⟨max N (q + 1), fun p hp hMp => ?_⟩⟩
  obtain ⟨K, hn, hf, hK, hKS, hKT⟩ := hN q hq hNq
  obtain ⟨K', hn', hf', hK', hKS', hKT'⟩ := hN p hp ((le_max_left _ _).trans hMp)
  refine ⟨K ⊓ K', inferInstance, inferInstance, fun j x hx => ⟨fun hxK => ?_, ?_⟩,
    fun s hs hs' => hKS s hs hs'.1, fun t ht ht' => hKT t ht ((sup_le_sup_right inf_le_left (P t.1) : K ⊓ K' ⊔ P t.1 ≤ K ⊔ P t.1) ht')⟩
  · obtain ⟨y, hy, hyx⟩ := (hK j x hx).1 hxK.1
    obtain ⟨z, hz, hzx⟩ := (hK' j x hx).1 hxK.2
    have hcop : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2
      ((Nat.coprime_primes hq hp).2 (by have := (le_max_right _ _).trans hMp; omega))
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨z ^ a * y ^ b, mul_mem (zpow_mem hz _) (zpow_mem hy _), ?_⟩
    have hc : Commute (z ^ a) (y ^ b) := ((hP j z hz y hy).zpow_left a).zpow_right b
    rw [hc.mul_pow, ← zpow_natCast, ← zpow_natCast (y ^ b), ← zpow_mul, ← zpow_mul,
      show a * ((q * p : ℕ) : ℤ) = (p : ℤ) * (a * q) by push_cast; ring,
      show b * ((q * p : ℕ) : ℤ) = (q : ℤ) * (b * p) by push_cast; ring,
      zpow_mul z (p : ℤ), zpow_mul y (q : ℤ), zpow_natCast, zpow_natCast, hzx, hyx, ← zpow_add, hab, zpow_one]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(hK j _ (pow_mem hy _)).2 ⟨y ^ p, pow_mem hy _, by rw [← pow_mul, mul_comm]⟩,
      (hK' j _ (pow_mem hy _)).2 ⟨y ^ q, pow_mem hy _, by rw [← pow_mul]⟩⟩

end Group
