/-
Linear maps out of an enveloping algebra over an adic ring are determined by a few powers.
-/
import Canon.Lemmas.Lie.EnvelopingPowerSpan
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Powers in the enveloping algebra over an adic ring

Let `x` be an element of a commutative `ℚ`-algebra `K` and let `L` be a Lie algebra over `K`.  If
the elements `c v` represent all classes of `L` modulo `x`, then the powers `(c v) ^ m` span `U(L)`
modulo `x`.  So a linear map from `U(L)` to an `x`-adically separated module is determined by its
values at these powers.

## Main results

* `FurtherTheorems.EtingofKazhdan.env_hom_ext_of_pow`: linear maps that agree at the powers are equal.
-/

open UniversalEnvelopingAlgebra (ι)

namespace FurtherTheorems.EtingofKazhdan

variable {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- Powers of congruent elements are congruent. -/
theorem exists_pow_add_smul {A : Type*} [Ring A] [Algebra K A] (x : K) (a b : A) (m : ℕ) :
    ∃ c, (a + x • b) ^ m = a ^ m + x • c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * a + (a ^ m + x • c) * b, ?_⟩
    rw [pow_succ, hc, pow_succ, mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm,
      add_assoc]

variable [Algebra ℚ K] (x : K) {c : V → L} (hc : ∀ y : L, ∃ v z, y = c v + x • z)

include hc in
/-- Modulo `x`, the enveloping algebra is spanned by the powers of representatives of the elements
of the Lie algebra modulo `x`. -/
theorem exists_mem_span_pow_add_smul (a : UniversalEnvelopingAlgebra K L) :
    ∃ b ∈ Submodule.span K (Set.range fun p : V × ℕ => ι K (c p.1) ^ p.2), ∃ z,
      a = b + x • z := by
  have ha : a ∈ Submodule.span K (Set.range fun p : L × ℕ => ι K p.1 ^ p.2) := by
    rw [UniversalEnvelopingAlgebra.span_range_ι_pow]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨y, m⟩, rfl⟩ := ha
    obtain ⟨v, z, rfl⟩ := hc y
    obtain ⟨t, ht⟩ := exists_pow_add_smul x (ι K (c v)) (ι K z) m
    refine ⟨_, Submodule.subset_span ⟨(v, m), rfl⟩, t, ?_⟩
    dsimp only
    rw [← ht, map_add, map_smul]
  | zero => exact ⟨0, zero_mem _, 0, by simp⟩
  | add a a' _ _ ih ih' =>
    obtain ⟨b, hb, z, rfl⟩ := ih
    obtain ⟨b', hb', z', rfl⟩ := ih'
    exact ⟨b + b', add_mem hb hb', z + z', by rw [smul_add]; abel⟩
  | smul r a _ ih =>
    obtain ⟨b, hb, z, rfl⟩ := ih
    exact ⟨r • b, Submodule.smul_mem _ r hb, r • z, by rw [smul_add, smul_comm r x]⟩

include hc in
/-- A linear map from the enveloping algebra to an `x`-adically separated module is determined by
its values at the powers of representatives of the elements of the Lie algebra modulo `x`. -/
theorem env_hom_ext_of_pow {M : Type*} [AddCommGroup M] [Module K M]
    [IsHausdorff (Ideal.span {x}) M] {F G : UniversalEnvelopingAlgebra K L →ₗ[K] M}
    (h : ∀ v m, F (ι K (c v) ^ m) = G (ι K (c v) ^ m)) : F = G := by
  have h1 : ∀ (n : ℕ) (a : UniversalEnvelopingAlgebra K L), ∃ m, F a - G a = x ^ n • m := by
    intro n
    induction n with
    | zero => exact fun a => ⟨F a - G a, by simp⟩
    | succ n ih =>
      intro a
      obtain ⟨b, hb, z, rfl⟩ := exists_mem_span_pow_add_smul x hc a
      have hb' : F b = G b := by
        refine LinearMap.eqOn_span (f := F) (g := G) ?_ hb
        rintro _ ⟨p, rfl⟩
        exact h p.1 p.2
      obtain ⟨m, hm⟩ := ih z
      refine ⟨m, ?_⟩
      rw [map_add, map_add, hb', add_sub_add_left_eq_sub, map_smul, map_smul, ← smul_sub, hm,
        smul_smul, pow_succ']
  refine LinearMap.ext fun a => sub_eq_zero.mp (IsHausdorff.haus ‹_› _ fun n => ?_)
  obtain ⟨m, hm⟩ := h1 n a
  rw [SModEq.zero, hm, Ideal.span_singleton_pow]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

end FurtherTheorems.EtingofKazhdan
