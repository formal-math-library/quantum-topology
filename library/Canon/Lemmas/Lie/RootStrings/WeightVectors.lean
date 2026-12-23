import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Hom
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Weight vectors and derivations

An additive endomorphism `E` of a module lies over an additive endomorphism `δ` of the ring when
`E (s • x) = δ s • x + s • E x`. This file has what is needed about subgroups stable under such
endomorphisms: they contain the weight components of their elements, and minimal primes of stable
ideals are stable.
-/

open AddSubgroup

namespace RootStrings

section Power

variable {V : Type*} [AddCommGroup V] (E : AddMonoid.End V)

theorem pow_succ_apply (k : ℕ) (x : V) : (E ^ (k + 1)) x = (E ^ k) (E x) := by
  rw [pow_succ]
  rfl

theorem pow_succ_apply' (k : ℕ) (x : V) : (E ^ (k + 1)) x = E ((E ^ k) x) := by
  rw [pow_succ']
  rfl

theorem commutator_apply (E' : AddMonoid.End V) (x : V) :
    (E * E' - E' * E) x = E (E' x) - E' (E x) := rfl

variable {E} in
theorem exists_pow_add_eq_zero {x y : V} (hx : ∃ k : ℕ, (E ^ k) x = 0)
    (hy : ∃ k : ℕ, (E ^ k) y = 0) : ∃ k : ℕ, (E ^ k) (x + y) = 0 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have h (a b : ℕ) (z : V) (hz : (E ^ b) z = 0) : (E ^ (a + b)) z = 0 := by
    induction a with
    | zero => rwa [zero_add]
    | succ a ih => rw [Nat.add_right_comm, pow_succ_apply', ih, map_zero]
  exact ⟨k + l, by rw [map_add, h k l y hl, add_comm k, h l k x hk, add_zero]⟩

end Power

section Over

variable {S Q : Type*} [Ring S] [AddCommGroup Q] [Module S Q]

/-- The Leibniz rule for an endomorphism of a module over an endomorphism of the ring. -/
def IsOver (δ : AddMonoid.End S) (E : AddMonoid.End Q) : Prop :=
  ∀ s x, E (s • x) = δ s • x + s • E x

/-- A product is killed by a power that is smaller than the sum of the exponents. -/
theorem IsOver.pow_smul_eq_zero {δ : AddMonoid.End S} {E : AddMonoid.End Q} (hE : IsOver δ E)
    (p : ℕ) : ∀ (q : ℕ) (s : S) (x : Q), (δ ^ p) s = 0 → (E ^ q) x = 0 →
      (E ^ (p + q - 1)) (s • x) = 0 := by
  induction p with
  | zero =>
    intro q s x hs _
    rw [show s = 0 from hs, zero_smul, map_zero]
  | succ p ihp =>
    intro q
    induction q with
    | zero =>
      intro s x _ hx
      rw [show x = 0 from hx, smul_zero, map_zero]
    | succ q ihq =>
      intro s x hs hx
      have h1 := ihp (q + 1) (δ s) x (by rwa [pow_succ] at hs) hx
      have h2 := ihq s (E x) hs (by rwa [pow_succ] at hx)
      rw [show p + (q + 1) - 1 = p + q by omega] at h1
      rw [show p + 1 + q - 1 = p + q by omega] at h2
      rw [show p + 1 + (q + 1) - 1 = p + q + 1 by omega, pow_succ]
      show (E ^ (p + q)) (E (s • x)) = 0
      rw [hE, map_add, h1, h2, add_zero]

end Over

section Weight

variable {V : Type*} [AddCommGroup V] {η : AddMonoid.End V} {p p' : AddSubgroup V}

/-- A stable subgroup contains the weight components of its elements. -/
theorem mem_of_sum_mem (hp : ∀ (n : ℤ) x, n ≠ 0 → n • x ∈ p → x ∈ p) (hη : ∀ x ∈ p, η x ∈ p)
    (s : Finset ℤ) : ∀ x : ℤ → V, (∀ c ∈ s, η (x c) = c • x c) → ∑ c ∈ s, x c ∈ p →
      ∀ c ∈ s, x c ∈ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    intro x hx hsum
    rw [Finset.sum_insert ha] at hsum
    have h1 : ∑ c ∈ s, (c - a) • x c ∈ p := by
      have h2 := sub_mem (hη _ hsum) (p.zsmul_mem hsum a)
      rw [map_add, map_sum, hx a (Finset.mem_insert_self _ _),
        Finset.sum_congr rfl fun c hc => hx c (Finset.mem_insert_of_mem hc), smul_add,
        Finset.smul_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h2
      simpa only [sub_smul] using h2
    have h3 := ih (fun c => (c - a) • x c) (fun c hc => by
      rw [map_zsmul, hx c (Finset.mem_insert_of_mem hc), smul_comm]) h1
    have h4 : ∀ c ∈ s, x c ∈ p := fun c hc =>
      hp (c - a) _ (sub_ne_zero.2 fun h => ha (h ▸ hc)) (h3 c hc)
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact (add_mem_cancel_right (sum_mem h4)).1 hsum
    · exact h4 c hc

/-- An element of the span of a family of subgroups is a finite sum of elements of different
members. -/
theorem exists_sum_eq_of_forall_mem {W : ℤ → AddSubgroup V} {x : V}
    (hx : x ∈ closure {v | ∃ c, v ∈ W c}) :
    ∃ (s : Finset ℤ) (y : ℤ → V), (∀ c, y c ∈ W c) ∧ (∀ c ∉ s, y c = 0) ∧ x = ∑ c ∈ s, y c := by
  classical
  induction hx using closure_induction with
  | mem v hv =>
    obtain ⟨c, hc⟩ := hv
    refine ⟨{c}, Pi.single c v, fun d => ?_, fun d hd => by simp_all, by simp⟩
    rcases eq_or_ne d c with rfl | h
    · simpa using hc
    · simp [h]
  | zero => exact ⟨∅, 0, by simp, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, y, hy, hy0, rfl⟩ := ha
    obtain ⟨t, z, hz, hz0, rfl⟩ := hb
    refine ⟨s ∪ t, y + z, fun c => add_mem (hy c) (hz c), fun c hc => ?_, ?_⟩
    · rw [Finset.notMem_union] at hc
      rw [Pi.add_apply, hy0 c hc.1, hz0 c hc.2, add_zero]
    · rw [Finset.sum_subset Finset.subset_union_left fun c _ hc => hy0 c hc,
        Finset.sum_subset Finset.subset_union_right fun c _ hc => hz0 c hc,
        ← Finset.sum_add_distrib]
      rfl
  | neg a _ ha =>
    obtain ⟨s, y, hy, hy0, rfl⟩ := ha
    exact ⟨s, -y, fun c => neg_mem (hy c), fun c hc => by simp [hy0 c hc], by simp⟩

/-- An element of the span of the weight vectors is a finite sum of weight vectors with different
weights. -/
theorem exists_sum_eq {x : V} (hx : x ∈ closure {v | ∃ c : ℤ, η v = c • v}) :
    ∃ (s : Finset ℤ) (y : ℤ → V), (∀ c, η (y c) = c • y c) ∧ (∀ c ∉ s, y c = 0) ∧
      x = ∑ c ∈ s, y c :=
  exists_sum_eq_of_forall_mem (W := fun c =>
    { carrier := {v | η v = c • v}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw => by
        show η (v + w) = c • (v + w)
        rw [map_add, smul_add, show η v = c • v from hv, show η w = c • w from hw]
      neg_mem' := fun {v} hv => by
        show η (-v) = c • -v
        rw [map_neg, smul_neg, show η v = c • v from hv] }) hx

/-- A stable subgroup not contained in another one has a weight vector outside it. -/
theorem exists_weight_notMem (hp : ∀ (n : ℤ) x, n ≠ 0 → n • x ∈ p → x ∈ p)
    (hη : ∀ x ∈ p, η x ∈ p) {x : V} (hx : x ∈ closure {v | ∃ c : ℤ, η v = c • v}) (hxp : x ∈ p)
    (hxp' : x ∉ p') : ∃ v ∈ p, v ∉ p' ∧ ∃ c : ℤ, η v = c • v := by
  obtain ⟨s, y, hy, -, rfl⟩ := exists_sum_eq hx
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ s, y c ∉ p' := by
    by_contra h
    push Not at h
    exact hxp' (sum_mem h)
  exact ⟨y c, mem_of_sum_mem hp hη s y (fun c _ => hy c) hxp c hc, hc', c, hy c⟩

end Weight

section Prime

variable {S : Type*} [CommRing S]

/-- An element of a minimal prime over an ideal has a power that is multiplied into the ideal by
an element outside the prime. -/
theorem exists_mul_pow_mem {J p : Ideal S} (hp : p ∈ J.minimalPrimes) {x : S} (hx : x ∈ p) :
    ∃ s ∉ p, ∃ n : ℕ, s * x ^ n ∈ J := by
  have := hp.isPrime
  by_contra! h
  obtain ⟨q, hq, hJq, hdisj⟩ := J.exists_le_prime_disjoint (p.primeCompl ⊔ Submonoid.powers x) <| by
    rw [Set.disjoint_left]
    intro t ht ht'
    obtain ⟨s, hs, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 ht'
    exact h s hs n ht
  have hqp : q ≤ p := fun t ht => by
    by_contra htp
    exact Set.disjoint_left.1 hdisj ht (Submonoid.mem_sup_left htp)
  exact Set.disjoint_left.1 hdisj (hp.2 ⟨hq, hJq⟩ hqp hx)
    (Submonoid.mem_sup_right (Submonoid.mem_powers x))

variable [Algebra ℚ S]

/-- Over a rational algebra, submodules have no torsion in the quotient. -/
theorem mem_of_zsmul_mem {Q : Type*} [AddCommGroup Q] [Module S Q] (N : Submodule S Q) {n : ℤ}
    {x : Q} (hn : n ≠ 0) (h : n • x ∈ N) : x ∈ N := by
  have h1 := N.smul_mem (algebraMap ℚ S (n : ℚ)⁻¹) h
  rwa [← Int.cast_smul_eq_zsmul S n x, smul_smul, ← map_intCast (algebraMap ℚ S), ← map_mul,
    inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), map_one, one_smul] at h1

/-- A minimal prime over an ideal stable under a derivation is stable. -/
theorem apply_mem_of_mem_minimalPrimes {δ : AddMonoid.End S} (hδ : IsOver δ δ) {J p : Ideal S}
    (hJ : ∀ s ∈ J, δ s ∈ J) (hp : p ∈ J.minimalPrimes) {x : S} (hx : x ∈ p) : δ x ∈ p := by
  have := hp.isPrime
  have hpow : ∀ n : ℕ, δ (x ^ (n + 1)) = (n + 1 : ℤ) • (δ x * x ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← smul_eq_mul, hδ, ih]
      simp only [smul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
  by_contra hδx
  obtain ⟨s, hs, n, hn⟩ := exists_mul_pow_mem hp hx
  induction n generalizing s with
  | zero => exact hs (hp.1.2 (by simpa using hn))
  | succ n ih =>
    refine ih (s * (s * δ x)) (fun h => ?_) (mem_of_zsmul_mem J (n := n + 1) (by omega) ?_)
    · exact (this.mem_or_mem h).elim hs fun h => (this.mem_or_mem h).elim hs hδx
    · have h1 := J.sub_mem (J.mul_mem_left s (hJ _ hn)) (J.mul_mem_left (δ s) hn)
      rw [← smul_eq_mul s (x ^ (n + 1)), hδ, hpow] at h1
      simp only [smul_eq_mul, zsmul_eq_mul] at h1 ⊢
      convert h1 using 1
      ring

end Prime

end RootStrings
