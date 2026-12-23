/-
The cyclic order of intervals on circles.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The cyclic order of intervals on circles

Finitely many disjoint closed intervals on circles of length `P`, given by intervals of the line
modulo `P`, follow each other in a cyclic order on each circle.

## Main results

* `FurtherProofs.exists_successor`: the next interval.
* `FurtherProofs.exists_pairing`: a transitive permutation is a cyclic order.
-/

open Set Function

namespace FurtherProofs

/-- **The next interval.**  On circles of length `P` disjoint intervals `[l p, u p]` have a cyclic
order: nothing lies between `p` and its successor `ν p`, which comes after `k p` turns, and the
intervals with the gaps after them cover the circles. -/
theorem exists_successor {ι κ : Type*} [Finite ι] {P : ℝ} (hP : 0 < P) {c : ι → κ} {l u : ι → ℝ}
    (hlu : ∀ p, l p ≤ u p)
    (hd : ∀ p q, c p = c q → ∀ s ∈ Icc (l p) (u p), ∀ t ∈ Icc (l q) (u q), ∀ k : ℤ,
      s = t + k * P → p = q ∧ k = 0) :
    ∃ (ν : Equiv.Perm ι) (k : ι → ℤ), (∀ p, c (ν p) = c p ∧ u p < l (ν p) + k p * P ∧
      ∀ q, c q = c p → ∀ t ∈ Icc (l q) (u q), ∀ m : ℤ,
        t + m * P ∉ Ioo (u p) (l (ν p) + k p * P)) ∧
      ∀ p₀ t, ∃ p, ∃ m : ℤ, c p = c p₀ ∧ t + m * P ∈ Ico (l p) (l (ν p) + k p * P) := by
  have key : ∀ p, ∃ (q : ι) (k : ℤ), c q = c p ∧ u p < l q + k * P ∧
      ∀ r, c r = c p → ∀ t ∈ Icc (l r) (u r), ∀ m : ℤ, t + m * P ∉ Ioo (u p) (l q + k * P) := by
    intro p
    obtain ⟨q, hq, hmin⟩ := (toFinite {q | c q = c p}).exists_minimalFor
      (fun q => toIocMod hP (u p) (l q)) _ ⟨p, rfl⟩
    have h0 : l q + ((-toIocDiv hP (u p) (l q) : ℤ) : ℝ) * P = toIocMod hP (u p) (l q) := by
      rw [← self_sub_toIocDiv_zsmul hP (u p) (l q), zsmul_eq_mul]
      push_cast
      ring
    refine ⟨q, -toIocDiv hP (u p) (l q), hq, ?_, fun r hr t ht m hm => ?_⟩
    · rw [h0]
      exact left_lt_toIocMod _ _ _
    · rw [h0] at hm
      have h1 : toIocMod hP (u p) (l q) ≤ toIocMod hP (u p) (l r) :=
        (le_total _ _).elim id fun h => hmin hr h
      rcases lt_or_ge (u p) (l r + m * P) with h2 | h2
      · have h3 : toIocMod hP (u p) (l r) ≤ l r + m * P := by
          have h4 : toIocMod hP (u p) (l r) = toIocMod hP (u p) (l r + m * P) := by
            rw [← zsmul_eq_mul, toIocMod_add_zsmul]
          rw [h4, ← self_sub_toIocDiv_zsmul hP (u p) (l r + m * P), zsmul_eq_mul]
          have h5 : 0 ≤ toIocDiv hP (u p) (l r + m * P) := by
            by_contra h6
            have h7 : toIocDiv hP (u p) (l r + m * P) ≤ -1 := by omega
            have h8 := toIocMod_le_right hP (u p) (l r + m * P)
            rw [← self_sub_toIocDiv_zsmul hP (u p) (l r + m * P), zsmul_eq_mul] at h8
            have h9 : ((toIocDiv hP (u p) (l r + m * P) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h7
            nlinarith
          have h6 : (0 : ℝ) ≤ ((toIocDiv hP (u p) (l r + m * P) : ℤ) : ℝ) := by exact_mod_cast h5
          nlinarith
        linarith [hm.2, ht.1]
      · obtain ⟨rfl, rfl⟩ := hd p r hr.symm (u p) ⟨hlu p, le_rfl⟩ (u p - m * P)
          ⟨by linarith, by linarith [hm.1, ht.2]⟩ m (by ring)
        simp only [Int.cast_zero, zero_mul, add_zero] at hm
        linarith [hm.1, ht.2]
  choose ν k hc hν hk using key
  have hinj : Injective ν := by
    have main : ∀ p p', ν p = ν p' → u p - k p * P ≤ u p' - k p' * P → p = p' := by
      intro p p' h h1
      have hcc : c p' = c p := by rw [← hc p, ← hc p', h]
      rcases h1.lt_or_eq with h2 | h2
      · refine absurd ?_ (hk p p' hcc (u p') ⟨hlu p', le_rfl⟩ (k p - k p'))
        have h3 := hν p'
        rw [← h] at h3
        push_cast
        exact ⟨by linarith, by linarith⟩
      · exact (hd p p' hcc.symm (u p) ⟨hlu p, le_rfl⟩ (u p') ⟨hlu p', le_rfl⟩ (k p - k p')
          (by push_cast; linarith)).1
    intro p p' h
    exact (le_total _ _).elim (main p p' h) fun h1 => (main p' p h.symm h1).symm
  refine ⟨Equiv.ofBijective ν (Finite.injective_iff_bijective.1 hinj), k,
    fun p => ⟨hc p, hν p, hk p⟩, fun p₀ t => ?_⟩
  obtain ⟨p, hp, hmin⟩ := (toFinite {q | c q = c p₀}).exists_minimalFor
    (fun q => toIcoMod hP 0 (t - l q)) _ ⟨p₀, rfl⟩
  have h0 : ∀ q, toIcoMod hP 0 (t - l q) = t - l q - toIcoDiv hP 0 (t - l q) * P := fun q => by
    rw [← self_sub_toIcoDiv_zsmul hP 0 (t - l q), zsmul_eq_mul]
  refine ⟨p, -toIcoDiv hP 0 (t - l p), hp, ?_, ?_⟩
  · have h1 := left_le_toIcoMod hP 0 (t - l p)
    rw [h0] at h1
    push_cast
    linarith
  · by_contra! h1
    simp only [Equiv.ofBijective_apply] at h1
    have h2 := hν p
    have h3 : toIcoMod hP 0 (t - l (ν p)) =
        t - l (ν p) - (k p + toIcoDiv hP 0 (t - l p) : ℤ) * P := by
      refine (toIcoMod_eq_iff hP).2 ⟨⟨?_, ?_⟩, k p + toIcoDiv hP 0 (t - l p), ?_⟩
      · push_cast at h1 ⊢
        linarith
      · have h4 := toIcoMod_lt_right hP 0 (t - l p)
        rw [h0] at h4
        push_cast
        linarith [hlu p]
      · rw [zsmul_eq_mul]
        ring
    have h4 : toIcoMod hP 0 (t - l p) ≤ toIcoMod hP 0 (t - l (ν p)) :=
      (le_total _ _).elim id fun h => hmin ((hc p).trans hp) h
    rw [h3, h0 p] at h4
    push_cast at h4
    linarith [hlu p]

/-- **A transitive permutation is a cyclic order.** -/
theorem exists_pairing {d : ℕ} (hd : 0 < d) (τ : Equiv.Perm (Fin d × Bool))
    (h : ∀ S : Set (Fin d × Bool), S.Nonempty → τ '' S = S → S = univ) :
    ∃ e : Fin d × Bool → Fin (2 * d), Injective e ∧
      ∀ p, (e (τ p) : ℕ) = (e p + 1) % (2 * d) := by
  have hcard : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    simp [mul_comm]
  set p₀ : Fin d × Bool := (⟨0, hd⟩, true)
  have hc : τ.IsCycleOn ((Finset.univ : Finset (Fin d × Bool)) : Set (Fin d × Bool)) := by
    have h1 : {p | τ.SameCycle p₀ p} = univ := h _ ⟨p₀, .refl _ _⟩ (by
      ext p
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq.apply_right
      · exact fun hp => ⟨τ.symm p, by simpa using hp, by simp⟩)
    refine ⟨by simp [bijOn_univ], fun p _ q _ => ?_⟩
    have hp : p ∈ {p | τ.SameCycle p₀ p} := h1 ▸ mem_univ _
    have hq : q ∈ {p | τ.SameCycle p₀ p} := h1 ▸ mem_univ _
    exact hp.symm.trans hq
  choose n hn hn' using fun p => hc.exists_pow_eq (Finset.mem_univ p₀) (Finset.mem_univ p)
  rw [hcard] at hn
  refine ⟨fun p => ⟨n p, hn p⟩, fun p q hpq => ?_, fun p => ?_⟩
  · rw [← hn' p, ← hn' q, Fin.mk.inj_iff.1 hpq]
  · have h1 : (τ ^ n (τ p)) p₀ = (τ ^ (n p + 1)) p₀ := by
      rw [hn', pow_succ', Equiv.Perm.mul_apply, hn']
    have h2 := (hc.pow_apply_eq_pow_apply (Finset.mem_univ p₀)).1 h1
    rw [hcard] at h2
    exact (Nat.mod_eq_of_lt (hn _)).symm.trans h2

end FurtherProofs
