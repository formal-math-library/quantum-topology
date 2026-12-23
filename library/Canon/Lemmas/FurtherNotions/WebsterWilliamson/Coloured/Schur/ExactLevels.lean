import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.SmallParts

/-!
# Exact sequences of classes with support for all levels

Let a bundle of rank `c` be a sum of line bundles with Chern classes `x 0, …, x (c - 1)`. For every
level `n`, consider the classes that are symmetric in the first `n` of them, and a group of such
classes with support where these `n` line bundles lie in the kernel of a map of constant rank
`ρ < c`. The highest coefficients of the powers of `x n` are maps from the level `n + 1` to the
level `n`. The sequence of these maps is exact.

## Main definitions

* `WebsterWilliamson.Schur.IsSchurSystem`: the properties of the classes for all levels.
* `WebsterWilliamson.Schur.IsLevelSystem`: the properties of the classes with support.

## Main results

* `WebsterWilliamson.Schur.IsLevelSystem.surjective`, `WebsterWilliamson.Schur.IsLevelSystem.exact`,
  `WebsterWilliamson.Schur.IsLevelSystem.injective_last`: the sequence is exact.
-/

open JacobiTrudi Finset

namespace WebsterWilliamson.Schur

variable {S N M₀ : Type*} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup M₀]

/-- Groups `Q n` of classes for all levels `n ≤ c`. Those of level `n` have a basis of Schur
functions of `x 0, …, x (n - 1)`, with coefficients from the group `M₀`. On a common refinement of
the levels `n` and `n + 1`, the powers of `x n` are a basis over both of them. -/
structure IsSchurSystem (c : ℕ) (x : ℕ → S) (G : M₀ →+ N) (Q : ℕ → AddSubgroup N) : Prop where
  completeHom_smul_mem {n : ℕ} (hn : n ≤ c) (k : ℕ) {v : N} (hv : v ∈ Q n) :
    completeHom (fun j : Fin n ↦ x j) k • v ∈ Q n
  map_mem {n : ℕ} (hn : n ≤ c) (y : M₀) : G y ∈ Q n
  injective_schurSum {n : ℕ} (hn : n ≤ c) :
    Function.Injective (schurSum G c fun j : Fin n ↦ x j)
  exists_schurSum_eq {n : ℕ} (hn : n ≤ c) {v : N} (hv : v ∈ Q n) :
    ∃ f, schurSum G c (fun j : Fin n ↦ x j) f = v
  eq_zero {n : ℕ} (hn : n < c) {t : Fin (c - n) → N} (ht : ∀ e, t e ∈ Q n)
    (h : ∑ e : Fin (c - n), x n ^ (e : ℕ) • t e = 0) (e : Fin (c - n)) : t e = 0
  eq_zero' {n : ℕ} (hn : n < c) {t : Fin (n + 1) → N} (ht : ∀ e, t e ∈ Q (n + 1))
    (h : ∑ e : Fin (n + 1), x n ^ (e : ℕ) • t e = 0) (e : Fin (n + 1)) : t e = 0

/-- Groups `E n` of classes with support for all levels `n ≤ c`, with the classes `Q n` without a
condition on the support and with maps `d n` between neighbouring levels. The support for the level
`n + 1` is a part of the one for the level `n`, and off this part the first `ρ` powers of `x n` are
enough. -/
structure IsLevelSystem (c ρ : ℕ) (x : ℕ → S) (G : M₀ →+ N) (Q : ℕ → AddSubgroup N)
    {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] (φ : ∀ n, E n →+ N) (d : ∀ n, E (n + 1) →+ E n) :
    Prop extends IsSchurSystem c x G Q where
  mem {n : ℕ} (hn : n ≤ c) (u : E n) : φ n u ∈ Q n
  injective : Function.Injective (φ 0)
  exists_coefficient {n : ℕ} (hn : n < c) (u : E (n + 1)) : ∃ a : Fin (c - n) → E n,
    φ (n + 1) u = ∑ e : Fin (c - n), x n ^ (e : ℕ) • φ n (a e) ∧
      (∀ e : Fin (c - n), (e : ℕ) + n + 1 = c → a e = d n u) ∧
        ((∀ e : Fin (c - n), ρ ≤ e → a e = 0) → u = 0)
  exists_support {n : ℕ} (hn : n < c) (y : E n) : ∃ (w : Fin (n + 1) → E (n + 1)) (v : Fin ρ → E n),
    x n ^ (c - 1) • φ n y = ∑ e : Fin (n + 1), x n ^ (e : ℕ) • φ (n + 1) (w e) +
      ∑ i : Fin ρ, x n ^ (i : ℕ) • φ n (v i)

namespace IsLevelSystem

variable {c ρ : ℕ} {x : ℕ → S} {G : M₀ →+ N} {Q : ℕ → AddSubgroup N} {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] {φ : ∀ n, E n →+ N} {d : ∀ n, E (n + 1) →+ E n}
  (h : IsLevelSystem c ρ x G Q φ d) {n : ℕ}

include h

/-- The classes with support contain no combinations of Schur functions with small parts. -/
theorem eq_zero_of_mem_smallSchur (hn : n ≤ c) {u : E n}
    (hu : φ n u ∈ smallSchur G c ρ fun j : Fin n ↦ x j) : u = 0 := by
  induction n with
  | zero =>
    obtain ⟨f, hf, hf'⟩ := mem_smallSchur.1 hu
    obtain rfl : f = 0 := funext fun b ↦ hf b fun j ↦ j.elim0
    exact h.injective (by rw [← hf', map_zero, map_zero])
  | succ n ih =>
    have hn' : n < c := hn
    obtain ⟨a, ha, -, ha'⟩ := h.exists_coefficient hn' u
    refine ha' fun e he ↦ Schur.eq_zero_of_mem_smallSchur (x := fun j : Fin (n + 1) ↦ x j) hn'
      (fun k v hv ↦ h.completeHom_smul_mem hn'.le k hv) (h.map_mem hn'.le)
      (fun t ht ht' ↦ h.eq_zero hn' ht ht') (h.injective_schurSum hn'.le) (h.mem hn'.le)
      (fun u hu ↦ ih hn'.le hu) (v := a) (ha ▸ hu) e he

/-- The coordinates of a class with support for the next level. -/
theorem raise_eq_zero (hn : n < c) {u : E (n + 1)} (hu : d n u = 0) {f : Box (n + 1) c → M₀}
    (hf : schurSum G c (fun j : Fin (n + 1) ↦ x j) f = φ (n + 1) u) : raise hn f = 0 := by
  obtain ⟨a, ha, ha', -⟩ := h.exists_coefficient hn u
  obtain ⟨t, ht, hft, htop⟩ := Schur.exists_schurSum_eq (x := fun j : Fin (n + 1) ↦ x j) hn
    (fun k v hv ↦ h.completeHom_smul_mem hn.le k hv) (h.map_mem hn.le) f
  have h₁ := h.eq_zero hn (t := fun e ↦ φ n (a e) - t e)
    (fun e ↦ sub_mem (h.mem hn.le _) (ht e)) (by
      simp only [smul_sub, sum_sub_distrib]
      exact sub_eq_zero.2 (ha.symm.trans (hf.symm.trans hft))) ⟨c - n - 1, by omega⟩
  rw [ha' _ (by simp only; omega), hu, map_zero, zero_sub, neg_eq_zero,
    htop _ fun b hb ↦ absurd hb (by simp only; omega)] at h₁
  refine h.injective_schurSum hn.le (.trans ?_ (map_zero _).symm)
  rw [← sum_single_tail]
  exact h₁

/-- The sequence is exact at the largest level. -/
theorem injective_last (hn : n + 1 = c) : Function.Injective (d n) :=
  (injective_iff_map_eq_zero _).2 fun u hu ↦ by
    have hn' : n < c := by omega
    obtain ⟨f, hf⟩ := h.exists_schurSum_eq hn.le (h.mem hn.le u)
    obtain rfl : f = 0 := raise_injective hn' hn
      ((h.raise_eq_zero hn' hu hf).trans ((raise_eq_zero_iff hn').2 fun _ _ ↦ rfl).symm)
    refine h.eq_zero_of_mem_smallSchur hn.le ?_
    rw [← hf, map_zero]
    exact zero_mem _

/-- A class with support comes from the next level, if it has no Schur functions with the largest
possible part. -/
theorem exists_eq (hρ : ρ < c) (hn : n < c) {y : E n} {f : Box n c → M₀}
    (hf : ∀ b : Box n c, ∀ j, b.1 j = Fin.last _ → f b = 0)
    (hy : schurSum G c (fun j : Fin n ↦ x j) f = φ n y) : ∃ u, d n u = y := by
  obtain ⟨w, v, hw⟩ := h.exists_support hn y
  obtain ⟨a, ha, ha', -⟩ := h.exists_coefficient hn (w (Fin.last n))
  refine ⟨w (Fin.last n), (ha' ⟨c - n - 1, by omega⟩ (by simp only; omega)).symm.trans ?_⟩
  exact last_eq_of_pow_smul_eq (x := fun j : Fin (n + 1) ↦ x j) hn
    (fun k v hv ↦ h.completeHom_smul_mem hn.le k hv) (h.map_mem hn.le)
    (fun k v hv ↦ h.completeHom_smul_mem hn k hv) (h.map_mem hn)
    (fun t ht ht' ↦ h.eq_zero hn ht ht') (fun t ht ht' ↦ h.eq_zero' hn ht ht') hρ
    (fun u ↦ h.exists_schurSum_eq hn.le (h.mem hn.le u)) (h.mem hn.le) (h.mem hn)
    (fun u hu ↦ h.eq_zero_of_mem_smallSchur hn.le hu) hf hy hw ha

/-- The sequence is exact at the level zero. -/
theorem surjective (hρ : ρ < c) : Function.Surjective (d 0) := fun y ↦ by
  obtain ⟨f, hf⟩ := h.exists_schurSum_eq (Nat.zero_le c) (h.mem (Nat.zero_le c) y)
  exact h.exists_eq hρ (Nat.zero_lt_of_lt hρ) (fun _ j ↦ j.elim0) hf

/-- The sequence is exact at the other levels. -/
theorem exact (hρ : ρ < c) (hn : n + 1 < c) {y : E (n + 1)} (hy : d n y = 0) :
    ∃ u, d (n + 1) u = y := by
  obtain ⟨f, hf⟩ := h.exists_schurSum_eq hn.le (h.mem hn.le y)
  have hn' : n < c := by omega
  refine h.exists_eq hρ hn ((exists_raise_eq_iff hn).1 ((raise_exact hn' hn f).1 ?_)) hf
  exact h.raise_eq_zero hn' hy hf

end IsLevelSystem

end WebsterWilliamson.Schur
