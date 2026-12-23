import Canon.Lemmas.FloerLinks.Webster.WordFiltration
import Canon.Lemmas.KLR.Positivity.RedStrandQuotient
import Canon.KLR.ViolatedDiagram

/-!
# Descents of reduced words beside red strands

A reduced word can be changed modulo shorter words so that it begins, or ends, with any descent of
its permutation. The red strands keep their order, so a permutation that matches two sequences
with red strands takes each red position to one, and a crossing moves only the red strands that
stand in its two positions.

## Main results

* `exists_descent`: where a permutation loses, it has a descent.
* `exists_tauWord_sub_mul_tau_mem`, `exists_tauWord_sub_tau_mul_mem`: peeling a descent.
* `exists_gen_imageCross`: a crossing read among red strands is zero or a generating diagram.
-/

universe u v

open Garside.Perm (invCount)

namespace FloerLinks.Webster

open KLRAlgebra

/-- Where a permutation rises less than the identity it has a descent. -/
theorem exists_descent {N : ℕ} (v : Equiv.Perm (Fin N)) {p q : Fin N} (hpq : p ≤ q)
    (h : (v q : ℕ) < v p + (q - p : ℕ)) :
    ∃ c d : Fin N, (d : ℕ) = c + 1 ∧ p ≤ c ∧ d ≤ q ∧ v d < v c := by
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  have key : ∀ j (hj : (p : ℕ) + j ≤ q), (v p : ℕ) + j ≤ v ⟨p + j, by omega⟩ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := Fin.le_def.1 (hno ⟨p + j, by omega⟩ ⟨p + (j + 1), by omega⟩
        (by simp only; omega) (Fin.le_def.2 (by simp)) (Fin.le_def.2 hj))
      have h3 : (v ⟨p + j, by omega⟩ : ℕ) ≠ v ⟨p + (j + 1), by omega⟩ := fun e => by
        have := congrArg Fin.val (v.injective (Fin.ext e))
        simp only at this
        omega
      omega
  have h1 := key (q - p : ℕ) (by have := Fin.le_def.1 hpq; omega)
  have e : (⟨p + (q - p : ℕ), by omega⟩ : Fin N) = q :=
    Fin.ext (by have := Fin.le_def.1 hpq; simp only; omega)
  rw [e] at h1
  omega

/-- A permutation with an inversion has a descent. -/
theorem exists_descent_of_invCount_pos {N : ℕ} (v : Equiv.Perm (Fin N)) (h : 0 < invCount v) :
    ∃ c d : Fin N, (d : ℕ) = c + 1 ∧ v d < v c := by
  obtain ⟨⟨p, q⟩, hpq⟩ := Finset.card_pos.1 h
  rw [Garside.Perm.mem_inversions] at hpq
  obtain ⟨c, d, h1, -, -, h2⟩ := exists_descent v hpq.1.le
    (by have := Fin.lt_def.1 hpq.2; omega)
  exact ⟨c, d, h1, h2⟩

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- A descent at the bottom is the last letter of the word, up to shorter words. -/
theorem exists_tauWord_sub_mul_tau_mem {u : List ℕ}
    (hu : invCount (wordPerm (Multiset.card ν) u) = u.length) {c : Fin (Multiset.card ν - 1)}
    (h : wordPerm (Multiset.card ν) u (hi c) < wordPerm (Multiset.card ν) u (lo c)) :
    ∃ r : List ℕ, r.length + 1 = u.length ∧
      invCount (wordPerm (Multiset.card ν) r) = r.length ∧
      wordPerm (Multiset.card ν) r =
        wordPerm (Multiset.card ν) u * Equiv.swap (lo c) (hi c) ∧
      tauWord Q u - tauWord Q r * tau Q ν c ∈ wordSpan Q ν (u.length - 1) := by
  set v := wordPerm (Multiset.card ν) u with hv
  have h1 : invCount v = invCount (v * Equiv.swap (lo c) (hi c)) + 1 := by
    have h2 := invCount_swap_mul_of_lt (a := lo c) (b := hi c) rfl
      (Equiv.swap (lo c) (hi c) * v⁻¹) (by
        change v (Equiv.swap (lo c) (hi c) (lo c)) < v (Equiv.swap (lo c) (hi c) (hi c))
        rwa [Equiv.swap_apply_left, Equiv.swap_apply_right])
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul, Garside.Perm.invCount_inv,
      ← Garside.Perm.invCount_inv (Equiv.swap (lo c) (hi c) * v⁻¹), mul_inv_rev, inv_inv,
      Equiv.swap_inv] at h2
    exact h2
  refine ⟨permWord (v * Equiv.swap (lo c) (hi c)), ?_, ?_, wordPerm_permWord _, ?_⟩
  · rw [length_permWord, ← hu, h1]
  · rw [wordPerm_permWord, length_permWord]
  · have e : wordPerm (Multiset.card ν) (permWord (v * Equiv.swap (lo c) (hi c)) ++ [(c : ℕ)]) =
        v := by
      rw [wordPerm_append, wordPerm_permWord, wordPerm_cons, wordPerm_nil, mul_one,
        adjSwap_of_lt (by have := c.isLt; omega)]
      exact Equiv.mul_swap_mul_self _ _ v
    have hs := tauWord_sub_mem_wordSpan Q (ν := ν) hu
      (v := permWord (v * Equiv.swap (lo c) (hi c)) ++ [(c : ℕ)])
      (by rw [e, List.length_append, length_permWord, List.length_singleton, h1]) e.symm
    rwa [tauWord_append, tauWord_cons, tauWord_nil, mul_one] at hs

/-- A descent at the top is the first letter of the word, up to shorter words. -/
theorem exists_tauWord_sub_tau_mul_mem {u : List ℕ}
    (hu : invCount (wordPerm (Multiset.card ν) u) = u.length) {c : Fin (Multiset.card ν - 1)}
    (h : (wordPerm (Multiset.card ν) u)⁻¹ (hi c) < (wordPerm (Multiset.card ν) u)⁻¹ (lo c)) :
    ∃ r : List ℕ, r.length + 1 = u.length ∧
      tauWord Q u - tau Q ν c * tauWord Q r ∈ wordSpan Q ν (u.length - 1) := by
  set v := wordPerm (Multiset.card ν) u with hv
  have h1 : invCount v = invCount (Equiv.swap (lo c) (hi c) * v) + 1 := by
    have h2 := invCount_swap_mul_of_lt (a := lo c) (b := hi c) rfl
      (Equiv.swap (lo c) (hi c) * v) (by
        change v⁻¹ (Equiv.swap (lo c) (hi c) (lo c)) < v⁻¹ (Equiv.swap (lo c) (hi c) (hi c))
        rwa [Equiv.swap_apply_left, Equiv.swap_apply_right])
    rwa [← mul_assoc, Equiv.swap_mul_self, one_mul] at h2
  refine ⟨permWord (Equiv.swap (lo c) (hi c) * v), ?_, ?_⟩
  · rw [length_permWord, ← hu, h1]
  · have e : wordPerm (Multiset.card ν) ((c : ℕ) :: permWord (Equiv.swap (lo c) (hi c) * v)) =
        v := by
      rw [wordPerm_cons, wordPerm_permWord, adjSwap_of_lt (by have := c.isLt; omega)]
      exact Equiv.swap_mul_self_mul _ _ v
    have hs := tauWord_sub_mem_wordSpan Q (ν := ν) hu
      (v := (c : ℕ) :: permWord (Equiv.swap (lo c) (hi c) * v))
      (by rw [e, List.length_cons, length_permWord, h1]) e.symm
    rwa [tauWord_cons] at hs

/-- Every element lies in some step of the filtration. -/
theorem exists_mem_wordSpan (x : KLRAlgebra Q ν) : ∃ n, x ∈ wordSpan Q ν n := by
  have hx : x ∈ (⊤ : Submodule k (KLRAlgebra Q ν)) := trivial
  rw [← span_tauWord_permWord] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨⟨v, e, i⟩, rfl⟩ := h
    refine ⟨(permWord v).length, ?_⟩
    dsimp only
    rw [mul_assoc]
    exact tauWord_mul_mem_wordSpan Q le_rfl (mul_mem (list_prod_mem fun y hy => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      exact pow_mem (dotSum_mem_strandSub Q 0 b) _) (idem_mem_strandSub Q 0 i))
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, add_mem (wordSpan_mono Q (le_max_left n m) hn)
      (wordSpan_mono Q (le_max_right n m) hm)⟩
  | smul r x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, Submodule.smul_mem _ r hn⟩

/-- Products of crossings between sequences that their permutation does not match vanish. -/
theorem idem_mul_tauWord_mul_idem_of_ne (u : List ℕ) {i j : Seq ν}
    (h : j ≠ i.comp (wordPerm (Multiset.card ν) u)⁻¹) :
    idem Q j * (tauWord Q u * idem Q i) = 0 := by
  rw [← idem_mul_tauWord_mul_idem Q u i, ← mul_assoc, idem_mul_idem_of_ne Q h, zero_mul]

/-! ### Red strands -/

section Red

open KLR
open KLR.StendhalTriple (allLabels)

variable {l : ℕ} {lam : Fin l → I → ℕ} {s t : StendhalTriple lam ν}

/-- The red strands stand in their order. -/
theorem strandPos_red_lt {m m' : Fin l} (h : m < m') :
    (s.strandPos (Sum.inr m) : ℕ) < s.strandPos (Sum.inr m') := by
  rw [StendhalTriple.strandPos_inr, StendhalTriple.strandPos_inr]
  have := Fin.le_def.1 (s.kappa.monotone h.le)
  have := Fin.lt_def.1 h
  omega

/-- A permutation that matches two sequences takes each red strand to itself. -/
theorem apply_strandPos_red {v : Equiv.Perm (Fin (Multiset.card (allLabels l ν)))}
    (h : t.withRedStrands = s.withRedStrands.comp v⁻¹) (m : Fin l) :
    v (s.strandPos (Sum.inr m)) = t.strandPos (Sum.inr m) := by
  refine t.eq_strandPos_of_red ?_
  rw [h]
  show s.withRedStrands (v⁻¹ (v (s.strandPos (Sum.inr m)))) = _
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, StendhalTriple.withRedStrands_strandPos]
  rfl

/-- Two red strands do not cross. -/
theorem not_red_red_descent {v : Equiv.Perm (Fin (Multiset.card (allLabels l ν)))}
    (h : t.withRedStrands = s.withRedStrands.comp v⁻¹)
    {c : Fin (Multiset.card (allLabels l ν) - 1)} (hd : v (hi c) < v (lo c)) {m m' : Fin l}
    (h1 : s.withRedStrands (lo c) = Sum.inr m) (h2 : s.withRedStrands (hi c) = Sum.inr m') :
    False := by
  have e1 := s.eq_strandPos_of_red h1
  have e2 := s.eq_strandPos_of_red h2
  rw [e1, e2, apply_strandPos_red h, apply_strandPos_red h, Fin.lt_def] at hd
  have h3 : (lo c : ℕ) < hi c := by rw [lo_val, hi_val]; omega
  rw [e1, e2] at h3
  rcases lt_trichotomy m m' with h' | rfl | h'
  · have := strandPos_red_lt (s := t) h'
    omega
  · omega
  · have := strandPos_red_lt (s := s) h'
    omega

variable (lam) in
/-- A crossing read among red strands is zero or a generating diagram, which moves only the red
strands standing in its two positions. -/
theorem exists_gen_imageCross (p : Fin (Multiset.card (allLabels l ν) - 1))
    (i : Seq (allLabels l ν)) :
    StendhalAlgebra.imageCross Q lam p i = 0 ∨ ∃ g : StendhalAlgebra.Gen lam ν,
      StendhalAlgebra.imageCross Q lam p i =
        StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g) ∧
      ∀ m, i (lo p) ≠ Sum.inr m → i (hi p) ≠ Sum.inr m →
        (StendhalAlgebra.genBottom g).kappa m = (StendhalAlgebra.genTop g).kappa m := by
  by_cases hs : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  swap
  · exact Or.inl (StendhalAlgebra.imageCross_eq_zero Q lam p hs)
  obtain ⟨s, rfl⟩ := hs
  rcases s.pos_cases p with ⟨a, h, h1, h2⟩ | ⟨m, t, h, hp⟩ | ⟨m, r, h, hp⟩ | ⟨m, m', h1, h2⟩
  · exact Or.inr ⟨_, StendhalAlgebra.imageCross_black h h1 h2, fun _ _ _ => rfl⟩
  · refine Or.inr ⟨_, StendhalAlgebra.imageCross_up h hp, fun m' hm _ => ?_⟩
    have hne : m' ≠ m := fun e => hm (by
      rw [e, hp, StendhalTriple.withRedStrands_strandPos]; rfl)
    exact (h.2.2 m' hne).symm
  · refine Or.inr ⟨_, StendhalAlgebra.imageCross_down h hp, fun m' _ hm => ?_⟩
    have hne : m' ≠ m := fun e => hm (by
      rw [e, h.hi_eq_red hp, StendhalTriple.withRedStrands_strandPos]; rfl)
    exact h.2.2 m' hne
  · exact Or.inl (StendhalAlgebra.imageCross_red Q lam h1 h2)

end Red

end FloerLinks.Webster
