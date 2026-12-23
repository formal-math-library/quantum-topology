import Canon.Lemmas.KLR.BasisGraded
import Canon.Lemmas.Garside.PermBraid
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The filtration of `R(ν)` by lengths of words of crossings

`R(ν)` is filtered by the number of crossings, the dots not counting. Modulo shorter words, the
product of crossings along a reduced word depends only on the permutation of the word, and the
product along a word that is not reduced is shorter.

## Main results

* `FloerLinks.Webster.mul_mem_wordSpan`: the filtration is multiplicative.
* `FloerLinks.Webster.tauWord_sub_mem_wordSpan`: reduced words with one permutation agree.
* `FloerLinks.Webster.tauWord_mem_wordSpan_of_lt`: words that are not reduced are shorter.
-/

universe u v

open Garside.Perm (invCount)

namespace FloerLinks.Webster

open KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

variable (ν) in
/-- The combinations of products of at most `n` crossings followed by dots. -/
noncomputable def wordSpan (n : ℕ) : Submodule k (KLRAlgebra Q ν) :=
  Submodule.span k {x | ∃ u : List ℕ, u.length ≤ n ∧ ∃ p ∈ strandSub Q ν 0, x = tauWord Q u * p}

/-- A product of at most `n` crossings followed by dots. -/
theorem tauWord_mul_mem_wordSpan {n : ℕ} {u : List ℕ} (hu : u.length ≤ n) {p : KLRAlgebra Q ν}
    (hp : p ∈ strandSub Q ν 0) : tauWord Q u * p ∈ wordSpan Q ν n :=
  Submodule.subset_span ⟨u, hu, p, hp, rfl⟩

/-- The filtration increases. -/
theorem wordSpan_mono {n n' : ℕ} (h : n ≤ n') : wordSpan Q ν n ≤ wordSpan Q ν n' :=
  Submodule.span_mono fun _ ⟨u, hu, hx⟩ => ⟨u, hu.trans h, hx⟩

/-- A crossing on the left adds at most one to the length. -/
theorem tau_mul_mem_wordSpan (a : ℕ) {n : ℕ} {x : KLRAlgebra Q ν} (hx : x ∈ wordSpan Q ν n) :
    tau Q ν a * x ∈ wordSpan Q ν (n + 1) := by
  refine mul_mem_of_forall_mem Q _ ?_ hx
  rintro _ ⟨u, hu, p, hp, rfl⟩
  rw [← mul_assoc, ← tauWord_cons]
  exact tauWord_mul_mem_wordSpan Q (by rw [List.length_cons]; omega) hp

/-- Products of crossings on the left add at most their number. -/
theorem tauWord_mul_mem_wordSpan' (u : List ℕ) {n : ℕ} {x : KLRAlgebra Q ν}
    (hx : x ∈ wordSpan Q ν n) : tauWord Q u * x ∈ wordSpan Q ν (u.length + n) := by
  induction u with
  | nil => rwa [tauWord_nil, one_mul, List.length_nil, zero_add]
  | cons a u ih =>
    rw [tauWord_cons, mul_assoc, List.length_cons, add_right_comm]
    exact tau_mul_mem_wordSpan Q a ih

/-- Dots on the left keep the length. -/
theorem dots_mul_mem_wordSpan {n : ℕ} {s : KLRAlgebra Q ν} (hs : s ∈ strandSub Q ν 0)
    {x : KLRAlgebra Q ν} (hx : x ∈ wordSpan Q ν n) : s * x ∈ wordSpan Q ν n := by
  induction n generalizing s x with
  | zero =>
    refine mul_mem_of_forall_mem Q _ ?_ hx
    rintro _ ⟨u, hu, p, hp, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hu)
    have h := tauWord_mul_mem_wordSpan Q (ν := ν) (u := []) (n := 0) (Nat.le_refl 0) (mul_mem hs hp)
    rw [tauWord_nil, one_mul] at h ⊢
    exact h
  | succ n ih =>
    have gen : ∀ v ∈ wordSpan Q ν (n + 1), ∀ s', (∀ (a : ℕ) (y : KLRAlgebra Q ν),
        y ∈ wordSpan Q ν n → s' * (tau Q ν a * y) ∈ wordSpan Q ν (n + 1)) →
        s' ∈ strandSub Q ν 0 → s' * v ∈ wordSpan Q ν (n + 1) := by
      intro v hv s' h hs'
      refine mul_mem_of_forall_mem Q _ ?_ hv
      rintro _ ⟨u, hu, p, hp, rfl⟩
      rcases u with _ | ⟨a, u⟩
      · have h' := tauWord_mul_mem_wordSpan Q (ν := ν) (u := []) (n := n + 1) (Nat.zero_le _)
          (mul_mem hs' hp)
        rw [tauWord_nil, one_mul] at h' ⊢
        exact h'
      · rw [tauWord_cons, mul_assoc]
        exact h a _ (tauWord_mul_mem_wordSpan Q (by simpa using hu) hp)
    refine Algebra.adjoin_induction (p := fun s _ => ∀ v ∈ wordSpan Q ν (n + 1),
      s * v ∈ wordSpan Q ν (n + 1)) ?_ ?_ ?_ ?_ hs x hx
    · rintro s ((⟨i, rfl⟩ | ⟨b, rfl⟩) | ⟨a, ha, rfl⟩) v hv
      · refine gen v hv _ (fun a y hy => ?_) (idem_mem_strandSub Q 0 i)
        obtain ⟨j, hj⟩ := idem_mul_tau Q i a
        rw [← mul_assoc, hj, mul_assoc]
        exact tau_mul_mem_wordSpan Q a (ih (idem_mem_strandSub Q 0 j) hy)
      · refine gen v hv _ (fun a y hy => ?_) (dotSum_mem_strandSub Q 0 b)
        obtain ⟨b', hb'⟩ := dotSum_mul_tau_sub_mem Q (ν := ν) b a
        rw [show dotSum Q b * (tau Q ν a * y) = tau Q ν a * (dotSum Q b' * y) +
          (dotSum Q b * tau Q ν a - tau Q ν a * dotSum Q b') * y by noncomm_ring]
        exact add_mem (tau_mul_mem_wordSpan Q a (ih (dotSum_mem_strandSub Q 0 b') hy))
          (wordSpan_mono Q (Nat.le_succ n) (ih hb' hy))
      · exact absurd ha (Nat.not_lt_zero _)
    · intro r v hv
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hv
    · intro a b _ _ ha hb v hv
      rw [add_mul]
      exact add_mem (ha v hv) (hb v hv)
    · intro a b _ _ ha hb v hv
      rw [mul_assoc]
      exact ha _ (hb v hv)

/-- The filtration is multiplicative. -/
theorem mul_mem_wordSpan {n n' : ℕ} {x y : KLRAlgebra Q ν} (hx : x ∈ wordSpan Q ν n)
    (hy : y ∈ wordSpan Q ν n') : x * y ∈ wordSpan Q ν (n + n') := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨u, hu, p, hp, rfl⟩ := h
    rw [mul_assoc]
    exact wordSpan_mono Q (Nat.add_le_add_right hu n')
      (tauWord_mul_mem_wordSpan' Q u (dots_mul_mem_wordSpan Q hp hy))
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

/-- A product of crossings has its length. -/
theorem tauWord_mem_wordSpan (u : List ℕ) : tauWord Q (ν := ν) u ∈ wordSpan Q ν u.length := by
  rw [← mul_one (tauWord Q u)]
  exact tauWord_mul_mem_wordSpan Q le_rfl (one_mem _)

/-- Dots have length zero. -/
theorem mem_wordSpan_zero {p : KLRAlgebra Q ν} (hp : p ∈ strandSub Q ν 0) :
    p ∈ wordSpan Q ν 0 := by
  have h := tauWord_mul_mem_wordSpan Q (ν := ν) (u := []) (n := 0) (Nat.le_refl 0) hp
  rwa [tauWord_nil, one_mul] at h

variable (ν) in
/-- Words of equal length whose products of crossings differ by shorter products. -/
noncomputable def wordCon : Con (FreeMonoid ℕ) where
  r u v := u.toList.length = v.toList.length ∧
    tauWord Q (ν := ν) u.toList - tauWord Q v.toList ∈ wordSpan Q ν (u.toList.length - 1)
  iseqv :=
    ⟨fun u => ⟨rfl, by rw [sub_self]; exact zero_mem _⟩,
      fun h => ⟨h.1.symm, by rw [← h.1, ← neg_sub]; exact neg_mem h.2⟩,
      fun h h' => ⟨h.1.trans h'.1, by
        have h2 := add_mem h.2 (h.1 ▸ h'.2)
        rwa [sub_add_sub_cancel] at h2⟩⟩
  mul' {u v u' v'} h h' := by
    refine ⟨by rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.length_append,
      List.length_append, h.1, h'.1], ?_⟩
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, tauWord_append, tauWord_append,
      List.length_append, ← sub_add_sub_cancel (tauWord Q u.toList * tauWord Q u'.toList)
        (tauWord Q v.toList * tauWord Q u'.toList), ← sub_mul, ← mul_sub]
    refine add_mem ?_ ?_
    · rcases Nat.eq_zero_or_pos u.toList.length with h0 | h0
      · have h1 : v.toList.length = 0 := h.1.symm.trans h0
        rw [List.length_eq_zero_iff.1 h0, List.length_eq_zero_iff.1 h1, sub_self,
          zero_mul]
        exact zero_mem _
      · exact wordSpan_mono Q (by omega) (mul_mem_wordSpan Q h.2 (tauWord_mem_wordSpan Q _))
    · rcases Nat.eq_zero_or_pos u'.toList.length with h0 | h0
      · have h1 : v'.toList.length = 0 := h'.1.symm.trans h0
        rw [List.length_eq_zero_iff.1 h0, List.length_eq_zero_iff.1 h1, sub_self,
          mul_zero]
        exact zero_mem _
      · exact wordSpan_mono Q (by have := h.1; omega)
          (mul_mem_wordSpan Q (tauWord_mem_wordSpan Q _) h'.2)

/-- A word as a product of letters. -/
theorem prod_map_of {α : Type*} (u : List α) :
    (u.map FreeMonoid.of).prod = FreeMonoid.ofList u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons, List.prod_cons, ih]; rfl

/-- The letters of a word as a word in the letters of the strands. -/
theorem exists_map_val_eq {m : ℕ} (u : List ℕ) (hu : ∀ a ∈ u, a < m) :
    ∃ u' : List (Fin m), u'.map Fin.val = u :=
  ⟨u.pmap (fun a ha => ⟨a, ha⟩) hu, by rw [List.map_pmap]; exact List.pmap_eq_self.2 fun a _ => rfl⟩

/-- Reduced words with one permutation have the same product up to shorter products. -/
theorem tauWord_sub_mem_wordSpan {u v : List ℕ}
    (hu : invCount (wordPerm (Multiset.card ν) u) = u.length)
    (hv : invCount (wordPerm (Multiset.card ν) v) = v.length)
    (h : wordPerm (Multiset.card ν) u = wordPerm (Multiset.card ν) v) :
    tauWord Q (ν := ν) u - tauWord Q v ∈ wordSpan Q ν (u.length - 1) := by
  have hlu := lt_of_mem_of_invCount_wordPerm_eq hu
  have hlv := lt_of_mem_of_invCount_wordPerm_eq hv
  suffices key : ∀ (N : ℕ) (u v : List ℕ), invCount (wordPerm N u) = u.length →
      invCount (wordPerm N v) = v.length → wordPerm N u = wordPerm N v →
      wordCon Q ν (FreeMonoid.ofList u) (FreeMonoid.ofList v) from (key _ u v hu hv h).2
  intro N u v hu hv h
  have hlu := lt_of_mem_of_invCount_wordPerm_eq hu
  have hlv := lt_of_mem_of_invCount_wordPerm_eq hv
  obtain _ | m := N
  · have e : ∀ w : List ℕ, (∀ a ∈ w, a + 1 < 0) → w = [] := fun w hw =>
      List.eq_nil_iff_forall_not_mem.2 fun a ha => absurd (hw a ha) (Nat.not_lt_zero _)
    rw [e u hlu, e v hlv]
    exact (wordCon Q ν).refl _
  · obtain ⟨u', rfl⟩ := exists_map_val_eq (m := m) u fun a ha => by have := hlu a ha; omega
    obtain ⟨v', rfl⟩ := exists_map_val_eq (m := m) v fun a ha => by have := hlv a ha; omega
    simp only [wordPerm_map_val, List.length_map] at hu hv h
    have hM := Garside.Perm.matsumoto
      (σ := fun a : Fin m => ((FreeMonoid.of a.1 : FreeMonoid ℕ) : (wordCon Q ν).Quotient))
      (fun a b hab => (Con.eq _).2 ⟨rfl, by
        show tauWord Q (ν := ν) [a.1, b.1] - tauWord Q [b.1, a.1] ∈ _
        rw [tauWord_cons, tauWord_cons, tauWord_nil, mul_one, tauWord_cons, tauWord_cons,
          tauWord_nil, mul_one, tau_comm_far Q (by omega), sub_self]
        exact zero_mem _⟩)
      (fun a b hab => (Con.eq _).2 ⟨rfl, by
        show tauWord Q (ν := ν) [a.1, b.1, a.1] - tauWord Q [b.1, a.1, b.1] ∈ _
        simp only [tauWord_cons, tauWord_nil, mul_one, ← mul_assoc, ← hab]
        rw [← neg_sub]
        exact neg_mem (wordSpan_mono Q (Nat.zero_le _)
          (mem_wordSpan_zero Q (tau_braid_sub_mem Q a.1)))⟩) hu hv h
    have e : ∀ w : List (Fin m), (w.map fun a : Fin m =>
        ((FreeMonoid.of a.1 : FreeMonoid ℕ) : (wordCon Q ν).Quotient)).prod =
          ((FreeMonoid.ofList (w.map Fin.val) : FreeMonoid ℕ) : (wordCon Q ν).Quotient) := fun w => by
      induction w with
      | nil => rfl
      | cons a w ih => rw [List.map_cons, List.prod_cons, ih]; rfl
    rw [e, e] at hM
    exact (Con.eq _).1 hM

/-- A word that is not reduced gives a product of fewer crossings. -/
theorem tauWord_mem_wordSpan_of_lt {u : List ℕ}
    (hu : invCount (wordPerm (Multiset.card ν) u) < u.length) :
    tauWord Q (ν := ν) u ∈ wordSpan Q ν (u.length - 1) := by
  induction u with
  | nil => exact absurd hu (Nat.not_lt_zero _)
  | cons a u ih =>
    rw [tauWord_cons, List.length_cons, Nat.add_sub_cancel]
    rcases (invCount_wordPerm_le (Multiset.card ν) u).lt_or_eq with hlt | heq
    · exact wordSpan_mono Q (by omega) (tau_mul_mem_wordSpan Q a (ih hlt))
    · by_cases ha : a + 1 < Multiset.card ν
      · obtain ⟨r, hr, hrl⟩ :
            ∃ r : List ℕ, wordPerm (Multiset.card ν) r = wordPerm (Multiset.card ν) (a :: u) ∧
              r.length = invCount (wordPerm (Multiset.card ν) (a :: u)) :=
          ⟨_, wordPerm_permWord _, length_permWord _⟩
        have hau : wordPerm (Multiset.card ν) u = wordPerm (Multiset.card ν) (a :: r) := by
          rw [wordPerm_cons, hr, wordPerm_cons, ← mul_assoc, adjSwap_of_lt ha,
            Equiv.swap_mul_self, one_mul]
        have h2 : invCount (wordPerm (Multiset.card ν) (a :: r)) = (a :: r).length := by
          refine le_antisymm (invCount_wordPerm_le _ _) ?_
          rw [← hau, heq, List.length_cons, hrl]
          rw [List.length_cons] at hu
          have h3 : invCount (wordPerm (Multiset.card ν) u) ≤
              invCount (wordPerm (Multiset.card ν) (a :: u)) + 1 := by
            have h4 := invCount_adjSwap_mul_le (Multiset.card ν) a
              (wordPerm (Multiset.card ν) (a :: u))
            rwa [wordPerm_cons, ← mul_assoc, adjSwap_of_lt ha, Equiv.swap_mul_self,
              one_mul, ← adjSwap_of_lt ha, ← wordPerm_cons] at h4
          have h5 : invCount (wordPerm (Multiset.card ν) (a :: u)) ≠ u.length := by
            intro h6
            have hne : wordPerm (Multiset.card ν) (a :: u) =
                adjSwap (Multiset.card ν) a * wordPerm (Multiset.card ν) u := wordPerm_cons _ _ _
            rw [hne, adjSwap_of_lt ha] at h6
            rcases lt_trichotomy ((wordPerm (Multiset.card ν) u).symm ⟨a, by omega⟩)
                ((wordPerm (Multiset.card ν) u).symm ⟨a + 1, ha⟩) with h7 | h7 | h7
            · rw [invCount_swap_mul_of_lt rfl _ h7] at h6; omega
            · exact absurd (congrArg Fin.val ((Equiv.injective _) h7)) (by simp)
            · have h9 : (Equiv.swap (⟨a, by omega⟩ : Fin (Multiset.card ν)) ⟨a + 1, ha⟩ *
                  wordPerm (Multiset.card ν) u).symm ⟨a, by omega⟩ <
                  (Equiv.swap (⟨a, by omega⟩ : Fin (Multiset.card ν)) ⟨a + 1, ha⟩ *
                  wordPerm (Multiset.card ν) u).symm ⟨a + 1, ha⟩ := by
                simpa [Equiv.Perm.mul_def] using h7
              have h8 := invCount_swap_mul_of_lt (a := (⟨a, by omega⟩ : Fin (Multiset.card ν)))
                (b := ⟨a + 1, ha⟩) rfl _ h9
              rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at h8
              omega
          omega
        rw [← sub_add_cancel (tauWord Q u) (tauWord Q (a :: r)), mul_add, tauWord_cons,
          ← mul_assoc]
        have hlen : u.length = r.length + 1 := by rw [← heq, hau, h2, List.length_cons]
        refine add_mem ?_ ?_
        · exact wordSpan_mono Q (by omega)
            (tau_mul_mem_wordSpan Q a (tauWord_sub_mem_wordSpan Q heq h2 hau))
        · exact wordSpan_mono Q (by omega) (dots_mul_mem_wordSpan Q (tau_mul_self_mem Q a)
            (tauWord_mem_wordSpan Q r))
      · rw [tau_of_not_lt Q (by omega), zero_mul]
        exact zero_mem _

end FloerLinks.Webster
