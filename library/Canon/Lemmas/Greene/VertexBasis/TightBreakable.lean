/-
Berge bases for the families with a breakable tight vector.
-/
import Canon.Lemmas.Greene.Tight.Bridge
import Canon.Lemmas.Greene.Tight.Shapes
import Canon.Lemmas.Greene.VertexBasis.TightBreakable.First
import Canon.Lemmas.Greene.VertexBasis.TightBreakable.Second
import Canon.Lemmas.Greene.VertexBasis.TightBreakable.Third
import Canon.Lemmas.Greene.VertexBasis.TightVectors

/-!
# The families with a breakable tight vector

A changemaker lattice that is linear and whose standard basis has the shape of one of
Propositions 8.6-8.8 has a vertex basis with parameters on the Berge list.

## Main statements

* `Greene.Tight.hasBergeBasis_of_isBreakableShape₁`, `₂`, `₃`.
-/

namespace Greene.Tight

open Finset Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {T : Idx n}

/-- The index of norm at least three in a tail, taken beyond `n` if there is none. -/
theorem HasTail.exists_index {supp : ℕ → Finset ℕ} {k g : ℕ} (hT : HasTail supp n k g)
    (hg : g ≤ n) :
    ∃ m, g < m ∧ m ≤ n + 1 ∧ (∀ i, g < i → i ≤ n → i ≠ m → supp i = {i - 1}) ∧
      (m ≤ n → supp m = Ico k m) := by
  obtain ⟨m, hm⟩ := hT
  by_cases hc : g < m ∧ m ≤ n ∧ supp m = Ico k m
  · exact ⟨m, hc.1, by omega, fun i h1 h2 hne => (hm i h1 h2).resolve_right fun e => hne e.1,
      fun _ => hc.2.2⟩
  · refine ⟨n + 1, by omega, le_rfl, fun i h1 h2 _ => (hm i h1 h2).resolve_right ?_,
      fun e => absurd e (by omega)⟩
    rintro ⟨rfl, e⟩
    exact hc ⟨h1, h2, e⟩

variable (M : LinearModel σ) (h : IsChangemaker σ) (hT : IsTightAt σ T)
include M h hT

/-- Another standard vector whose support is an interval. -/
theorem stdVec_Ico {j a : ℕ} (hj : Other ((T : Fin (n + 1)) : ℕ) n j)
    (hs : supports σ j = Ico a j) : stdVec σ j = seg a j - unit j :=
  stdVec_eq_of_supports hj.2.1 (not_isTightAt_idx M h hT hj).2 hs

/-- Another standard vector whose support has one index. -/
theorem stdVec_singleton {j : ℕ} (hj : Other ((T : Fin (n + 1)) : ℕ) n j)
    (hs : supports σ j = {j - 1}) : stdVec σ j = stepVec j := by
  have h1 := hj.1
  rw [stdVec_Ico M h hT hj (a := j - 1) (hs.trans (by ext x; simp; omega)), stepVec,
    ← seg_self_succ (j - 1), Nat.sub_add_cancel h1]

/-- Another standard vector whose support is an index and the preceding one. -/
theorem stdVec_pair {j c : ℕ} (hj : Other ((T : Fin (n + 1)) : ℕ) n j) (hc : c + 1 < j)
    (hs : supports σ j = {c, j - 1}) : stdVec σ j = unit c + seg (j - 1) j - unit j :=
  stdVec_eq_of_supports_insert hj.2.1 (Or.inl (by omega)) (not_isTightAt_idx M h hT hj).2
    (hs.trans (by ext x; simp; omega))

/-- **Proposition 8.6: a Berge basis.** -/
theorem hasBergeBasis_of_isBreakableShape₁
    (hS : IsBreakableShape₁ (supports σ) ((T : Fin (n + 1)) : ℕ) n) : HasBergeBasis σ := by
  obtain ⟨ht, hn, h2, h3, hcase⟩ := hS
  have hoth : ∀ j, 2 ≤ j → j ≤ n → Other ((T : Fin (n + 1)) : ℕ) n j := fun j h1 h2 =>
    ⟨by omega, h2, by omega⟩
  have e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1 := by
    have := stdVec_tight hT
    rwa [ht] at this
  have e2 : stdVec σ 2 = seg 0 2 - unit 2 :=
    stdVec_Ico M h hT (hoth 2 le_rfl (by omega)) (h2.trans (by ext x; simp; omega))
  have e3 : stdVec σ 3 = unit 0 + seg 2 3 - unit 3 :=
    stdVec_pair M h hT (hoth 3 (by omega) hn) (by omega) h3
  rcases hcase with htail | ⟨hn4, h4, htail⟩
  · obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := htail.exists_index hn
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 4 := ⟨m - 4, by omega⟩
    exact hasBergeBasis_of_tight_first_fst h (a := a) (b := n - (a + 3)) (by omega) e1 e2 e3
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hb => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))
  · have e4 : stdVec σ 4 = unit 0 + seg 3 4 - unit 4 :=
      stdVec_pair M h hT (hoth 4 (by omega) hn4) (by omega) h4
    obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := htail.exists_index hn4
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 5 := ⟨m - 5, by omega⟩
    exact hasBergeBasis_of_tight_first_snd h (a := a) (b := n - (a + 4)) (by omega) e1 e2 e3 e4
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hb => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))

/-- **Proposition 8.7: a Berge basis.** -/
theorem hasBergeBasis_of_isBreakableShape₂
    (hS : IsBreakableShape₂ (supports σ) ((T : Fin (n + 1)) : ℕ) n) : HasBergeBasis σ := by
  obtain ⟨s, ht, hs, hsn, hlow, hes, het, hcase⟩ := hS
  have hoth : ∀ j, 2 ≤ j → j ≤ n → Other ((T : Fin (n + 1)) : ℕ) n j := fun j h1 h2 =>
    ⟨by omega, h2, by omega⟩
  have e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1 := by
    have := stdVec_tight hT
    rwa [ht] at this
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  have hs' : stdVec σ (a + 2) = seg 1 (a + 2) - unit (a + 2) :=
    stdVec_Ico M h hT (hoth _ hs (by omega)) hes
  have ht' : stdVec σ (a + 3) = unit 0 + seg (a + 2) (a + 3) - unit (a + 3) :=
    stdVec_pair M h hT (hoth _ (by omega) hsn) (by omega) het
  have hlow' : ∀ i, 2 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    stdVec_singleton M h hT (hoth i h1 (by omega)) (hlow i h1 (by omega))
  rcases hcase with htail | htail | ⟨ha, hn4, h4, htail⟩
  · obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := htail.exists_index hsn
    obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 4 := ⟨m - (a + 4), by omega⟩
    exact hasBergeBasis_of_tight_second_snd h (a := a) (b := b) (c := n - (a + b + 3)) (by omega)
      e1 hlow' hs' ht'
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hc => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))
  · obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := htail.exists_index hsn
    obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 4 := ⟨m - (a + 4), by omega⟩
    exact hasBergeBasis_of_tight_second_thd h (a := a) (b := b) (c := n - (a + b + 3)) (by omega)
      e1 hlow' hs' ht'
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hc => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))
  · obtain rfl : a = 0 := by omega
    have e2 : stdVec σ 2 = stepVec 2 :=
      stdVec_singleton M h hT (hoth 2 le_rfl (by omega)) (hes.trans (by ext x; simp))
    have e4 : stdVec σ 4 = unit 0 + seg 3 4 - unit 4 :=
      stdVec_pair M h hT (hoth 4 (by omega) hn4) (by omega) h4
    obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := htail.exists_index hn4
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 5 := ⟨m - 5, by omega⟩
    exact hasBergeBasis_of_tight_second_fst h (a := b) (b := n - (b + 4)) (by omega) e1 e2 ht' e4
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hc => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))

/-- **Proposition 8.8: a Berge basis.** -/
theorem hasBergeBasis_of_isBreakableShape₃
    (hS : IsBreakableShape₃ (supports σ) ((T : Fin (n + 1)) : ℕ) n) : HasBergeBasis σ := by
  obtain ⟨ht, htn, hlow, hfst, hsnd, hcase⟩ := hS
  have hTv := stdVec_tight hT
  obtain ⟨a, hat⟩ : ∃ a, ((T : Fin (n + 1)) : ℕ) = a + 2 :=
    ⟨((T : Fin (n + 1)) : ℕ) - 2, by omega⟩
  rw [hat] at ht htn hlow hfst hsnd hcase hTv
  simp only [Nat.add_assoc, Nat.reduceAdd] at htn hfst hsnd hcase
  have hoth : ∀ j, 1 ≤ j → j ≤ n → j ≠ a + 2 → Other ((T : Fin (n + 1)) : ℕ) n j :=
    fun j h1 h2 h3 => ⟨h1, h2, by omega⟩
  have hlow' : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    stdVec_singleton M h hT (hoth i h1 (by omega) (by omega)) (hlow i h1 (by omega))
  have h4' : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4) :=
    stdVec_eq_of_supports_insert htn (Or.inr (by omega))
      (not_isTightAt_idx M h hT (hoth _ (by omega) htn (by omega))).2
      (hsnd.trans (by rw [range_eq_Ico]))
  have hoth3 : Other ((T : Fin (n + 1)) : ℕ) n (a + 3) := hoth _ (by omega) (by omega) (by omega)
  rcases hcase with htail | ⟨hn5, h5, htail⟩
  · obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := htail.exists_index htn
    obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 5 := ⟨m - (a + 5), by omega⟩
    have hhigh : ∀ i, a + 5 ≤ i → i ≤ n → i ≠ a + b + 5 → stdVec σ i = stepVec i :=
      fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2 (by omega))
        (hsmall i (by omega) h2 h3)
    have hem : 0 < n - (a + b + 4) →
        stdVec σ (a + b + 5) = seg (a + 3) (a + b + 5) - unit (a + b + 5) := fun hc =>
      stdVec_Ico M h hT (hoth _ (by omega) (by omega) (by omega)) (hheavy (by omega))
    rcases hfst with e | e
    · exact hasBergeBasis_of_tight_third_thd h (by omega) hlow' hTv
        (stdVec_singleton M h hT hoth3 e) h4' hhigh hem
    · exact hasBergeBasis_of_tight_third_fourth h (by omega) hlow' hTv
        (stdVec_Ico M h hT hoth3 (e.trans (by ext x; simp; omega))) h4' hhigh hem
  · have h5' : stdVec σ (a + 5) = unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5) :=
      stdVec_pair M h hT (hoth _ (by omega) hn5 (by omega)) (by omega) h5
    obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := htail.exists_index hn5
    obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 6 := ⟨m - (a + 6), by omega⟩
    have hhigh : ∀ i, a + 6 ≤ i → i ≤ n → i ≠ a + b + 6 → stdVec σ i = stepVec i :=
      fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2 (by omega))
        (hsmall i (by omega) h2 h3)
    have hem : 0 < n - (a + b + 5) →
        stdVec σ (a + b + 6) = seg (a + 3) (a + b + 6) - unit (a + b + 6) := fun hc =>
      stdVec_Ico M h hT (hoth _ (by omega) (by omega) (by omega)) (hheavy (by omega))
    rcases hfst with e | e
    · exact hasBergeBasis_of_tight_third_fst h (by omega) hlow' hTv
        (stdVec_singleton M h hT hoth3 e) h4' h5' hhigh hem
    · exact hasBergeBasis_of_tight_third_snd h (by omega) hlow' hTv
        (stdVec_Ico M h hT hoth3 (e.trans (by ext x; simp; omega))) h4' h5' hhigh hem

end Greene.Tight
