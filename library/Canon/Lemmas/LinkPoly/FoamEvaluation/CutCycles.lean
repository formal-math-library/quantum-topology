/-
Permutations cut alike.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeErasure
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Permutations cut alike

Cut each point of a permutation into parts that follow each other.  If two permutations have
corresponding marked points that return to corresponding ones, and their cycles without marked
points correspond, the marked points and one point in each of these cycles can be cut further so
that the two permutations of parts become conjugate.

* `GlFoam.cutPerm`: the permutation of the parts.
* `GlFoam.IsReturnTable`: marked points that meet every cycle, with their returns.
* `GlFoam.exists_cutPerm_conj`: equal cuts.
* `GlFoam.nonempty_cyclesWithin_image_equiv`: cycles that avoid some of the marked points, read on
  the returns.
-/

namespace GlFoam

open Function Set

variable {β β' X : Type*}

/-- In a finite set, points of one cycle are reached by iterates. -/
theorem exists_iterate_of_sameCycle [Finite β] {p : Equiv.Perm β} {x y : β}
    (h : p.SameCycle x y) : ∃ n, p^[n] x = y := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  exact ⟨i, by rwa [← Equiv.Perm.coe_pow]⟩

/-- Iterates stay in the cycle. -/
theorem sameCycle_iterate (p : Equiv.Perm β) (x : β) (n : ℕ) : p.SameCycle x (p^[n] x) :=
  ⟨n, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

/-- The marked points `m` are different, the point `m i` returns to them first after `len i + 1`
steps, at `m (E i)`, and every point is reached from one of them. -/
structure IsReturnTable {I : Type*} (p : Equiv.Perm β) (m : I → β) (E : I → I) (len : I → ℕ) :
    Prop where
  /-- The marked points differ. -/
  injective : Injective m
  /-- Where a marked point returns. -/
  next : ∀ i, p^[len i + 1] (m i) = m (E i)
  /-- It returns no earlier. -/
  inner : ∀ i, ∀ j < len i, p^[j + 1] (m i) ∉ range m
  /-- Every point is reached. -/
  reaches : ∀ b, ∃ i k, p^[k] (m i) = b

namespace IsReturnTable

variable {I J : Type*} {p : Equiv.Perm β} {p' : Equiv.Perm β'} {m : I → β} {m' : I → β'}
  {E : I → I} {len : I → ℕ}

/-- Every point has one place after a marked one. -/
theorem place_bijective (h : IsReturnTable p m E len) :
    Bijective fun z : Σ i, Fin (len i + 1) => p^[z.2.val] (m z.1) := by
  refine ⟨?_, fun b => ?_⟩
  · have key : ∀ (x y : I) (a b : ℕ), a ≤ b → b ≤ len y → p^[a] (m x) = p^[b] (m y) →
        x = y ∧ a = b := by
      intro x y a b hab hb he
      rw [show b = a + (b - a) by omega, iterate_add_apply] at he
      have he' := (p.injective.iterate a) he
      cases hc : b - a with
      | zero =>
        rw [hc] at he'
        exact ⟨h.injective he', by omega⟩
      | succ c =>
        rw [hc] at he'
        exact absurd ⟨x, he'⟩ (h.inner y c (by omega))
    rintro ⟨x, a, ha⟩ ⟨y, b, hb⟩ he
    rcases Nat.le_total a b with hab | hab
    · obtain ⟨rfl, rfl⟩ := key x y a b hab (by omega) he
      rfl
    · obtain ⟨rfl, rfl⟩ := key y x b a hab (by omega) he.symm
      rfl
  · classical
    have hex : ∃ k i, p^[k] (m i) = b := let ⟨i, k, hk⟩ := h.reaches b; ⟨k, i, hk⟩
    obtain ⟨i, hi⟩ := Nat.find_spec hex
    refine ⟨⟨i, Nat.find hex, ?_⟩, hi⟩
    by_contra hlt
    have hle : len i + 1 ≤ Nat.find hex := not_lt.1 hlt
    refine Nat.find_min hex (m := Nat.find hex - (len i + 1)) (by omega) ⟨E i, ?_⟩
    rw [← h.next, ← iterate_add_apply, Nat.sub_add_cancel hle]
    exact hi

/-- Permutations with one table of returns are conjugate. -/
theorem exists_conj (h : IsReturnTable p m E len) (h' : IsReturnTable p' m' E len) :
    ∃ f : β ≃ β', (∀ b, f (p b) = p' (f b)) ∧ ∀ i, f (m i) = m' i := by
  set f := (Equiv.ofBijective _ h.place_bijective).symm.trans
    (Equiv.ofBijective _ h'.place_bijective) with hf
  have hval : ∀ z : Σ i, Fin (len i + 1), f (p^[z.2.val] (m z.1)) = p'^[z.2.val] (m' z.1) := by
    intro z
    rw [hf, Equiv.trans_apply,
      show p^[z.2.val] (m z.1) = Equiv.ofBijective _ h.place_bijective z from rfl,
      Equiv.symm_apply_apply]
    rfl
  refine ⟨f, fun b => ?_, fun i => hval ⟨i, 0⟩⟩
  obtain ⟨⟨i, k, hk⟩, rfl⟩ := h.place_bijective.2 b
  dsimp only
  rw [← iterate_succ_apply' p, show f (p^[k] (m i)) = _ from hval ⟨i, k, hk⟩,
    ← iterate_succ_apply' p']
  rcases Nat.lt_or_ge k (len i) with hlt | hge
  · exact hval ⟨i, k + 1, by omega⟩
  · obtain rfl : k = len i := by omega
    rw [h.next, h'.next]
    exact hval ⟨E i, 0⟩

/-- The marked points named anew. -/
theorem comp (h : IsReturnTable p m E len) (φ : J ≃ I) {E' : J → J}
    (hE : ∀ j, φ (E' j) = E (φ j)) : IsReturnTable p (m ∘ φ) E' (len ∘ φ) where
  injective := h.injective.comp φ.injective
  next j := by simpa [hE] using h.next (φ j)
  inner j k hk := by
    rw [φ.surjective.range_comp]
    exact h.inner (φ j) k hk
  reaches b := by
    obtain ⟨i, k, hk⟩ := h.reaches b
    exact ⟨φ.symm i, k, by simpa using hk⟩

end IsReturnTable

section Cut

variable (p : Equiv.Perm β) (w : β → ℕ)

/-- Parts with one point and one number are equal. -/
theorem sigmaFin_ext {w : β → ℕ} {x y : Σ b, Fin (w b + 1)} (h : x.1 = y.1)
    (h' : (x.2 : ℕ) = y.2) : x = y := by
  obtain ⟨b, i⟩ := x
  obtain ⟨c, j⟩ := y
  obtain rfl : b = c := h
  exact congrArg (Sigma.mk b) (Fin.ext h')

/-- The points cut into parts, each part followed by the next one. -/
noncomputable def cutPerm : Equiv.Perm (Σ b, Fin (w b + 1)) where
  toFun x := if h : (x.2 : ℕ) < w x.1 then ⟨x.1, x.2 + 1, by omega⟩ else ⟨p x.1, 0⟩
  invFun x :=
    if (x.2 : ℕ) = 0 then ⟨p.symm x.1, Fin.last _⟩ else ⟨x.1, ⟨x.2 - 1, by omega⟩⟩
  left_inv := by
    rintro ⟨b, i⟩
    dsimp only
    by_cases h : (i : ℕ) < w b
    · rw [dif_pos h]
      exact (if_neg (Nat.succ_ne_zero _)).trans (sigmaFin_ext (w := w) rfl rfl)
    · rw [dif_neg h]
      refine (if_pos rfl).trans (sigmaFin_ext (w := w) (p.symm_apply_apply b) ?_)
      have := congrArg w (p.symm_apply_apply b)
      simp only [Fin.val_last]
      omega
  right_inv := by
    rintro ⟨b, i⟩
    dsimp only
    by_cases h : (i : ℕ) = 0
    · rw [if_pos h]
      exact (dif_neg (by simp)).trans (sigmaFin_ext (w := w) (p.apply_symm_apply b) h.symm)
    · rw [if_neg h]
      have := i.isLt
      refine (dif_pos (show (i : ℕ) - 1 < w b by omega)).trans (sigmaFin_ext (w := w) rfl ?_)
      show (i : ℕ) - 1 + 1 = i
      omega

/-- A part before the last is followed by the next. -/
theorem cutPerm_apply_of_lt {x : Σ b, Fin (w b + 1)} (h : (x.2 : ℕ) < w x.1) :
    cutPerm p w x = ⟨x.1, x.2 + 1, by omega⟩ := by
  simp [cutPerm, h]

/-- The last part is followed by the first of the next point. -/
theorem cutPerm_apply_last (b : β) : cutPerm p w ⟨b, Fin.last _⟩ = ⟨p b, 0⟩ :=
  by simp [cutPerm]

/-- The first part is preceded by the last of the point before. -/
theorem cutPerm_symm_zero (b : β) : (cutPerm p w).symm ⟨b, 0⟩ = ⟨p.symm b, Fin.last _⟩ := by
  simp [cutPerm]

/-- The parts of one point follow each other. -/
theorem cutPerm_iterate (b : β) : ∀ k (hk : k < w b + 1),
    (cutPerm p w)^[k] ⟨b, 0⟩ = ⟨b, k, hk⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [iterate_succ_apply', cutPerm_iterate b k (by omega),
      cutPerm_apply_of_lt p w (show (k : ℕ) < w b by omega)]

/-- After the parts of one point come those of the next. -/
theorem cutPerm_iterate_succ (b : β) : (cutPerm p w)^[w b + 1] ⟨b, 0⟩ = ⟨p b, 0⟩ := by
  rw [iterate_succ_apply', cutPerm_iterate p w b (w b) (by omega)]
  exact cutPerm_apply_last p w b

/-- The number of parts of the first `n` points from `b` on. -/
def partCount (b : β) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (w (p^[j] b) + 1)

/-- After the parts of the first points comes the first part of the next. -/
theorem cutPerm_iterate_partCount (b : β) : ∀ n,
    (cutPerm p w)^[partCount p w b n] ⟨b, 0⟩ = ⟨p^[n] b, 0⟩
  | 0 => rfl
  | n + 1 => by
    rw [partCount, Finset.sum_range_succ, add_comm, iterate_add_apply]
    rw [← partCount, cutPerm_iterate_partCount b n, cutPerm_iterate_succ, iterate_succ_apply']

/-- Among the parts of the first points the first parts come at the counts only. -/
theorem eq_partCount_of_iterate (b : β) : ∀ n j, j < partCount p w b n →
    ∀ c : β, (cutPerm p w)^[j] ⟨b, 0⟩ = ⟨c, 0⟩ → ∃ i < n, c = p^[i] b ∧ j = partCount p w b i
  | 0, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj, c, hc => by
    rcases Nat.lt_or_ge j (partCount p w b n) with hlt | hge
    · obtain ⟨i, hi, h⟩ := eq_partCount_of_iterate b n j hlt c hc
      exact ⟨i, by omega, h⟩
    · rw [partCount, Finset.sum_range_succ, ← partCount] at hj
      rw [show j = (j - partCount p w b n) + partCount p w b n by omega, iterate_add_apply,
        cutPerm_iterate_partCount, cutPerm_iterate p w _ _ (by omega)] at hc
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hc
      have := Fin.ext_iff.1 (eq_of_heq h)
      simp only [Fin.val_zero] at this
      exact ⟨n, by omega, rfl, by omega⟩

/-- There is a part for each point. -/
theorem le_partCount (b : β) (n : ℕ) : n ≤ partCount p w b n := by
  refine le_of_eq_of_le (by simp) (Finset.sum_le_sum (f := fun _ => 1) (s := Finset.range n) ?_)
  exact fun j _ => Nat.le_add_left 1 _

end Cut

/-- The table of returns of the first parts. -/
theorem IsReturnTable.cut {I : Type*} {p : Equiv.Perm β} {m : I → β} {E : I → I} {len : I → ℕ}
    (h : IsReturnTable p m E len) (w : β → ℕ) :
    IsReturnTable (cutPerm p w) (fun i => (⟨m i, 0⟩ : Σ b, Fin (w b + 1))) E
      fun i => partCount p w (m i) (len i + 1) - 1 where
  injective _ _ hij := h.injective (congrArg Sigma.fst hij)
  next i := by
    have := le_partCount p w (m i) (len i + 1)
    rw [show partCount p w (m i) (len i + 1) - 1 + 1 = partCount p w (m i) (len i + 1) by omega,
      cutPerm_iterate_partCount, h.next]
  inner i j hj := by
    rintro ⟨i', hi'⟩
    obtain ⟨k, hk, hc, hcount⟩ :=
      eq_partCount_of_iterate p w (m i) (len i + 1) (j + 1) (by omega) _ hi'.symm
    rcases k with - | k
    · simp [partCount] at hcount
    · exact h.inner i k (by omega) ⟨i', hc⟩
  reaches b := by
    obtain ⟨c, k, hk⟩ := b
    obtain ⟨i, n, rfl⟩ := h.reaches c
    exact ⟨i, k + partCount p w (m i) n,
      by rw [iterate_add_apply, cutPerm_iterate_partCount, cutPerm_iterate]⟩

/-- Cycles without marked points add a marked point each. -/
theorem exists_isReturnTable [Finite β] (p : Equiv.Perm β) {s : X → β} (hs : Injective s)
    {e : X → X}
    (h : ∀ x, ∃ n, p^[n + 1] (s x) = s (e x) ∧ ∀ j < n, p^[j + 1] (s x) ∉ range s) :
    ∃ (rep : cyclesWithin p (range s)ᶜ → β) (len : X ⊕ cyclesWithin p (range s)ᶜ → ℕ),
      IsReturnTable p (Sum.elim s rep) (Sum.map e id) len := by
  classical
  choose n hn hn' using h
  choose rep hrep hsub using fun O : cyclesWithin p (range s)ᶜ => O.2
  have hout : ∀ O k, p^[k] (rep O) ∉ range s := fun O k =>
    hsub O ((hrep O).symm ▸ sameCycle_iterate p (rep O) k)
  have huniq : ∀ O O' k, p^[k] (rep O) = rep O' → O = O' := fun O O' k hk => Subtype.ext <| by
    rw [hrep O, hrep O', ← hk]
    exact Set.ext fun z => ⟨(sameCycle_iterate p (rep O) k).symm.trans,
      (sameCycle_iterate p (rep O) k).trans⟩
  have hper : ∀ b, 0 < minimalPeriod p b := fun b => by
    obtain ⟨k, hk⟩ := exists_iterate_of_sameCycle
      (show p.SameCycle (p b) b from (sameCycle_iterate p b 1).symm)
    exact IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos k) ((iterate_succ_apply _ _ _).trans hk)
  refine ⟨rep, Sum.elim n fun O => minimalPeriod p (rep O) - 1, ?_, ?_, ?_, ?_⟩
  · rintro (x | O) (y | O') hxy
    · exact congrArg Sum.inl (hs hxy)
    · exact absurd ⟨x, hxy⟩ (hout O' 0)
    · exact absurd ⟨y, hxy.symm⟩ (hout O 0)
    · exact congrArg Sum.inr (huniq O O' 0 hxy)
  · rintro (x | O)
    · exact hn x
    · simp only [Sum.elim_inr, Sum.map_inr, id, Nat.sub_add_cancel (hper (rep O))]
      exact iterate_minimalPeriod
  · rintro (x | O) j hj ⟨y | O', hy⟩
    · exact hn' x j hj ⟨y, hy⟩
    · refine hsub O' ?_ ⟨x, rfl⟩
      rw [hrep O']
      simp only [Sum.elim_inl, Sum.elim_inr] at hy
      exact ((sameCycle_iterate p (s x) (j + 1)).trans (hy ▸ Equiv.Perm.SameCycle.refl p _)).symm
    · exact hout O (j + 1) ⟨y, hy⟩
    · obtain rfl := huniq O O' (j + 1) hy.symm
      simp only [Sum.elim_inr] at hj hy
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero j) (by omega) hy.symm
  · intro b
    by_cases hb : ∃ x, p.SameCycle (s x) b
    · obtain ⟨x, hx⟩ := hb
      exact ⟨.inl x, exists_iterate_of_sameCycle hx⟩
    · let O : cyclesWithin p (range s)ᶜ :=
        ⟨{z | p.SameCycle b z}, b, rfl, fun z hz ⟨x, hx⟩ => hb ⟨x, by rw [hx]; exact hz.symm⟩⟩
      have : b ∈ O.1 := Equiv.Perm.SameCycle.refl p b
      rw [hrep O] at this
      exact ⟨.inr O, exists_iterate_of_sameCycle this⟩

/-- The count of parts with one point cut further. -/
theorem IsReturnTable.partCount_add {I : Type*} {p : Equiv.Perm β} {m : I → β} {E : I → I}
    {len : I → ℕ} (h : IsReturnTable p m E len) (w : β → ℕ) (A : I → ℕ) (i : I) :
    partCount p (fun b => w b + extend m A 0 b) (m i) (len i + 1) =
      partCount p w (m i) (len i + 1) + A i := by
  simp only [partCount, Finset.sum_range_succ']
  rw [Finset.sum_congr rfl fun j hj => ?_, iterate_zero_apply, h.injective.extend_apply]
  · ring
  · rw [extend_apply' A (0 : β → ℕ) _ (h.inner i j (Finset.mem_range.1 hj)), Pi.zero_apply,
      add_zero]

/-- **Equal cuts.**  Two permutations with corresponding marked points, whose returns correspond,
and with corresponding cycles without marked points can be cut further to be conjugate. -/
theorem exists_cutPerm_conj [Finite β] [Finite β'] {p : Equiv.Perm β} {p' : Equiv.Perm β'}
    {s : X → β} {s' : X → β'} (hs : Injective s) (hs' : Injective s') {e : X → X}
    (h : ∀ x, ∃ n, p^[n + 1] (s x) = s (e x) ∧ ∀ j < n, p^[j + 1] (s x) ∉ range s)
    (h' : ∀ x, ∃ n, p'^[n + 1] (s' x) = s' (e x) ∧ ∀ j < n, p'^[j + 1] (s' x) ∉ range s')
    (g : cyclesWithin p (range s)ᶜ ≃ cyclesWithin p' (range s')ᶜ) (w : β → ℕ) (w' : β' → ℕ) :
    ∃ (a : β → ℕ) (a' : β' → ℕ)
      (f : (Σ b, Fin (w b + a b + 1)) ≃ Σ b, Fin (w' b + a' b + 1)),
      (∀ z, f (cutPerm p (fun b => w b + a b) z) =
          cutPerm p' (fun b => w' b + a' b) (f z)) ∧
        ∀ x, f ⟨s x, 0⟩ = ⟨s' x, 0⟩ := by
  obtain ⟨rep, len, hT⟩ := exists_isReturnTable p hs h
  obtain ⟨rep', len', hT₀⟩ := exists_isReturnTable p' hs' h'
  let φ := (Equiv.refl X).sumCongr g
  have hT' := hT₀.comp φ (E' := Sum.map e id) (fun j => by cases j <;> rfl)
  set m := Sum.elim s rep
  set m' := Sum.elim s' rep' ∘ φ
  let a := extend m (fun i => partCount p' w' (m' i) ((len' ∘ φ) i + 1)) 0
  let a' := extend m' (fun i => partCount p w (m i) (len i + 1)) 0
  have hc := hT.cut (fun b => w b + a b)
  have hc' := hT'.cut (fun b => w' b + a' b)
  obtain ⟨f, hf, hf'⟩ := hc.exists_conj (p' := cutPerm p' fun b => w' b + a' b)
    (m' := fun i => ⟨m' i, 0⟩) (by
      have he : (fun i => partCount p (fun b => w b + a b) (m i) (len i + 1) - 1) =
          fun i => partCount p' (fun b => w' b + a' b) (m' i) ((len' ∘ φ) i + 1) - 1 :=
        funext fun i => by rw [hT.partCount_add, hT'.partCount_add, add_comm]
      rw [he]
      exact hc')
  exact ⟨a, a', f, hf, fun x => hf' (.inl x)⟩

section Returns

variable [Finite β] {p : Equiv.Perm β} {q : Equiv.Perm X} {s : X → β}
  (h : ∀ x, ∃ n, p^[n + 1] (s x) = s (q x) ∧ ∀ j < n, p^[j + 1] (s x) ∉ range s)

omit [Finite β] in
include h in
/-- The returns followed several times, passing marked points only where they do. -/
theorem exists_iterate_returns (x : X) : ∀ k, ∃ N, p^[N] (s x) = s (q^[k] x) ∧ k ≤ N ∧
    ∀ j < N, p^[j] (s x) ∈ range s → ∃ i < k, p^[j] (s x) = s (q^[i] x) ∧ (i = 0 → j = 0) := by
  intro k
  induction k with
  | zero => exact ⟨0, rfl, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    obtain ⟨N, hN, hkN, hin⟩ := ih
    obtain ⟨n, hn, hn'⟩ := h (q^[k] x)
    refine ⟨n + 1 + N, by rw [iterate_add_apply, hN, hn, iterate_succ_apply'], by omega,
      fun j hj hmem => ?_⟩
    rcases lt_trichotomy j N with hlt | rfl | hgt
    · obtain ⟨i, hi, h'⟩ := hin j hlt hmem
      exact ⟨i, by omega, h'⟩
    · exact ⟨k, k.lt_succ_self, hN, fun hk => by
        subst hk
        by_contra hj0
        obtain ⟨i, hi, -⟩ := hin 0 (by omega) ⟨x, rfl⟩
        exact absurd hi (Nat.not_lt_zero i)⟩
    · refine absurd ?_ (hn' (j - N - 1) (by omega))
      rwa [← hN, ← iterate_add_apply, show j - N - 1 + 1 + N = j by omega]

include h in
/-- The marked points of one cycle are one cycle of the returns. -/
theorem sameCycle_marked_iff (hs : Injective s) [Finite X] {x y : X} :
    p.SameCycle (s x) (s y) ↔ q.SameCycle x y := by
  constructor
  · intro hxy
    obtain ⟨N, hN⟩ := exists_iterate_of_sameCycle hxy
    induction N using Nat.strong_induction_on generalizing x with
    | _ N ih =>
      rcases N with - | N
      · rw [hs hN]
      obtain ⟨n, hn, hn'⟩ := h x
      have hle : n ≤ N := by
        by_contra hlt
        exact hn' N (not_le.1 hlt) ⟨y, hN.symm⟩
      rw [show N + 1 = (N - n) + (n + 1) by omega, iterate_add_apply, hn] at hN
      exact ((sameCycle_iterate q x 1).trans
        (ih (N - n) (by omega) (x := q x) (hN ▸ sameCycle_iterate p _ _) hN))
  · intro hxy
    obtain ⟨k, rfl⟩ := exists_iterate_of_sameCycle hxy
    obtain ⟨N, hN, -⟩ := exists_iterate_returns h x k
    exact hN ▸ sameCycle_iterate p (s x) N

include h in
/-- **Cycles that avoid some marked points** are those without marked points and the cycles of
returns among the others. -/
theorem nonempty_cyclesWithin_image_equiv (hs : Injective s) [Finite X] (K : Set X) :
    Nonempty (cyclesWithin p (s '' K)ᶜ ≃ cyclesWithin p (range s)ᶜ ⊕ cyclesWithin q Kᶜ) := by
  choose y hy hy' using fun Q : cyclesWithin q Kᶜ => Q.2
  have hin : ∀ O : cyclesWithin p (range s)ᶜ, O.1 ∈ cyclesWithin p (s '' K)ᶜ := fun O => by
    obtain ⟨b, hb, hbs⟩ := O.2
    exact ⟨b, hb, hbs.trans (compl_subset_compl.2 (image_subset_range s K))⟩
  have hret : ∀ Q, {z | p.SameCycle (s (y Q)) z} ∈ cyclesWithin p (s '' K)ᶜ := fun Q => by
    refine ⟨s (y Q), rfl, ?_⟩
    rintro z hz ⟨x, hx, rfl⟩
    exact hy' Q ((hy Q).symm ▸ (sameCycle_marked_iff h hs).1 hz) hx
  refine ⟨(Equiv.ofBijective (Sum.elim (fun O => (⟨O.1, hin O⟩ : cyclesWithin p (s '' K)ᶜ))
    fun Q => ⟨_, hret Q⟩) ⟨?_, ?_⟩).symm⟩
  · have hmix : ∀ (O : cyclesWithin p (range s)ᶜ) Q, O.1 ≠ {z | p.SameCycle (s (y Q)) z} := by
      intro O Q hOQ
      obtain ⟨b, hb, hbs⟩ := O.2
      exact hbs (hOQ ▸ Equiv.Perm.SameCycle.refl p _) ⟨y Q, rfl⟩
    rintro (O | Q) (O' | Q') he <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact absurd he (hmix O Q')
    · exact absurd he.symm (hmix O' Q)
    · have hqq : q.SameCycle (y Q) (y Q') := (sameCycle_marked_iff h hs).1
        ((Set.ext_iff.1 he _).2 (Equiv.Perm.SameCycle.refl p _))
      refine congrArg Sum.inr (Subtype.ext ?_)
      rw [hy Q, hy Q']
      exact Set.ext fun z => ⟨hqq.symm.trans, hqq.trans⟩
  · rintro ⟨O, b, rfl, hb⟩
    by_cases hmeet : ∃ x, p.SameCycle b (s x)
    · obtain ⟨x, hx⟩ := hmeet
      have hQ : {z | q.SameCycle x z} ∈ cyclesWithin q Kᶜ := ⟨x, rfl, fun z hz hzK =>
        hb (hx.trans ((sameCycle_marked_iff h hs).2 hz)) ⟨z, hzK, rfl⟩⟩
      refine ⟨.inr ⟨_, hQ⟩, Subtype.ext ?_⟩
      have hxy : q.SameCycle x (y ⟨_, hQ⟩) := by
        have := hy ⟨_, hQ⟩
        exact (Set.ext_iff.1 this _).2 (Equiv.Perm.SameCycle.refl q _)
      have := hx.trans ((sameCycle_marked_iff h hs).2 hxy)
      exact Set.ext fun z => ⟨this.trans, this.symm.trans⟩
    · refine ⟨.inl ⟨_, b, rfl, fun z hz ⟨x, hx⟩ => hmeet ⟨x, hx.symm ▸ hz⟩⟩, rfl⟩

end Returns

/-- Permutations that agree outside marked points have the same cycles without them. -/
theorem cyclesWithin_congr [Finite β] {p p' : Equiv.Perm β} {W : Set β}
    (hp : ∀ x, p x ∈ W → p' x = p x) (hp' : ∀ x, p' x ∈ W → p x = p' x) :
    cyclesWithin p W = cyclesWithin p' W := by
  suffices key : ∀ (a b : Equiv.Perm β), (∀ x, a x ∈ W → b x = a x) →
      cyclesWithin a W ⊆ cyclesWithin b W from (key p p' hp).antisymm (key p' p hp')
  rintro a b hab O ⟨y, rfl, hy⟩
  have hit : ∀ n, b^[n] y = a^[n] y := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, hab _ (hy ?_), iterate_succ_apply']
      rw [← iterate_succ_apply' a]
      exact sameCycle_iterate a y (n + 1)
  have hset : {z | a.SameCycle y z} = {z | b.SameCycle y z} := by
    ext z
    constructor <;> intro hz <;> obtain ⟨n, rfl⟩ := exists_iterate_of_sameCycle hz
    · exact hit n ▸ sameCycle_iterate b y n
    · exact (hit n).symm ▸ sameCycle_iterate a y n
  exact ⟨y, hset, hy⟩

end GlFoam
