/-
Sums over words in several necks, cut where they pass a base point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LocalSigns
import Mathlib.Data.Complex.BigOperators

/-!
# Sums over words in several necks

Every letter leads from a point to the next one, and the base point comes exactly once among four
points in turn.  So a word of at least three letters is cut at the base point in one way, and the
sum over the words in several necks is a sum of products over the parts between the cuts.

## Main definitions

* `FurtherProofs.PropertyP.words`: the words of a given length.
* `FurtherProofs.PropertyP.blockSum`: the sum over the words between a block and the cuts.

## Main result

* `FurtherProofs.PropertyP.sum_words_eq_blockSum`
-/

open Finset Function

namespace FurtherProofs.PropertyP

/-- The words of length `m`. -/
def words (C : Type*) [Fintype C] (m : ℕ) : Finset (List C) :=
  univ.map ⟨List.ofFn (n := m), List.ofFn_injective⟩

theorem mem_words {C : Type*} [Fintype C] {m : ℕ} {w : List C} :
    w ∈ words C m ↔ w.length = m := by
  simp only [words, mem_map, mem_univ, true_and, Embedding.coeFn_mk]
  constructor
  · rintro ⟨z, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨w.get, List.ofFn_get w⟩

/-- On a word one comes from each point to the next one. -/
theorem IsWalk.iterate_length {K C : Type*} {start stop : C → K} {next : K → K}
    (hC : ∀ c, stop c = next (start c)) {w : List C} {p q : K} (h : IsWalk start stop p w q) :
    next^[w.length] p = q := by
  induction w generalizing p with
  | nil => exact h
  | cons c w ih =>
    obtain ⟨rfl, h⟩ := h
    rw [List.length_cons, iterate_succ_apply, ← hC]
    exact ih h

open scoped Classical in
/-- Sums over families of words. -/
theorem sum_ofFn_eq {E : Type*} [Fintype E] {C : E → Type*} [∀ e, Fintype (C e)] (m : E → ℕ)
    (F : (∀ e, List (C e)) → ℂ) :
    ∑ z : ∀ e, Fin (m e) → C e, F (fun e => List.ofFn (z e)) =
      ∑ w ∈ Fintype.piFinset fun e => words (C e) (m e), F w := by
  refine sum_bij (fun z _ e => List.ofFn (z e)) (fun z _ => ?_) (fun z _ z' _ h => ?_)
    (fun w hw => ?_) fun _ _ => rfl
  · exact Fintype.mem_piFinset.2 fun e => mem_words.2 List.length_ofFn
  · exact funext fun e => List.ofFn_injective (congrFun h e)
  · have h1 : ∀ e, ∃ z : Fin (m e) → C e, List.ofFn z = w e := fun e => by
      simpa [words] using Fintype.mem_piFinset.1 hw e
    choose z hz using h1
    exact ⟨z, mem_univ _, funext hz⟩

open scoped Classical in
/-- Words in several necks are cut at the base point. -/
private theorem sum_walks_eq {ι K : Type*} [Fintype ι] {C : ι → Type*} [∀ i, Fintype (C i)]
    {start stop : ∀ i, C i → K} {o : K} {next : K → K} (hC : ∀ i c, stop i c = next (start i c))
    (ho : ∀ i c, ∃! a : Fin 4, next^[a] (start i c) = o) {n : ι → ℕ} (hn : ∀ i, 3 ≤ n i)
    (p q : ι → K) (F : (∀ i, List (C i)) → ℂ) :
    (∑ w ∈ Fintype.piFinset fun i => words (C i) (n i),
      if ∀ i, IsWalk (start i) (stop i) (p i) (w i) (q i) then F w else 0) =
    ∑ a : ι → Fin 4, ∑ u ∈ Fintype.piFinset fun j : ι × ℤˣ =>
      words (C j.1) (if j.2 = 1 then a j.1 else n j.1 - a j.1),
      if ∀ j : ι × ℤˣ, IsWalk (start j.1) (stop j.1) (if j.2 = 1 then p j.1 else o) (u j)
        (if j.2 = 1 then o else q j.1) then F fun i => u (i, 1) ++ u (i, -1) else 0 := by
  have h0 : (-1 : ℤˣ) ≠ 1 := by decide
  have huniq (i : ι) {w : List (C i)} (hw : IsWalk (start i) (stop i) (p i) w (q i))
      (hwn : w.length = n i) : ∃! a : Fin 4, next^[a] (p i) = o := by
    cases w with
    | nil => exact absurd (hn i) (by simp [← hwn])
    | cons c w => exact hw.1 ▸ ho i c
  simp only [← sum_filter]
  rw [sum_sigma']
  symm
  have hmem {x : Σ _ : ι → Fin 4, ∀ j : ι × ℤˣ, List (C j.1)} (hx : x ∈ univ.sigma fun a =>
      {u ∈ Fintype.piFinset fun j : ι × ℤˣ =>
        words (C j.1) (if j.2 = 1 then a j.1 else n j.1 - a j.1) | ∀ j : ι × ℤˣ,
          IsWalk (start j.1) (stop j.1) (if j.2 = 1 then p j.1 else o) (u j)
            (if j.2 = 1 then o else q j.1)}) (i : ι) :
      (x.2 (i, 1)).length = x.1 i ∧ (x.2 (i, -1)).length = n i - x.1 i ∧
        IsWalk (start i) (stop i) (p i) (x.2 (i, 1)) o ∧
        IsWalk (start i) (stop i) o (x.2 (i, -1)) (q i) := by
    simp only [mem_sigma, mem_univ, true_and, mem_filter, Fintype.mem_piFinset, mem_words] at hx
    have h1 := hx.1 (i, 1)
    have h2 := hx.1 (i, -1)
    have h3 := hx.2 (i, 1)
    have h4 := hx.2 (i, -1)
    simp only [if_true, h0, if_false] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hlen (a : Fin 4) (i : ι) : a + (n i - a) = n i := by
    have := hn i
    omega
  refine sum_bij (fun x _ i => x.2 (i, 1) ++ x.2 (i, -1)) (fun x hx => ?_) (fun x hx x' hx' h => ?_)
    (fun w hw => ?_) fun _ _ => rfl
  · refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_words.2 ?_, fun i => ?_⟩
    · obtain ⟨h1, h2, -⟩ := hmem hx i
      rw [List.length_append, h1, h2, hlen]
    · obtain ⟨-, -, h3, h4⟩ := hmem hx i
      exact h3.append h4
  · obtain ⟨a, u⟩ := x
    obtain ⟨a', u'⟩ := x'
    obtain rfl : a = a' := funext fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := hmem hx i
      obtain ⟨h1', -, h3', -⟩ := hmem hx' i
      exact (huniq i (h3.append h4) (by rw [List.length_append, h1, h2, hlen])).unique
        (h1 ▸ h3.iterate_length (hC i)) (h1' ▸ h3'.iterate_length (hC i))
    refine congrArg (Sigma.mk a) (funext fun ⟨i, t⟩ => ?_)
    obtain ⟨h1, h2⟩ := List.append_inj (congrFun h i) ((hmem hx i).1.trans (hmem hx' i).1.symm)
    obtain rfl | rfl := Int.units_eq_one_or t
    exacts [h1, h2]
  · simp only [mem_filter, Fintype.mem_piFinset, mem_words] at hw
    choose a ha using fun i => (huniq i (hw.2 i) (hw.1 i)).exists
    have hl (i : ι) : ((w i).take (a i)).length = a i := by
      have := hn i
      rw [List.length_take, hw.1 i]
      omega
    have hcut (i : ι) : IsWalk (start i) (stop i) (p i) ((w i).take (a i)) o ∧
        IsWalk (start i) (stop i) o ((w i).drop (a i)) (q i) := by
      have h1 := hw.2 i
      rw [← List.take_append_drop (a i) (w i), isWalk_append] at h1
      obtain ⟨r, h1, h2⟩ := h1
      obtain rfl : r = o := (h1.iterate_length (hC i)).symm.trans ((hl i).symm ▸ ha i)
      exact ⟨h1, h2⟩
    refine ⟨⟨a, fun j => if j.2 = 1 then (w j.1).take (a j.1) else (w j.1).drop (a j.1)⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, true_and, mem_filter, Fintype.mem_piFinset, mem_words]
      refine ⟨fun ⟨i, t⟩ => ?_, fun ⟨i, t⟩ => ?_⟩
      · obtain rfl | rfl := Int.units_eq_one_or t
        · simpa using hl i
        · simp [h0, hw.1 i]
      · obtain rfl | rfl := Int.units_eq_one_or t
        · simpa using (hcut i).1
        · simpa [h0] using (hcut i).2
    · exact funext fun i => by simp [h0]

open scoped Classical in
/-- The sum over the contents `y` of a block and over words of lengths `m e` between its ends and
the base point `o`. -/
noncomputable def blockSum {E K Y : Type*} [Fintype E] [Fintype Y] {C : E → Type*}
    [∀ e, Fintype (C e)] (start stop : ∀ e, C e → K) (σ : E → ℤˣ) (o : K) (k : Y → E → K)
    (g : Y → (∀ e, List (C e)) → ℂ) (m : E → ℕ) : ℂ :=
  ∑ y, ∑ z : ∀ e, Fin (m e) → C e,
    if ∀ e, IsWalk (start e) (stop e) (if σ e = 1 then k y e else o) (List.ofFn (z e))
      (if σ e = 1 then o else k y e) then g y fun e => List.ofFn (z e) else 0

open scoped Classical in
/-- **Words in several necks** `i`, each of which passes the base point. -/
theorem sum_words_eq_blockSum {ι R K : Type*} [Fintype ι] [Fintype R] {E : R → Type*}
    [∀ r, Fintype (E r)] {C : ι → Type*} [∀ i, Fintype (C i)] {start stop : ∀ i, C i → K}
    {o : K} {next : K → K} (hC : ∀ i c, stop i c = next (start i c))
    (ho : ∀ i c, ∃! a : Fin 4, next^[a] (start i c) = o) {η : (Σ r, E r) ≃ ι × ℤˣ} {Y : R → Type*}
    [∀ r, Fintype (Y r)] {k : ∀ r, Y r → E r → K} {S : (∀ r, Y r) → (∀ i, List (C i)) → ℂ}
    {g : ∀ r, Y r → (∀ e, List (C (η ⟨r, e⟩).1)) → ℂ} {κ : ℂ}
    (hS : ∀ (y : ∀ r, Y r) (u : ∀ j : ι × ℤˣ, List (C j.1)),
      (∀ r e, IsWalk (start _) (stop _) (if (η ⟨r, e⟩).2 = 1 then k r (y r) e else o) (u (η ⟨r, e⟩))
        (if (η ⟨r, e⟩).2 = 1 then o else k r (y r) e)) →
      S y (fun i => u (i, 1) ++ u (i, -1)) = κ * ∏ r, g r (y r) fun e => u (η ⟨r, e⟩))
    {n : ι → ℕ} (hn : ∀ i, 3 ≤ n i) :
    (∑ y : ∀ r, Y r, ∑ z : ∀ a : Σ i, Fin (n i), C a.1,
      if ∀ i, IsWalk (start i) (stop i) (k _ (y (η.symm (i, 1)).1) (η.symm (i, 1)).2)
        (List.ofFn fun j => z ⟨i, j⟩) (k _ (y (η.symm (i, -1)).1) (η.symm (i, -1)).2)
      then S y fun i => List.ofFn fun j => z ⟨i, j⟩ else 0) =
    κ * ∑ a : ι → Fin 4, ∏ r, blockSum (fun e => start (η ⟨r, e⟩).1) (fun e => stop (η ⟨r, e⟩).1)
      (fun e => (η ⟨r, e⟩).2) o (k r) (g r) fun e =>
        if (η ⟨r, e⟩).2 = 1 then a (η ⟨r, e⟩).1 else n (η ⟨r, e⟩).1 - a (η ⟨r, e⟩).1 := by
  let p (y : ∀ r, Y r) (i : ι) (t : ℤˣ) : K := k _ (y (η.symm (i, t)).1) (η.symm (i, t)).2
  -- the words in the necks
  have hL (y : ∀ r, Y r) : (∑ z : ∀ a : Σ i, Fin (n i), C a.1,
      if ∀ i, IsWalk (start i) (stop i) (p y i 1) (List.ofFn fun j => z ⟨i, j⟩) (p y i (-1))
      then S y fun i => List.ofFn fun j => z ⟨i, j⟩ else 0) =
      ∑ w ∈ Fintype.piFinset fun i => words (C i) (n i),
        if ∀ i, IsWalk (start i) (stop i) (p y i 1) (w i) (p y i (-1)) then S y w else 0 :=
    (Equiv.sum_comp (Equiv.piCurry fun i (_ : Fin (n i)) => C i) fun z => if ∀ i,
      IsWalk (start i) (stop i) (p y i 1) (List.ofFn (z i)) (p y i (-1))
      then S y fun i => List.ofFn (z i) else 0).trans (sum_ofFn_eq n fun w =>
        if ∀ i, IsWalk (start i) (stop i) (p y i 1) (w i) (p y i (-1)) then S y w else 0)
  refine (sum_congr rfl fun y _ => (hL y).trans (sum_walks_eq hC ho hn _ _ _)).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  -- the blocks
  let f (r : R) (x : Y r) (w : ∀ e, List (C (η ⟨r, e⟩).1)) : ℂ :=
    if ∀ e, IsWalk (start (η ⟨r, e⟩).1) (stop (η ⟨r, e⟩).1)
      (if (η ⟨r, e⟩).2 = 1 then k r x e else o) (w e) (if (η ⟨r, e⟩).2 = 1 then o else k r x e)
    then g r x w else 0
  have hB (r : R) : blockSum (fun e => start (η ⟨r, e⟩).1) (fun e => stop (η ⟨r, e⟩).1)
      (fun e => (η ⟨r, e⟩).2) o (k r) (g r) (fun e =>
        if (η ⟨r, e⟩).2 = 1 then (a (η ⟨r, e⟩).1 : ℕ) else n (η ⟨r, e⟩).1 - a (η ⟨r, e⟩).1) =
      ∑ x, ∑ w ∈ Fintype.piFinset fun e => words (C (η ⟨r, e⟩).1)
        (if (η ⟨r, e⟩).2 = 1 then (a (η ⟨r, e⟩).1 : ℕ) else n (η ⟨r, e⟩).1 - a (η ⟨r, e⟩).1),
          f r x w := sum_congr rfl fun x _ => sum_ofFn_eq _ (f r x)
  simp only [hB]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_univ_sum, mul_sum]
  refine sum_bij (fun u _ r e => u (η ⟨r, e⟩)) (fun u hu => ?_) (fun u _ u' _ h => ?_)
    (fun w hw => ?_) fun u _ => ?_
  · exact Fintype.mem_piFinset.2 fun r => Fintype.mem_piFinset.2 fun e =>
      Fintype.mem_piFinset.1 hu (η ⟨r, e⟩)
  · refine funext fun j => ?_
    obtain ⟨⟨r, e⟩, rfl⟩ := η.surjective j
    exact congrFun (congrFun h r) e
  · let u := Equiv.piCongrLeft (fun j : ι × ℤˣ => List (C j.1)) η fun x => w x.1 x.2
    have hu (x : Σ r, E r) : u (η x) = w x.1 x.2 := Equiv.piCongrLeft_apply_apply _ _ _ x
    refine ⟨u, Fintype.mem_piFinset.2 fun j => ?_, funext fun r => funext fun e => hu ⟨r, e⟩⟩
    obtain ⟨⟨r, e⟩, rfl⟩ := η.surjective j
    exact (hu ⟨r, e⟩).symm ▸ Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hw r) e
  · have hp (r : R) (e : E r) {t : ℤˣ} (ht : (η ⟨r, e⟩).2 = t) :
        p y (η ⟨r, e⟩).1 t = k r (y r) e := by
      subst ht
      exact congrArg (fun x : Σ r, E r => k x.1 (y x.1) x.2) (η.symm_apply_apply ⟨r, e⟩)
    have hiff : (∀ j : ι × ℤˣ, IsWalk (start j.1) (stop j.1) (if j.2 = 1 then p y j.1 1 else o)
        (u j) (if j.2 = 1 then o else p y j.1 (-1))) ↔ ∀ r e, IsWalk (start (η ⟨r, e⟩).1)
          (stop (η ⟨r, e⟩).1) (if (η ⟨r, e⟩).2 = 1 then k r (y r) e else o) (u (η ⟨r, e⟩))
            (if (η ⟨r, e⟩).2 = 1 then o else k r (y r) e) := by
      rw [← η.forall_congr_right, Sigma.forall]
      refine forall₂_congr fun r e => ?_
      obtain h1 | h1 := Int.units_eq_one_or (η ⟨r, e⟩).2
      · simp only [h1, if_true, hp r e h1]
      · have h0 : (-1 : ℤˣ) ≠ 1 := by decide
        simp only [h1, h0, if_false, hp r e h1]
    simp only [f, prod_ite_zero, mem_univ, true_implies]
    split_ifs with h1 h2 h2
    · exact hS y u h2
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · exact (mul_zero κ).symm

end FurtherProofs.PropertyP
