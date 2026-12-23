/-
Lemmas on series of cyclic words and on operations given on cyclic words.
-/
import Canon.GoldmanTuraev.AlgebraicOperations
import Canon.Lemmas.KashiwaraVergne.FreeLie

/-!
# Cyclic words

The class `|a|` of a series does not see the order of a product, a word goes to its cyclic word,
and an operation of degree `-1` on series is given by the operation on words whenever this
depends only on the cyclic word.
-/

open Finset

namespace KV

variable {K : Type*} [Field K] {X : Type*} [DecidableEq X]

/-- A coefficient of the class of a series, as a sum over the words of the cyclic word. -/
theorem Ass.cyclicClass_apply (a : Ass K X) (c : Cycle X) :
    Ass.cyclicClass a c = ∑ w ∈ c.lists.toFinset, Ass.coeff w a := by
  simp [Ass.cyclicClass]

/-- The class of a word is its cyclic word. -/
theorem Ass.cyclicClass_prod_gen (w : List X) (c : Cycle X) :
    Ass.cyclicClass (w.map (Ass.gen (K := K))).prod c = if (↑w : Cycle X) = c then 1 else 0 := by
  rw [Ass.cyclicClass_apply]
  simp only [Ass.coeff_prod_map_gen, Finset.sum_ite_eq', Multiset.mem_toFinset,
    Cycle.mem_lists_iff_coe_eq]

omit [DecidableEq X] in
/-- Rotating a word does not move it out of its cyclic word. -/
theorem coe_rotate (w : List X) (i : ℕ) : (↑(w.rotate i) : Cycle X) = ↑w :=
  Cycle.coe_eq_coe.2 (List.IsRotated.forall w i)

/-- The class `|a b|` equals `|b a|`. -/
theorem Ass.cyclicClass_mul_comm (a b : Ass K X) :
    Ass.cyclicClass (a * b) = Ass.cyclicClass (b * a) := by
  ext c
  have hlen : ∀ w ∈ c.lists.toFinset, w.length = c.length := fun w hw => by
    rw [← Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw), Cycle.length_coe]
  have hsum : ∀ a b : Ass K X, Ass.cyclicClass (a * b) c =
      ∑ p ∈ c.lists.toFinset ×ˢ range (c.length + 1),
        Ass.coeff (p.1.take p.2) a * Ass.coeff (p.1.drop p.2) b := by
    intro a b
    rw [Ass.cyclicClass_apply, Finset.sum_product]
    exact sum_congr rfl fun w hw => by rw [Ass.coeff_mul, hlen w hw]
  have hrot : ∀ (w : List X) (i : ℕ), w ∈ c.lists.toFinset → i ≤ c.length →
      (w.rotate i).rotate (c.length - i) = w := fun w i hw hi => by
    rw [List.rotate_rotate, Nat.add_sub_cancel' hi, ← hlen w hw, List.rotate_length]
  rw [hsum, hsum]
  refine Finset.sum_nbij' (fun p => (p.1.rotate p.2, c.length - p.2))
    (fun p => (p.1.rotate p.2, c.length - p.2)) ?_ ?_ ?_ ?_ ?_
  iterate 2
    intro p hp
    simp only [mem_product, mem_range, Multiset.mem_toFinset,
      Cycle.mem_lists_iff_coe_eq] at hp ⊢
    exact ⟨(coe_rotate p.1 p.2).trans hp.1, by omega⟩
  iterate 2
    rintro ⟨w, i⟩ hp
    simp only [mem_product, mem_range] at hp
    simp only [hrot w i hp.1 (by omega), Prod.mk.injEq, true_and]
    omega
  rintro ⟨w, i⟩ hp
  simp only [mem_product, mem_range] at hp
  have hi : i ≤ w.length := by rw [hlen w hp.1]; omega
  simp only [List.rotate_eq_drop_append_take hi]
  rw [← hlen w hp.1, List.take_left' (by simp), List.drop_left' (by simp), mul_comm]

/-- A cyclic word is one of the cyclic words of length `d` exactly when it has length `d`. -/
theorem mem_cyclicWords {n d : ℕ} {c : Cycle (Fin n)} : c ∈ cyclicWords n d ↔ c.length = d := by
  simp only [cyclicWords, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · rintro rfl
    induction c using Quotient.inductionOn with
    | h w => exact ⟨fun i => w.get i, congrArg Cycle.ofList (List.ofFn_get w)⟩

omit [DecidableEq X] in
/-- The chosen word of a cyclic word belongs to it. -/
theorem coe_cycleWord (c : Cycle X) : (↑(cycleWord c) : Cycle X) = c :=
  Quotient.out_eq c

omit [DecidableEq X] in
/-- The chosen word of a cyclic word has its length. -/
theorem length_cycleWord (c : Cycle X) : (cycleWord c).length = c.length := by
  rw [← Cycle.length_coe, coe_cycleWord]

omit [DecidableEq X] in
/-- The chosen word of the cyclic word of `w` is a rotation of `w`. -/
theorem exists_cycleWord_eq_rotate (w : List X) :
    ∃ i, cycleWord (↑w : Cycle X) = w.rotate i := by
  obtain ⟨i, hi⟩ := (Cycle.coe_eq_coe.1 (coe_cycleWord (↑w : Cycle X))).symm
  exact ⟨i, hi.symm⟩

end KV

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- On two cyclic words the extended bracket is the given one, in the degree where this lives. -/
theorem extendBracket_single (β : Cycle (Fin n) → Cycle (Fin n) → Cycle (Fin n) → K)
    (u v c : Cycle (Fin n)) :
    extendBracket β (Pi.single u 1) (Pi.single v 1) c =
      if u.length + v.length = c.length + 1 then β u v c else 0 := by
  unfold extendBracket
  split_ifs with h
  · rw [sum_eq_single u.length, sum_eq_single u, sum_eq_single v]
    · simp
    · intro v' _ hv
      simp [hv]
    · intro hv
      exact absurd (mem_cyclicWords.2 (by omega)) hv
    · intro u' _ hu
      simp [hu]
    · intro hu
      exact absurd (mem_cyclicWords.2 rfl) hu
    · intro p _ hp
      refine sum_eq_zero fun u' hu' => ?_
      have hu : u' ≠ u := fun e => hp (by rw [← mem_cyclicWords.1 hu', e])
      simp [hu]
    · intro hu
      exact absurd (mem_range.2 (by omega)) hu
  · refine sum_eq_zero fun p hp => sum_eq_zero fun u' hu' => sum_eq_zero fun v' hv' => ?_
    simp only [mem_cyclicWords] at hu' hv'
    rw [mem_range] at hp
    rcases eq_or_ne u' u with rfl | hu
    · rw [Pi.single_eq_of_ne (M := fun _ => K) (i := v) (i' := v'), mul_zero, zero_mul]
      rintro rfl
      omega
    · rw [Pi.single_eq_of_ne hu, zero_mul, zero_mul]

/-- On a cyclic word the extended cobracket is the given one, in the degree where this lives. -/
theorem extendCobracket_single (β : Cycle (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K)
    (u : Cycle (Fin n)) (cd : Cycle (Fin n) × Cycle (Fin n)) :
    extendCobracket β (Pi.single u 1) cd =
      if u.length = cd.1.length + cd.2.length + 1 then β u cd else 0 := by
  unfold extendCobracket
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_cyclicWords]

/-- Two sums over a period that differ by a shift of the index are equal. -/
theorem sum_map_range_eq_of_shift {M : Type*} [AddCommGroup M] {F F' : ℕ → M} {m : ℕ} (j : ℕ)
    (hF : ∀ k, F k = F' (k + j)) (hper : ∀ k, F' (k + m) = F' k) :
    ((List.range m).map F).sum = ((List.range m).map F').sum := by
  rw [funext hF]
  simpa only [List.sum_toFinset _ List.nodup_range, ← List.toFinset_range] using
    Finset.sum_range_add_of_periodic F' m j hper

/-- The bracket of two words depends only on their cyclic words. -/
theorem wordBracket_rotate (z w : List (Fin n)) (i j : ℕ) :
    wordBracket (K := K) (z.rotate i) (w.rotate j) = wordBracket z w := by
  ext c
  simp only [wordBracket, List.length_rotate, List.rotate_rotate]
  refine sum_map_range_eq_of_shift i (fun a => ?_) fun a => by
    simp only [List.rotate_add_length_right]
  rw [add_comm i a]
  exact sum_map_range_eq_of_shift j (fun b => by rw [add_comm j b]) fun b => by
    simp only [List.rotate_add_length_right]

/-- The cobracket of a word depends only on its cyclic word. -/
theorem wordCobracket_rotate (z : List (Fin n)) (i : ℕ) :
    wordCobracket (K := K) (z.rotate i) = wordCobracket z := by
  ext cd
  simp only [wordCobracket, List.length_rotate, List.rotate_rotate]
  exact sum_map_range_eq_of_shift i (fun a => by rw [add_comm i a]) fun a => by
    simp only [List.rotate_add_length_right]

/-- The bracket of two words has no term of another length. -/
theorem wordBracket_eq_zero_of_length (z w : List (Fin n)) (c : Cycle (Fin n))
    (h : z.length + w.length ≠ c.length + 1) : wordBracket (K := K) z w c = 0 := by
  refine List.sum_eq_zero fun t ht => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
  refine List.sum_eq_zero fun t' ht' => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht'
  rcases hz : z.rotate j with - | ⟨x, A⟩
  · rfl
  rcases hw : w.rotate k with - | ⟨y, B⟩
  · rfl
  have hz' := congrArg List.length hz
  have hw' := congrArg List.length hw
  simp only [List.length_rotate, List.length_cons] at hz' hw'
  dsimp only
  split_ifs with h1 h2 h3
  all_goals first
    | rfl
    | (subst_vars; simp at h; omega)
    | simp

/-- The cobracket of a word has no term of another total length. -/
theorem wordCobracket_eq_zero_of_length (z : List (Fin n))
    (cd : Cycle (Fin n) × Cycle (Fin n))
    (h : z.length ≠ cd.1.length + cd.2.length + 1) : wordCobracket (K := K) z cd = 0 := by
  refine List.sum_eq_zero fun t ht => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
  rcases hz : z.rotate j with - | ⟨x, A⟩
  · rfl
  have hz' := congrArg List.length hz
  simp only [List.length_rotate, List.length_cons] at hz'
  dsimp only
  refine List.sum_eq_zero fun t' ht' => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht'
  rw [List.mem_range] at hk
  split_ifs with h1 h2 h3
  all_goals first
    | rfl
    | (subst_vars; simp at h; omega)
    | simp

/-- On two cyclic words the necklace bracket is the bracket of any two of their words. -/
theorem necklaceBracket_single (z w : List (Fin n)) (c : Cycle (Fin n)) :
    necklaceBracket (Pi.single (↑z) (1 : K)) (Pi.single (↑w) 1) c = wordBracket z w c := by
  obtain ⟨i, hi⟩ := exists_cycleWord_eq_rotate z
  obtain ⟨j, hj⟩ := exists_cycleWord_eq_rotate w
  rw [necklaceBracket, extendBracket_single, hi, hj, wordBracket_rotate]
  by_cases h : (↑z : Cycle (Fin n)).length + (↑w : Cycle (Fin n)).length = c.length + 1
  · rw [if_pos h]
  · rw [if_neg h, wordBracket_eq_zero_of_length z w c]
    simpa only [Cycle.length_coe] using h

/-- The negative of the necklace bracket is the extension of the negated brackets of words. -/
theorem neg_necklaceBracket :
    (-necklaceBracket : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)) =
      extendBracket fun u v c => -wordBracket (cycleWord u) (cycleWord v) c := by
  funext a b c
  simp [necklaceBracket, extendBracket]

/-- On a cyclic word the divergence cobracket is the cobracket of any of its words. -/
theorem divCobracket_single (z : List (Fin n)) (cd : Cycle (Fin n) × Cycle (Fin n)) :
    divCobracket (Pi.single (↑z) (1 : K)) cd = wordCobracket z cd := by
  obtain ⟨i, hi⟩ := exists_cycleWord_eq_rotate z
  rw [divCobracket, extendCobracket_single, hi, wordCobracket_rotate]
  by_cases h : (↑z : Cycle (Fin n)).length = cd.1.length + cd.2.length + 1
  · rw [if_pos h]
  · rw [if_neg h, wordCobracket_eq_zero_of_length z cd]
    simpa only [Cycle.length_coe] using h

end GoldmanTuraev
