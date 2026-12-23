/-
The longest words of a block as operators on polynomials.
-/
import Canon.Lemmas.FoamCategories.Bending.NamedStrands
import Canon.Lemmas.Soergel.DemazureRelations

/-!
# The divided differences along the longest word of a block

The longest word of the block of positions `p, …, p + r - 1` is built by letting the first strand
pass the others. By the braid relations it may as well be built from the last strand, or by
letting the first strand pass after the others are done.

* `FoamCat.Strands.longWord`: the word; `FoamCat.Strands.wordDemazure`: the operator of a word.
* `FoamCat.Strands.wordDemazure_long_right`: the word built from the last strand.
* `FoamCat.Strands.wordDemazure_right_long`: the first strand passing last.
* `FoamCat.Strands.demazure_wordDemazure_long`: the values are symmetric in the block.
-/

universe u v w

open MvPolynomial KLRAlgebra

namespace FoamCat.Strands

/-- A longest word of the positions `p, …, p + r - 1`. -/
def longWord (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => longWord (p + 1) r ++ leftWord p r

/-- The letters of a word to the right stay in its interval. -/
theorem mem_rightWord {p n a : ℕ} (h : a ∈ rightWord p n) : p ≤ a ∧ a < p + n := by
  induction n with
  | zero => simp [rightWord] at h
  | succ n ih =>
    rcases List.mem_cons.1 (by simpa [rightWord] using h) with rfl | h
    · omega
    · have := ih h
      omega

/-- The letters of a word to the left stay in its interval. -/
theorem mem_leftWord {p n a : ℕ} (h : a ∈ leftWord p n) : p ≤ a ∧ a < p + n := by
  induction n with
  | zero => simp [leftWord] at h
  | succ n ih =>
    rw [leftWord, List.mem_append] at h
    rcases h with h | h
    · have := ih h
      omega
    · rw [List.mem_singleton] at h
      omega

/-- The letters of a longest word stay in its interval. -/
theorem mem_longWord {r : ℕ} : ∀ {p a : ℕ}, a ∈ longWord p r → p ≤ a ∧ a + 1 < p + r := by
  induction r with
  | zero => simp [longWord]
  | succ r ih =>
    intro p a h
    rcases List.mem_append.1 (by simpa [longWord] using h) with h | h
    · have := ih h
      omega
    · have := mem_leftWord h
      omega

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k] (v : ℕ → σ)

/-- The divided differences along a word; the last letter acts first. -/
noncomputable def wordDemazure : List ℕ → MvPolynomial σ k →ₗ[k] MvPolynomial σ k
  | [] => LinearMap.id
  | a :: l => (Soergel.demazure (v a) (v (a + 1))).comp (wordDemazure l)

/-- The operator of a concatenation. -/
theorem wordDemazure_append (l l' : List ℕ) (f : MvPolynomial σ k) :
    wordDemazure v (l ++ l') f = wordDemazure v l (wordDemazure v l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [wordDemazure, ih]

variable {v} {N : ℕ} (hv : Set.InjOn v (Set.Iio N))

include hv

omit [DecidableEq σ] in
/-- Neighbouring names differ. -/
theorem ne_succ {a : ℕ} (ha : a + 1 < N) : v a ≠ v (a + 1) := fun h => by
  have := hv (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 ha) h
  omega

/-- A word commutes with a distant divided difference. -/
theorem wordDemazure_comm {l : List ℕ} {q : ℕ} (hq : q + 1 < N)
    (hl : ∀ a ∈ l, (a + 1 < q ∨ q + 1 < a) ∧ a + 1 < N) (f : MvPolynomial σ k) :
    wordDemazure v l (Soergel.demazure (v q) (v (q + 1)) f) =
      Soergel.demazure (v q) (v (q + 1)) (wordDemazure v l f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := hl a List.mem_cons_self
    simp only [wordDemazure, LinearMap.comp_apply,
      ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    have hne : ∀ i j, i < N → j < N → i ≠ j → v i ≠ v j := fun i j hi hj h e => h (hv hi hj e)
    exact Soergel.demazure_comm_of_disjoint (ne_succ hv h2) (ne_succ hv hq)
      (hne a q (by omega) (by omega) (by omega)) (hne a (q + 1) (by omega) (by omega) (by omega))
      (hne (a + 1) q h2 (by omega) (by omega)) (hne (a + 1) (q + 1) h2 hq (by omega)) _

/-- Two neighbouring divided differences braid. -/
theorem demazure_braid_succ {a : ℕ} (ha : a + 2 < N) (f : MvPolynomial σ k) :
    Soergel.demazure (v a) (v (a + 1)) (Soergel.demazure (v (a + 1)) (v (a + 1 + 1))
        (Soergel.demazure (v a) (v (a + 1)) f)) =
      Soergel.demazure (v (a + 1)) (v (a + 1 + 1)) (Soergel.demazure (v a) (v (a + 1))
        (Soergel.demazure (v (a + 1)) (v (a + 1 + 1)) f)) :=
  Soergel.demazure_braid (ne_succ hv (by omega))
    (fun e => by
      have := hv (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega : a + 1 + 1 < N)) e
      omega)
    (ne_succ hv (by omega)) f

/-- A strand passing to the right moves the letters down by one. -/
theorem wordDemazure_right_shift {p j : ℕ} (hp : p ≤ j) : ∀ {r : ℕ}, j + 1 < p + r → p + r < N →
    ∀ f : MvPolynomial σ k,
      wordDemazure v (rightWord p r) (Soergel.demazure (v (j + 1)) (v (j + 1 + 1)) f) =
        Soergel.demazure (v j) (v (j + 1)) (wordDemazure v (rightWord p r) f) := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro hj hN f
    rw [rightWord, wordDemazure, LinearMap.comp_apply]
    rcases Nat.lt_or_ge (j + 1) (p + r) with h | h
    · rw [ih h (by omega), LinearMap.comp_apply]
      exact Soergel.demazure_comm_of_disjoint (ne_succ hv (by omega)) (ne_succ hv (by omega))
        (fun e => by have := hv (Set.mem_Iio.2 (by omega : p + r < N)) (Set.mem_Iio.2 (by omega)) e
                     omega)
        (fun e => by have := hv (Set.mem_Iio.2 (by omega : p + r < N)) (Set.mem_Iio.2 (by omega)) e
                     omega)
        (fun e => by have := hv (Set.mem_Iio.2 (by omega : p + r + 1 < N))
                       (Set.mem_Iio.2 (by omega)) e
                     omega)
        (fun e => by have := hv (Set.mem_Iio.2 (by omega : p + r + 1 < N))
                       (Set.mem_Iio.2 (by omega)) e
                     omega) _
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      obtain rfl : j = p + s := by omega
      simp only [rightWord, wordDemazure, LinearMap.comp_apply, ← Nat.add_assoc]
      rw [wordDemazure_comm hv (by omega) (fun a ha => by have := mem_rightWord ha; omega)]
      exact (demazure_braid_succ hv (by omega) _).symm

/-- A strand passing to the right moves a word down by one. -/
theorem wordDemazure_right_map {p r : ℕ} (hN : p + r < N) : ∀ (l : List ℕ),
    (∀ a ∈ l, p ≤ a ∧ a + 1 < p + r) → ∀ f : MvPolynomial σ k,
      wordDemazure v (rightWord p r) (wordDemazure v (l.map (· + 1)) f) =
        wordDemazure v l (wordDemazure v (rightWord p r) f)
  | [], _, _ => rfl
  | a :: l, hl, f => by
    obtain ⟨h1, h2⟩ := hl a List.mem_cons_self
    simp only [List.map_cons, wordDemazure, LinearMap.comp_apply]
    rw [wordDemazure_right_shift hv h1 h2 hN,
      wordDemazure_right_map hN l fun b hb => hl b (List.mem_cons_of_mem _ hb)]

/-- Passing to the right and back is passing back and to the right. -/
theorem wordDemazure_palindrome (p : ℕ) : ∀ {m : ℕ}, p + m + 1 < N → ∀ f : MvPolynomial σ k,
    wordDemazure v (leftWord p m) (wordDemazure v (rightWord p (m + 1)) f) =
      wordDemazure v (rightWord (p + 1) m) (wordDemazure v (leftWord p (m + 1)) f) := by
  intro m
  induction m with
  | zero => intro _ f; simp [leftWord, rightWord, wordDemazure]
  | succ m ih =>
    intro hN f
    have hR : ∀ g : MvPolynomial σ k, wordDemazure v (rightWord p (m + 1 + 1)) g =
        Soergel.demazure (v (p + m + 1)) (v (p + m + 1 + 1))
          (Soergel.demazure (v (p + m)) (v (p + m + 1)) (wordDemazure v (rightWord p m) g)) :=
      fun g => by simp [rightWord, wordDemazure, Nat.add_assoc]
    have hL : ∀ g : MvPolynomial σ k, wordDemazure v (leftWord p (m + 1)) g =
        wordDemazure v (leftWord p m) (Soergel.demazure (v (p + m)) (v (p + m + 1)) g) :=
      fun g => by simp [leftWord, wordDemazure_append, wordDemazure]
    have hR' : ∀ g : MvPolynomial σ k, wordDemazure v (rightWord p (m + 1)) g =
        Soergel.demazure (v (p + m)) (v (p + m + 1)) (wordDemazure v (rightWord p m) g) :=
      fun g => by simp [rightWord, wordDemazure]
    rw [hR, hL, demazure_braid_succ hv (by omega),
      wordDemazure_comm hv (l := leftWord p m) (q := p + m + 1) (by omega)
        (fun a ha => by have := mem_leftWord ha; omega),
      ← wordDemazure_comm hv (l := rightWord p m) (q := p + m + 1) (by omega)
        (fun a ha => by have := mem_rightWord ha; omega), ← hR', ih (by omega)]
    have hR₁ : ∀ g : MvPolynomial σ k, wordDemazure v (rightWord (p + 1) (m + 1)) g =
        Soergel.demazure (v (p + m + 1)) (v (p + m + 1 + 1))
          (wordDemazure v (rightWord (p + 1) m) g) :=
      fun g => by simp [rightWord, wordDemazure, Nat.add_right_comm p 1 m]
    have hL₁ : wordDemazure v (leftWord p (m + 1 + 1)) f = wordDemazure v (leftWord p (m + 1))
        (Soergel.demazure (v (p + m + 1)) (v (p + m + 1 + 1)) f) := by
      rw [leftWord, wordDemazure_append]
      simp [wordDemazure, Nat.add_assoc]
    rw [hR₁, hL₁]

omit hv in
/-- The longest words of blocks starting at `p` and at `p + 1` differ by the shift. -/
theorem longWord_succ_start (p : ℕ) : ∀ r, longWord (p + 1) r = (longWord p r).map (· + 1) := by
  intro r
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    have hl : ∀ n q, leftWord (q + 1) n = (leftWord q n).map (· + 1) := by
      intro n
      induction n with
      | zero => intro q; rfl
      | succ n ihn => intro q; simp [leftWord, ihn, Nat.add_right_comm q 1 n]
    simp [longWord, ih (p + 1), hl]

/-- **The longest word built from the last strand.** -/
theorem wordDemazure_long_right : ∀ {r p : ℕ}, p + r < N → ∀ f : MvPolynomial σ k,
    wordDemazure v (longWord p r) (wordDemazure v (rightWord p r) f) =
      wordDemazure v (longWord p (r + 1)) f := by
  intro r
  induction r with
  | zero => intro p _ f; simp [longWord, rightWord, leftWord, wordDemazure]
  | succ r ih =>
    intro p hN f
    rw [longWord, wordDemazure_append, wordDemazure_palindrome hv p (by omega),
      ih (p := p + 1) (by omega)]
    simp [longWord, wordDemazure_append]

/-- **The first strand passing after the others.** -/
theorem wordDemazure_right_long {r p : ℕ} (hN : p + r < N) (f : MvPolynomial σ k) :
    wordDemazure v (rightWord p r) (wordDemazure v (longWord (p + 1) r) f) =
      wordDemazure v (longWord p (r + 1)) f := by
  rw [longWord_succ_start, wordDemazure_right_map hv hN _ fun a ha => mem_longWord ha,
    wordDemazure_long_right hv hN]

/-- **The values of the longest word are killed by the crossings of its block.** -/
theorem demazure_wordDemazure_long : ∀ {r p a : ℕ}, p + r ≤ N → p ≤ a → a + 1 < p + r →
    ∀ f : MvPolynomial σ k,
      Soergel.demazure (v a) (v (a + 1)) (wordDemazure v (longWord p r) f) = 0 := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro p a hN hpa ha f
    rcases Nat.lt_or_ge p a with h | h
    · rw [longWord, wordDemazure_append, ih (p := p + 1) (by omega) h (by omega)]
    · rcases Nat.lt_or_ge (a + 1) (p + r) with h' | h'
      · rw [← wordDemazure_long_right hv (by omega), ih (p := p) (by omega) hpa h']
      · obtain ⟨rfl, rfl⟩ : a = p ∧ r = 1 := by omega
        have hne := ne_succ hv (a := a) (by omega)
        simp [longWord, leftWord, wordDemazure, Soergel.demazure_demazure hne]

end FoamCat.Strands
