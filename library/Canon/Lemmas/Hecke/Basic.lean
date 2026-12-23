import Canon.Hecke.Algebra
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Basic lemmas on the type A Hecke algebra

The defining relations for the generators `HeckeAlgebraB.T`, the extensionality principle for
algebra maps out of `HeckeAlgebraB R a b n`, and induction on its elements.  The last part shows
that the products of descending words `T i * T (i - 1) * ⋯` with increasing tops span the
algebra (`HeckeAlgebraB.span_range_descending_words`): these are lifts of a system of reduced
words for the `n !` permutations.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- The quadratic relation `T i * T i = a • T i + b`. -/
theorem T_mul_self (i : Fin (n - 1)) :
    T a b i * T a b i = a • T a b i + algebraMap R (HeckeAlgebraB R a b n) b := by
  have h : Rel R a b n (FreeAlgebra.ι R i * FreeAlgebra.ι R i)
      (a • FreeAlgebra.ι R i + algebraMap R _ b) := Or.inl ⟨i, rfl, rfl⟩
  have := RingQuot.mkAlgHom_rel R h
  rw [map_mul, map_add, map_smul, AlgHom.commutes] at this
  exact this

/-- The braid relation between neighbouring generators. -/
theorem T_braid (i j : Fin (n - 1)) (h : j.val = Nat.succ i.val) :
    T a b i * T a b j * T a b i = T a b j * T a b i * T a b j := by
  have h' : Rel R a b n (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i)
      (FreeAlgebra.ι R j * FreeAlgebra.ι R i * FreeAlgebra.ι R j) :=
    Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩)
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- Generators whose indices differ by at least two commute. -/
theorem T_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    T a b i * T a b j = T a b j * T a b i := by
  have h' : Rel R a b n (FreeAlgebra.ι R i * FreeAlgebra.ι R j)
      (FreeAlgebra.ι R j * FreeAlgebra.ι R i) :=
    Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩)
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- Two algebra maps out of the Hecke algebra agree as soon as they agree on the generators. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : HeckeAlgebraB R a b n →ₐ[R] A}
    (h : ∀ i, f (T a b i) = g (T a b i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  exact h i

end HeckeAlgebraB

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- The quotient map from the free algebra on the generators onto the Hecke algebra. -/
def mkHom (n : ℕ) : FreeAlgebra R (Fin (n - 1)) →ₐ[R] HeckeAlgebraB R a b n :=
  RingQuot.mkAlgHom R (Rel R a b n)

/-- The quotient map sends a free generator to the corresponding generator `T i`. -/
theorem mkHom_ι (i : Fin (n - 1)) : mkHom a b n (FreeAlgebra.ι R i) = T a b i :=
  rfl

/-- The quotient map from the free algebra is surjective. -/
theorem mkHom_surjective : Function.Surjective (mkHom a b n) :=
  RingQuot.mkAlgHom_surjective R (Rel R a b n)

/-- The generators `T i` generate the Hecke algebra as an algebra. -/
theorem adjoin_range_T : Algebra.adjoin R (Set.range (T a b (n := n))) = ⊤ := by
  have h : Set.range (T a b (n := n)) = mkHom a b n '' Set.range (FreeAlgebra.ι R) := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
    (AlgHom.range_eq_top _).mpr (mkHom_surjective a b)]

/-- Induction on the elements of the Hecke algebra: a property that holds for scalars and
generators and is stable under sums and products holds for every element. -/
theorem induction_on {p : HeckeAlgebraB R a b n → Prop} (x : HeckeAlgebraB R a b n)
    (scalar : ∀ r, p (algebraMap R (HeckeAlgebraB R a b n) r)) (gen : ∀ i, p (T a b i))
    (add : ∀ x y, p x → p y → p (x + y)) (mul : ∀ x y, p x → p y → p (x * y)) : p x := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T a b (n := n))) := by
    rw [adjoin_range_T]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact gen i
  | algebraMap r => exact scalar r
  | add y z _ _ hy hz => exact add y z hy hz
  | mul y z _ _ hy hz => exact mul y z hy hz

/-- If `b` is invertible then each generator is a unit, with inverse `⅟b • (T i - a)`. -/
theorem T_mul_inv [Invertible b] (i : Fin (n - 1)) :
    T a b i * (⅟b • (T a b i - a • (1 : HeckeAlgebraB R a b n))) = 1 := by
  rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, T_mul_self, add_sub_cancel_left,
    Algebra.algebraMap_eq_smul_one, smul_smul, invOf_mul_self, one_smul]

/-- If `b` is invertible then `⅟b • (T i - a)` is also a left inverse of the generator. -/
theorem inv_mul_T [Invertible b] (i : Fin (n - 1)) :
    (⅟b • (T a b i - a • (1 : HeckeAlgebraB R a b n))) * T a b i = 1 := by
  rw [smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, T_mul_self, add_sub_cancel_left,
    Algebra.algebraMap_eq_smul_one, smul_smul, invOf_mul_self, one_smul]

end HeckeAlgebraB

namespace HeckeAlgebraB

namespace Descending

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] (g : ℕ → A)

/-- The descending word `g i * g (i - 1) * ⋯ * g (i - k + 1)` with `k` letters. -/
def descWord (i k : ℕ) : A := ((List.range k).map fun j => g (i - j)).prod

/-- The descending word without letters is `1`. -/
theorem descWord_zero (i : ℕ) : descWord g i 0 = 1 := by simp [descWord]

/-- A descending word with one more letter. -/
theorem descWord_succ (i k : ℕ) : descWord g i (k + 1) = descWord g i k * g (i - k) := by
  simp [descWord, List.range_succ]

/-- The product of the descending words with tops `0, 1, …, j - 1` and `c 0, …, c (j - 1)`
letters. -/
def word (c : ℕ → ℕ) (j : ℕ) : A := ((List.range j).map fun i => descWord g i (c i)).prod

/-- The product of no descending word is `1`. -/
theorem word_zero (c : ℕ → ℕ) : word g c 0 = 1 := by simp [word]

/-- The product of descending words with one more factor. -/
theorem word_succ (c : ℕ → ℕ) (j : ℕ) :
    word g c (j + 1) = word g c j * descWord g j (c j) := by
  simp [word, List.range_succ]

/-- The product of the descending words with tops below `j` depends only on the numbers of
letters of these words. -/
theorem word_congr {c c' : ℕ → ℕ} {j : ℕ} (h : ∀ i < j, c i = c' i) :
    word g c j = word g c' j := by
  unfold word
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

variable {g} {a b : R} {N : ℕ}

/-- A generator commutes with a descending word all of whose letters are at least two above
it. -/
theorem descWord_mul_of_lt (hc : ∀ i j, i + 2 ≤ j → j < N → g i * g j = g j * g i) {i : ℕ}
    (hi : i < N) {k l : ℕ} (h : l + k + 1 ≤ i) : descWord g i k * g l = g l * descWord g i k := by
  induction k with
  | zero => simp [descWord_zero]
  | succ k ih =>
    rw [descWord_succ, mul_assoc, ← hc l (i - k) (by omega) (by omega), ← mul_assoc,
      ih (by omega), mul_assoc]

/-- A descending word times its last letter, by the quadratic relation. -/
theorem descWord_succ_mul_self (hq : ∀ i < N, g i * g i = a • g i + b • 1) {i : ℕ} (hi : i < N)
    (k : ℕ) :
    descWord g i (k + 1) * g (i - k) = a • descWord g i (k + 1) + b • descWord g i k := by
  rw [descWord_succ, mul_assoc, hq (i - k) (by omega), mul_add, mul_smul_comm, mul_smul_comm,
    mul_one]

/-- A letter of a descending word, other than the last one, moves across the word from the right
to the left, and its index drops by one. -/
theorem descWord_mul_of_gt
    (hb : ∀ i, i + 1 < N → g i * g (i + 1) * g i = g (i + 1) * g i * g (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < N → g i * g j = g j * g i) {i : ℕ} (hi : i < N) {k l : ℕ}
    (hk : k ≤ i + 1) (h : i + 1 < l + k) (hl : l ≤ i) :
    descWord g i k * g l = g (l - 1) * descWord g i k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (i + 1) (l + k) with h' | h'
    · rw [descWord_succ, mul_assoc, hc (i - k) l (by omega) (by omega), ← mul_assoc,
        ih (by omega) h', mul_assoc]
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 : i - k = l := by omega
      have h2 : i - (k + 1) = l - 1 := by omega
      have h3 : l - 1 + 1 = l := by omega
      have hbr := hb (l - 1) (by omega)
      rw [h3] at hbr
      calc descWord g i (k + 1 + 1) * g l
          = descWord g i k * (g l * g (l - 1) * g l) := by
            rw [descWord_succ, descWord_succ, h1, h2]
            simp only [mul_assoc]
        _ = descWord g i k * g (l - 1) * g l * g (l - 1) := by
            rw [← hbr]
            simp only [mul_assoc]
        _ = g (l - 1) * descWord g i (k + 1 + 1) := by
            rw [descWord_mul_of_lt hc hi (by omega), descWord_succ, descWord_succ, h1, h2]
            simp only [mul_assoc]

variable (R g) in
/-- The span of the products of descending words with tops `0, …, j - 1`, the word with top `i`
having at most `i + 1` letters. -/
def wordSpan (j : ℕ) : Submodule R A :=
  Submodule.span R {x | ∃ c : ℕ → ℕ, (∀ i < j, c i ≤ i + 1) ∧ x = word g c j}

/-- The empty product lies in the span of the products of descending words. -/
theorem one_mem_wordSpan (j : ℕ) : (1 : A) ∈ wordSpan R g j := by
  refine Submodule.subset_span ⟨fun _ => 0, fun _ _ => Nat.zero_le _, ?_⟩
  induction j with
  | zero => rw [word_zero]
  | succ j ih => rw [word_succ, ← ih, descWord_zero, mul_one]

/-- Appending a descending word with top `j` to products of descending words with tops below
`j`. -/
theorem mul_descWord_mem_wordSpan {j k : ℕ} (hk : k ≤ j + 1) {x : A}
    (hx : x ∈ wordSpan R g j) : x * descWord g j k ∈ wordSpan R g (j + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    refine Submodule.subset_span ⟨Function.update c j k, fun i hi => ?_, ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · simpa using hk
      · rw [Function.update_of_ne hij]
        exact hc i (by omega)
    · rw [word_succ, Function.update_self,
        word_congr g (c := Function.update c j k) (c' := c)
          (fun i hi => Function.update_of_ne (by omega) _ _)]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

/-- The span of the products of descending words with tops below `j` is stable under right
multiplication by the generators with index below `j`. -/
theorem mul_mem_wordSpan (hq : ∀ i < N, g i * g i = a • g i + b • 1)
    (hb : ∀ i, i + 1 < N → g i * g (i + 1) * g i = g (i + 1) * g i * g (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < N → g i * g j = g j * g i) {j : ℕ} (hj : j ≤ N) {l : ℕ}
    (hl : l < j) {x : A} (hx : x ∈ wordSpan R g j) : x * g l ∈ wordSpan R g j := by
  induction j generalizing l x with
  | zero => omega
  | succ j ih =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hcb, rfl⟩ := hx
      have hw : word g c j ∈ wordSpan R g j :=
        Submodule.subset_span ⟨c, fun i hi => hcb i (by omega), rfl⟩
      have hk := hcb j (by omega)
      rw [word_succ, mul_assoc]
      rcases lt_trichotomy (l + c j) j with h | h | h
      · rw [descWord_mul_of_lt hc (by omega) (by omega), ← mul_assoc]
        exact mul_descWord_mem_wordSpan hk (ih (by omega) (by omega) hw)
      · have hl' : l = j - c j := by omega
        rw [hl', ← descWord_succ]
        exact mul_descWord_mem_wordSpan (by omega) hw
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
        · obtain ⟨k, hk'⟩ : ∃ k, c j = k + 1 := ⟨c j - 1, by omega⟩
          have hl' : l = j - k := by omega
          rw [hk', hl', descWord_succ_mul_self hq (by omega), mul_add, mul_smul_comm,
            mul_smul_comm]
          refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
          · exact mul_descWord_mem_wordSpan (by omega) hw
          · exact mul_descWord_mem_wordSpan (by omega) hw
        · rw [descWord_mul_of_gt hb hc (by omega) hk (by omega) (by omega), ← mul_assoc]
          exact mul_descWord_mem_wordSpan hk (ih (by omega) (by omega) hw)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_mul]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r hx

end Descending

variable {R : Type*} [CommRing R] (a b : R)

/-- The products `w_0 * w_1 * ⋯ * w_(n-2)` of descending words `w_i = T i * T (i - 1) * ⋯` with at
most `i + 1` letters span the Hecke algebra on `n` strands. -/
theorem span_range_descending_words (n : ℕ) :
    Submodule.span R (Set.range fun c : (i : Fin (n - 1)) → Fin (i.val + 2) =>
      ((List.finRange (n - 1)).map fun i => ((List.range (c i).val).map fun j =>
        T a b (⟨i.val - j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin (n - 1))).prod).prod) =
      ⊤ := by
  set g : ℕ → HeckeAlgebraB R a b n := fun i => if h : i < n - 1 then T a b ⟨i, h⟩ else 0 with hg
  have hgi : ∀ i (h : i < n - 1), g i = T a b ⟨i, h⟩ := fun i h => by simp [hg, h]
  have hq : ∀ i < n - 1, g i * g i = a • g i + b • 1 := fun i hi => by
    rw [hgi i hi, T_mul_self, Algebra.algebraMap_eq_smul_one]
  have hb : ∀ i, i + 1 < n - 1 → g i * g (i + 1) * g i = g (i + 1) * g i * g (i + 1) :=
    fun i hi => by
      rw [hgi i (by omega), hgi (i + 1) hi]
      exact T_braid a b ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  have hc : ∀ i j, i + 2 ≤ j → j < n - 1 → g i * g j = g j * g i := fun i j hij hj => by
    rw [hgi i (by omega), hgi j hj]
    exact T_comm a b ⟨i, by omega⟩ ⟨j, hj⟩ hij
  have key : ∀ x y : HeckeAlgebraB R a b n, y ∈ Descending.wordSpan R g (n - 1) →
      y * x ∈ Descending.wordSpan R g (n - 1) := by
    intro x
    induction x using induction_on a b with
    | scalar r =>
      intro y hy
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hy
    | gen i =>
      intro y hy
      rw [← hgi i.val i.2]
      exact Descending.mul_mem_wordSpan hq hb hc le_rfl i.2 hy
    | add x y hx hy =>
      intro z hz
      rw [mul_add]
      exact add_mem (hx z hz) (hy z hz)
    | mul x y hx hy =>
      intro z hz
      rw [← mul_assoc]
      exact hy _ (hx z hz)
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Descending.wordSpan R g (n - 1) := by
    have := key x 1 (Descending.one_mem_wordSpan (n - 1))
    rwa [one_mul] at this
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨c, hcb, rfl⟩
  refine ⟨fun i => ⟨c i.val, by have := hcb i.val i.2; omega⟩, ?_⟩
  simp only [Descending.word, Descending.descWord]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro j _
  exact (hgi (i.val - j) (lt_of_le_of_lt (Nat.sub_le _ _) i.2)).symm

end HeckeAlgebraB
