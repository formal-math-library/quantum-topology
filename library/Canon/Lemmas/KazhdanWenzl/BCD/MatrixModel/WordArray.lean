/-
Arrays indexed by pairs of words: composition and juxtaposition.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Arrays indexed by pairs of words

For a ring `k` and a finite type `ι`, an array is a function `List ι → List ι → k`: the matrix
coefficients, for all degrees at once, of maps between the tensor powers of the free module on
`ι`; `f K L` is the coefficient from the word `K` to the word `L`.

* `KazhdanWenzl.WordArray.words ι n`: the words of length `n`.
* `KazhdanWenzl.WordArray.space k ι m n`: the arrays supported on the pairs of words of lengths
  `m` and `n`.
* `KazhdanWenzl.WordArray.comp n f g`: the composite of `f` and `g` through the degree `n`.
* `KazhdanWenzl.WordArray.kron m n f g`: the juxtaposition of `f`, of degrees `m` and `n`, and
  `g`. It is strictly associative, so the categories built on arrays need no casts between the
  degrees `(a + b) + c` and `a + (b + c)`.
* `KazhdanWenzl.WordArray.one n`: the identity of degree `n`.
-/

namespace KazhdanWenzl

namespace WordArray

universe u w

/-- An array: a coefficient for each pair of words, the source first. -/
abbrev Arr (k : Type u) (ι : Type w) : Type (max u w) := List ι → List ι → k

variable {k : Type u} [CommRing k] {ι : Type w} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The words of length `n`. -/
def words (n : ℕ) : Finset (List ι) :=
  (Finset.univ : Finset (Fin n → ι)).image List.ofFn

/-- The words of a degree are those of that length. -/
theorem mem_words {n : ℕ} {L : List ι} : L ∈ words ι n ↔ L.length = n := by
  constructor
  · intro h
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.2 ⟨fun i => L[i.1], Finset.mem_univ _, List.ofFn_getElem⟩

/-- The only word of degree zero is empty. -/
theorem words_zero : words ι 0 = {[]} := by
  ext L
  rw [mem_words, Finset.mem_singleton, List.length_eq_zero_iff]

/-- A sum over the words of a sum of lengths splits into a double sum. -/
theorem sum_words_add {M : Type*} [AddCommMonoid M] (n q : ℕ) (F : List ι → List ι → M) :
    ∑ J ∈ words ι (n + q), F (J.take n) (J.drop n) =
      ∑ A ∈ words ι n, ∑ B ∈ words ι q, F A B := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun J => (J.take n, J.drop n)) (fun P => P.1 ++ P.2) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rw [mem_words] at hJ
    simp only [Finset.mem_product, mem_words]
    constructor
    · rw [List.length_take, hJ]; omega
    · rw [List.length_drop, hJ]; omega
  · intro P hP
    simp only [Finset.mem_product, mem_words] at hP
    rw [mem_words, List.length_append, hP.1, hP.2]
  · intro J _
    exact List.take_append_drop n J
  · intro P hP
    simp only [Finset.mem_product, mem_words] at hP
    refine Prod.ext ?_ ?_
    · exact List.take_left' hP.1
    · exact List.drop_left' hP.1
  · intro J _
    rfl

variable (k ι) in
/-- The arrays supported on the pairs of words of lengths `m` and `n`. -/
def space (m n : ℕ) : Submodule k (Arr k ι) where
  carrier := {f | ∀ K L, f K L ≠ 0 → K.length = m ∧ L.length = n}
  zero_mem' := fun K L h => absurd rfl h
  add_mem' := fun {f g} hf hg K L h => by
    by_cases h' : f K L = 0
    · exact hg K L (by simpa [h'] using h)
    · exact hf K L h'
  smul_mem' := fun c f hf K L h => by
    refine hf K L fun h' => h ?_
    simp [h']

omit [Fintype ι] [DecidableEq ι] in
/-- An array has given degrees exactly when it vanishes off words of these lengths. -/
theorem mem_space {m n : ℕ} {f : Arr k ι} :
    f ∈ space k ι m n ↔ ∀ K L, f K L ≠ 0 → K.length = m ∧ L.length = n :=
  Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
/-- An array vanishes on sources of other length. -/
theorem apply_eq_zero_left {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) {K : List ι}
    (hK : K.length ≠ m) (L : List ι) : f K L = 0 :=
  not_not.1 fun h => hK (hf K L h).1

omit [Fintype ι] [DecidableEq ι] in
/-- An array vanishes on targets of other length. -/
theorem apply_eq_zero_right {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) (K : List ι)
    {L : List ι} (hL : L.length ≠ n) : f K L = 0 :=
  not_not.1 fun h => hL (hf K L h).2

omit [Fintype ι] [DecidableEq ι] in
/-- Two arrays of the same degrees are equal when they agree on the words of these lengths. -/
theorem space_ext {m n : ℕ} {f g : Arr k ι} (hf : f ∈ space k ι m n) (hg : g ∈ space k ι m n)
    (h : ∀ K L, K.length = m → L.length = n → f K L = g K L) : f = g := by
  funext K L
  by_cases hK : K.length = m
  · by_cases hL : L.length = n
    · exact h K L hK hL
    · rw [apply_eq_zero_right hf K hL, apply_eq_zero_right hg K hL]
  · rw [apply_eq_zero_left hf hK, apply_eq_zero_left hg hK]

/-- Composition through the degree `n`: first `f`, then `g`. -/
def comp (n : ℕ) (f g : Arr k ι) : Arr k ι :=
  fun K L => ∑ J ∈ words ι n, f K J * g J L

variable (k ι) in
/-- The identity of degree `n`. -/
def one (n : ℕ) : Arr k ι := fun K L => if K = L ∧ K.length = n then 1 else 0

/-- Juxtaposition of `f`, of degrees `m` and `n`, and `g`. -/
def kron (m n : ℕ) (f g : Arr k ι) : Arr k ι :=
  fun K L => f (K.take m) (L.take n) * g (K.drop m) (L.drop n)

/-- The entries of a composite. -/
theorem comp_apply (n : ℕ) (f g : Arr k ι) (K L : List ι) :
    comp n f g K L = ∑ J ∈ words ι n, f K J * g J L := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of a juxtaposition. -/
theorem kron_apply (m n : ℕ) (f g : Arr k ι) (K L : List ι) :
    kron m n f g K L = f (K.take m) (L.take n) * g (K.drop m) (L.drop n) := rfl

omit [Fintype ι] in
/-- The entries of an identity. -/
theorem one_apply (n : ℕ) (K L : List ι) :
    one k ι n K L = if K = L ∧ K.length = n then 1 else 0 := rfl

/-- A composite has the outer degrees. -/
theorem comp_mem {m n p : ℕ} {f g : Arr k ι} (hf : f ∈ space k ι m n)
    (hg : g ∈ space k ι n p) : comp n f g ∈ space k ι m p := by
  intro K L h
  obtain ⟨J, -, hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨(hf K J (left_ne_zero_of_mul hJ)).1, (hg J L (right_ne_zero_of_mul hJ)).2⟩

omit [Fintype ι] in
/-- An identity has equal degrees. -/
theorem one_mem (n : ℕ) : one k ι n ∈ space k ι n n := by
  intro K L h
  rw [one_apply] at h
  split_ifs at h with h'
  · exact ⟨h'.2, h'.1 ▸ h'.2⟩
  · exact absurd rfl h

omit [Fintype ι] [DecidableEq ι] in
/-- A juxtaposition has the sums of the degrees. -/
theorem kron_mem {m n p q : ℕ} {f g : Arr k ι} (hf : f ∈ space k ι m n)
    (hg : g ∈ space k ι p q) : kron m n f g ∈ space k ι (m + p) (n + q) := by
  intro K L h
  have h1 := hf _ _ (left_ne_zero_of_mul h)
  have h2 := hg _ _ (right_ne_zero_of_mul h)
  rw [List.length_take, List.length_take] at h1
  rw [List.length_drop, List.length_drop] at h2
  omega

/-- Composition is associative. -/
theorem comp_assoc (m n : ℕ) (f g h : Arr k ι) :
    comp n (comp m f g) h = comp m f (comp n g h) := by
  funext K L
  simp only [comp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc]

/-- The identity is a left unit on arrays of matching degree. -/
theorem one_comp {n p : ℕ} {f : Arr k ι} (hf : f ∈ space k ι n p) :
    comp n (one k ι n) f = f := by
  funext K L
  by_cases hK : K.length = n
  · rw [comp_apply, Finset.sum_eq_single K]
    · simp [one_apply, hK]
    · intro J _ hJ
      simp [one_apply, Ne.symm hJ]
    · intro h
      exact absurd (mem_words.2 hK) h
  · rw [comp_apply, apply_eq_zero_left hf hK]
    exact Finset.sum_eq_zero fun J _ => by simp [one_apply, hK]

/-- The identity is a right unit on arrays of matching degree. -/
theorem comp_one {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) :
    comp n f (one k ι n) = f := by
  funext K L
  by_cases hL : L.length = n
  · rw [comp_apply, Finset.sum_eq_single L]
    · simp [one_apply, hL]
    · intro J _ hJ
      simp [one_apply, hJ]
    · intro h
      exact absurd (mem_words.2 hL) h
  · rw [comp_apply, apply_eq_zero_right hf K hL]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [one_apply, if_neg, mul_zero]
    rintro ⟨rfl, h⟩
    exact hL h

omit [Fintype ι] [DecidableEq ι] in
/-- Juxtaposition is strictly associative. -/
theorem kron_assoc (m n p q : ℕ) (f g h : Arr k ι) :
    kron (m + p) (n + q) (kron m n f g) h = kron m n f (kron p q g h) := by
  funext K L
  simp only [kron_apply, List.take_take, List.drop_take, List.drop_drop, Nat.min_eq_left
    (Nat.le_add_right m p), Nat.min_eq_left (Nat.le_add_right n q), Nat.add_sub_cancel_left,
    mul_assoc]

omit [Fintype ι] in
/-- The empty identity is a left unit of juxtaposition. -/
theorem one_zero_kron (f : Arr k ι) : kron 0 0 (one k ι 0) f = f := by
  funext K L
  simp [kron_apply, one_apply]

omit [Fintype ι] in
/-- The empty identity is a right unit of juxtaposition. -/
theorem kron_one_zero {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) :
    kron m n f (one k ι 0) = f := by
  refine space_ext (kron_mem hf (one_mem 0)) hf fun K L hK hL => ?_
  subst hK hL
  simp [kron_apply, one_apply, List.take_length, List.drop_length]

omit [Fintype ι] in
/-- Juxtaposed identities are an identity. -/
theorem kron_one_one (m p : ℕ) :
    kron m m (one k ι m) (one k ι p) = one k ι (m + p) := by
  refine space_ext (kron_mem (one_mem m) (one_mem p)) (one_mem _) fun K L hK hL => ?_
  simp only [kron_apply, one_apply, List.length_take, List.length_drop, hK]
  rw [Nat.min_eq_left (Nat.le_add_right m p), Nat.add_sub_cancel_left]
  by_cases h : K = L
  · simp [h]
  · simp only [h, if_false, and_true]
    split_ifs with h1 h2
    · exact absurd (by rw [← List.take_append_drop m K, ← List.take_append_drop m L, h1, h2]) h
    · simp
    · simp
    · simp

/-- The interchange law of composition and juxtaposition. -/
theorem comp_kron (m n q r : ℕ) (f g f' g' : Arr k ι) :
    comp (n + q) (kron m n f g) (kron n r f' g') = kron m r (comp n f f') (comp q g g') := by
  funext K L
  rw [comp_apply, kron_apply, comp_apply, comp_apply, Finset.sum_mul_sum]
  simp only [kron_apply]
  rw [sum_words_add n q fun A B =>
    f (K.take m) A * g (K.drop m) B * (f' A (L.take r) * g' B (L.drop r))]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => mul_mul_mul_comm _ _ _ _

/-- Composition is additive in the first array. -/
theorem add_comp (n : ℕ) (f f' g : Arr k ι) : comp n (f + f') g = comp n f g + comp n f' g := by
  funext K L
  simp [comp_apply, add_mul, Finset.sum_add_distrib]

/-- Composition is additive in the second array. -/
theorem comp_add (n : ℕ) (f g g' : Arr k ι) : comp n f (g + g') = comp n f g + comp n f g' := by
  funext K L
  simp [comp_apply, mul_add, Finset.sum_add_distrib]

/-- Composition is homogeneous in the first array. -/
theorem smul_comp (n : ℕ) (c : k) (f g : Arr k ι) : comp n (c • f) g = c • comp n f g := by
  funext K L
  simp [comp_apply, Finset.mul_sum, mul_assoc]

/-- Composition is homogeneous in the second array. -/
theorem comp_smul (n : ℕ) (c : k) (f g : Arr k ι) : comp n f (c • g) = c • comp n f g := by
  funext K L
  simp [comp_apply, Finset.mul_sum, mul_left_comm]

/-- Composition takes differences in the first array to differences. -/
theorem sub_comp (n : ℕ) (f f' g : Arr k ι) : comp n (f - f') g = comp n f g - comp n f' g := by
  funext K L
  simp [comp_apply, sub_mul, Finset.sum_sub_distrib]

/-- Composition takes differences in the second array to differences. -/
theorem comp_sub (n : ℕ) (f g g' : Arr k ι) : comp n f (g - g') = comp n f g - comp n f g' := by
  funext K L
  simp [comp_apply, mul_sub, Finset.sum_sub_distrib]

/-- A composite with zero first is zero. -/
@[simp] theorem zero_comp (n : ℕ) (g : Arr k ι) : comp n 0 g = 0 := by
  funext K L
  simp [comp_apply]

/-- A composite with zero second is zero. -/
@[simp] theorem comp_zero (n : ℕ) (f : Arr k ι) : comp n f 0 = 0 := by
  funext K L
  simp [comp_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- Juxtaposition is additive in the first array. -/
theorem add_kron (m n : ℕ) (f f' g : Arr k ι) :
    kron m n (f + f') g = kron m n f g + kron m n f' g := by
  funext K L
  simp [kron_apply, add_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Juxtaposition is additive in the second array. -/
theorem kron_add (m n : ℕ) (f g g' : Arr k ι) :
    kron m n f (g + g') = kron m n f g + kron m n f g' := by
  funext K L
  simp [kron_apply, mul_add]

omit [Fintype ι] [DecidableEq ι] in
/-- Juxtaposition takes differences in the first array to differences. -/
theorem sub_kron (m n : ℕ) (f f' g : Arr k ι) :
    kron m n (f - f') g = kron m n f g - kron m n f' g := by
  funext K L
  simp [kron_apply, sub_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Juxtaposition takes differences in the second array to differences. -/
theorem kron_sub (m n : ℕ) (f g g' : Arr k ι) :
    kron m n f (g - g') = kron m n f g - kron m n f g' := by
  funext K L
  simp [kron_apply, mul_sub]

omit [Fintype ι] [DecidableEq ι] in
/-- Juxtaposition is homogeneous in the first array. -/
theorem smul_kron (m n : ℕ) (c : k) (f g : Arr k ι) :
    kron m n (c • f) g = c • kron m n f g := by
  funext K L
  simp [kron_apply, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- Juxtaposition is homogeneous in the second array. -/
theorem kron_smul (m n : ℕ) (c : k) (f g : Arr k ι) :
    kron m n f (c • g) = c • kron m n f g := by
  funext K L
  simp [kron_apply, mul_left_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- A juxtaposition with zero first is zero. -/
@[simp] theorem zero_kron (m n : ℕ) (g : Arr k ι) : kron m n 0 g = 0 := by
  funext K L
  simp [kron_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- A juxtaposition with zero second is zero. -/
@[simp] theorem kron_zero (m n : ℕ) (f : Arr k ι) : kron m n f 0 = 0 := by
  funext K L
  simp [kron_apply]

/-- The arrays of given degrees are determined by their values on finitely many pairs of words,
linearly. -/
def spaceRestrict (m n : ℕ) :
    space k ι m n →ₗ[k] ({K // K ∈ words ι m} → {L // L ∈ words ι n} → k) where
  toFun f K L := f.1 K.1 L.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An array of given degrees is determined by its entries on words of these lengths. -/
theorem spaceRestrict_injective (m n : ℕ) :
    Function.Injective (spaceRestrict (k := k) (ι := ι) m n) := by
  intro f g h
  refine Subtype.ext (space_ext f.2 g.2 fun K L hK hL => ?_)
  exact congrFun (congrFun h ⟨K, mem_words.2 hK⟩) ⟨L, mem_words.2 hL⟩

instance instFiniteDimensionalSpace {k : Type u} [Field k] (m n : ℕ) :
    FiniteDimensional k (space k ι m n) :=
  FiniteDimensional.of_injective (spaceRestrict m n) (spaceRestrict_injective m n)

end WordArray

end KazhdanWenzl
