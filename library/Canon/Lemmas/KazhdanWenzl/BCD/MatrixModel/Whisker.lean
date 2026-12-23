/-
Whiskering of arrays by identities.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.WordArray

/-!
# Whiskering of arrays

* `KazhdanWenzl.WordArray.padL a f`: `f` with `a` strands on the left.
* `KazhdanWenzl.WordArray.padR m n f b`: `f`, of degrees `m` and `n`, with `b` strands on the
  right.

Their compatibility with composition and juxtaposition is recorded, in the forms used by the
calculus of braiding data.
-/

namespace KazhdanWenzl

namespace WordArray

universe u w

variable {k : Type u} [CommRing k] {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- An array with `a` strands on the left. -/
def padL (a : ℕ) (f : Arr k ι) : Arr k ι := kron a a (one k ι a) f

/-- An array of degrees `m` and `n` with `b` strands on the right. -/
def padR (m n : ℕ) (f : Arr k ι) (b : ℕ) : Arr k ι := kron m n f (one k ι b)

omit [Fintype ι] in
/-- Strands on the left add to both degrees. -/
theorem padL_mem (a : ℕ) {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) :
    padL a f ∈ space k ι (a + m) (a + n) :=
  kron_mem (one_mem a) hf

omit [Fintype ι] in
/-- Strands on the right add to both degrees. -/
theorem padR_mem {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) (b : ℕ) :
    padR m n f b ∈ space k ι (m + b) (n + b) :=
  kron_mem hf (one_mem b)

omit [Fintype ι] in
/-- No strand on the left changes nothing. -/
theorem padL_zero (f : Arr k ι) : padL 0 f = f := one_zero_kron f

omit [Fintype ι] in
/-- No strand on the right changes nothing. -/
theorem padR_zero {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) : padR m n f 0 = f :=
  kron_one_zero hf

omit [Fintype ι] in
/-- Adding strands on the left twice adds their sum. -/
theorem padL_padL (a b : ℕ) (f : Arr k ι) : padL a (padL b f) = padL (a + b) f := by
  rw [padL, padL, padL, ← kron_assoc, kron_one_one]

omit [Fintype ι] in
/-- Adding strands on the right twice adds their sum. -/
theorem padR_padR (m n : ℕ) (f : Arr k ι) (b c : ℕ) :
    padR (m + b) (n + b) (padR m n f b) c = padR m n f (b + c) := by
  rw [padR, padR, padR, kron_assoc, kron_one_one]

omit [Fintype ι] in
/-- Adding strands on the two sides commutes. -/
theorem padR_padL (a m n : ℕ) (f : Arr k ι) (b : ℕ) :
    padR (a + m) (a + n) (padL a f) b = padL a (padR m n f b) :=
  kron_assoc _ _ _ _ _ _ _

omit [Fintype ι] in
/-- Strands on the left of an identity give an identity. -/
theorem padL_one (a n : ℕ) : padL a (one k ι n) = one k ι (a + n) := kron_one_one a n

omit [Fintype ι] in
/-- Strands on the right of an identity give an identity. -/
theorem padR_one (n b : ℕ) : padR n n (one k ι n) b = one k ι (n + b) := kron_one_one n b

omit [Fintype ι] in
/-- Padding on the left is additive. -/
theorem padL_add (a : ℕ) (f g : Arr k ι) : padL a (f + g) = padL a f + padL a g :=
  kron_add _ _ _ _ _

omit [Fintype ι] in
/-- Padding on the left respects differences. -/
theorem padL_sub (a : ℕ) (f g : Arr k ι) : padL a (f - g) = padL a f - padL a g :=
  kron_sub _ _ _ _ _

omit [Fintype ι] in
/-- Padding on the left respects scalars. -/
theorem padL_smul (a : ℕ) (c : k) (f : Arr k ι) : padL a (c • f) = c • padL a f :=
  kron_smul _ _ _ _ _

omit [Fintype ι] in
/-- Padding on the right is additive. -/
theorem padR_add (m n : ℕ) (f g : Arr k ι) (b : ℕ) :
    padR m n (f + g) b = padR m n f b + padR m n g b :=
  add_kron _ _ _ _ _

omit [Fintype ι] in
/-- Padding on the right respects differences. -/
theorem padR_sub (m n : ℕ) (f g : Arr k ι) (b : ℕ) :
    padR m n (f - g) b = padR m n f b - padR m n g b :=
  sub_kron _ _ _ _ _

omit [Fintype ι] in
/-- Padding on the right respects scalars. -/
theorem padR_smul (m n : ℕ) (c : k) (f : Arr k ι) (b : ℕ) :
    padR m n (c • f) b = c • padR m n f b :=
  smul_kron _ _ _ _ _

/-- Padding on the left commutes with composition. -/
theorem comp_padL (a n : ℕ) (f g : Arr k ι) :
    comp (a + n) (padL a f) (padL a g) = padL a (comp n f g) := by
  rw [padL, padL, padL, comp_kron, one_comp (one_mem a)]

/-- Padding on the right commutes with composition. -/
theorem comp_padR (m n p : ℕ) (f g : Arr k ι) (b : ℕ) :
    comp (n + b) (padR m n f b) (padR n p g b) = padR m p (comp n f g) b := by
  rw [padR, padR, padR, comp_kron, one_comp (one_mem b)]

/-- Arrays on disjoint strands: the left one first. -/
theorem padR_comp_padL {m n p q : ℕ} {f g : Arr k ι} (hf : f ∈ space k ι m n)
    (hg : g ∈ space k ι p q) : comp (n + p) (padR m n f p) (padL n g) = kron m n f g := by
  rw [padR, padL, comp_kron, comp_one hf, one_comp hg]

/-- Arrays on disjoint strands: the right one first. -/
theorem padL_comp_padR {m n p q : ℕ} {f g : Arr k ι} (hf : f ∈ space k ι m n)
    (hg : g ∈ space k ι p q) : comp (m + q) (padL m g) (padR m n f q) = kron m n f g := by
  rw [padR, padL, comp_kron, one_comp hf, comp_one hg]

end WordArray

end KazhdanWenzl
