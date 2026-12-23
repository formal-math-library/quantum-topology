/-
The relations of the nilHecke ring up to an idempotent.
-/
import Canon.Lemmas.KLR.NilHeckeDrag
import Mathlib.RingTheory.Idempotents

/-!
# The nilHecke relations up to an idempotent

In a quiver Hecke algebra the dots and the crossings of a block of strands of one colour satisfy
the relations of the nilHecke ring only after multiplication by the idempotent `e` of a sequence
of colours: `e * (T a * T a) = 0`, `e * (T a * X a) = e * (X (a + 1) * T a + 1)`, and so on,
where `e` commutes with these dots and crossings (`KLRAlgebra.IsNilHeckeAt`).

The elements `e * U`, for `U` commuting with `e`, form the corner ring of `e`, with unit `e`,
and there the relations hold as they stand (`KLRAlgebra.IsNilHeckeAt.isNilHecke`). An identity
`u = v` of the corner ring between elements `u = e * U` and `v = e * V` is the identity
`e * U = e * V` (`KLRAlgebra.IsCut.eq`), and `KLRAlgebra.IsCut` records that `u` is `e * U` with
`U` commuting with `e`; it is compatible with sums, products and the words
`KLRAlgebra.nilCyc`, `KLRAlgebra.nilLong`, `KLRAlgebra.nilDots`, `KLRAlgebra.nilStair`,
`KLRAlgebra.nilCycUp`. This carries the identities of the nilHecke ring to identities up to `e`.
-/

namespace KLRAlgebra

variable {A : Type*} [Ring A]

section Subring

variable (S : Subring A) {X T : ℕ → A}

/-- The word `T (j - 1) * ⋯ * T 0` lies in a subring that contains its letters. -/
theorem nilCyc_mem {j : ℕ} (hT : ∀ a, a < j → T a ∈ S) : nilCyc T j ∈ S := by
  induction j with
  | zero => exact S.one_mem
  | succ j ih => exact S.mul_mem (hT j (by omega)) (ih fun a ha => hT a (by omega))

/-- The word `T 0 * ⋯ * T (j - 1)` lies in a subring that contains its letters. -/
theorem nilCycUp_mem {j : ℕ} (hT : ∀ a, a < j → T a ∈ S) : nilCycUp T j ∈ S := by
  induction j with
  | zero => exact S.one_mem
  | succ j ih => exact S.mul_mem (ih fun a ha => hT a (by omega)) (hT j (by omega))

/-- The longest word in the crossings of `m` strands lies in a subring that contains them. -/
theorem nilLong_mem {m : ℕ} (hT : ∀ a, a + 1 < m → T a ∈ S) : nilLong T m ∈ S := by
  induction m with
  | zero => exact S.one_mem
  | succ m ih =>
    exact S.mul_mem (ih fun a ha => hT a (by omega)) (nilCyc_mem S fun a ha => hT a (by omega))

/-- The product `X 0 * ⋯ * X (j - 1)` lies in a subring that contains its factors. -/
theorem nilDots_mem {j : ℕ} (hX : ∀ a, a < j → X a ∈ S) : nilDots X j ∈ S := by
  induction j with
  | zero => exact S.one_mem
  | succ j ih => exact S.mul_mem (ih fun a ha => hX a (by omega)) (hX j (by omega))

/-- The staircase of dots on `m` strands lies in a subring that contains the dots of the
strands before the last. -/
theorem nilStair_mem {m : ℕ} (hX : ∀ a, a + 1 < m → X a ∈ S) : nilStair X m ∈ S := by
  induction m with
  | zero => exact S.one_mem
  | succ m ih =>
    exact S.mul_mem (nilDots_mem S fun a ha => hX a (by omega)) (ih fun a ha => hX a (by omega))

end Subring

section Cut

variable {e : A} (he : IsIdempotentElem e)

/-- The element `u` of the corner ring of the idempotent `e` is `e * U`, where `U` commutes
with `e`. -/
structure IsCut (u : he.Corner) (U : A) : Prop where
  val_eq : u.1 = e * U
  comm : e * U = U * e

/-- The element `e * x * e` of the corner ring of `e`. -/
def cut (x : A) : he.Corner := ⟨e * x * e, x, rfl⟩

variable {he}

/-- For `x` commuting with `e`, the element `cut he x` of the corner ring is `e * x`. -/
theorem isCut_cut {x : A} (hx : e * x = x * e) : IsCut he (cut he x) x :=
  ⟨show e * x * e = e * x by rw [mul_assoc, ← hx, ← mul_assoc, he.eq], hx⟩

namespace IsCut

variable {u v : he.Corner} {U V : A}

/-- The unit of the corner ring is `e`. -/
protected theorem one : IsCut he 1 1 :=
  ⟨show e = e * 1 by rw [mul_one], by rw [mul_one, one_mul]⟩

/-- The zero of the corner ring. -/
protected theorem zero : IsCut he 0 0 :=
  ⟨show (0 : A) = e * 0 by rw [mul_zero], by rw [mul_zero, zero_mul]⟩

/-- Products in the corner ring. -/
protected theorem mul (hu : IsCut he u U) (hv : IsCut he v V) : IsCut he (u * v) (U * V) := by
  refine ⟨?_, by rw [← mul_assoc, hu.comm, mul_assoc, hv.comm, mul_assoc]⟩
  show u.1 * v.1 = e * (U * V)
  rw [hu.val_eq, hv.val_eq, ← mul_assoc, mul_assoc e U e, ← hu.comm, ← mul_assoc, he.eq,
    mul_assoc]

/-- Sums in the corner ring. -/
protected theorem add (hu : IsCut he u U) (hv : IsCut he v V) : IsCut he (u + v) (U + V) := by
  refine ⟨?_, by rw [mul_add, add_mul, hu.comm, hv.comm]⟩
  show u.1 + v.1 = e * (U + V)
  rw [hu.val_eq, hv.val_eq, mul_add]

/-- Integer multiples in the corner ring. -/
protected theorem zsmul (z : ℤ) (hu : IsCut he u U) : IsCut he (z • u) (z • U) := by
  refine ⟨?_, by rw [mul_smul_comm, smul_mul_assoc, hu.comm]⟩
  show z • u.1 = e * (z • U)
  rw [hu.val_eq, mul_smul_comm]

/-- Powers in the corner ring. -/
protected theorem pow (hu : IsCut he u U) (c : ℕ) : IsCut he (u ^ c) (U ^ c) := by
  induction c with
  | zero => simpa using IsCut.one (he := he)
  | succ c ih => simpa [pow_succ] using ih.mul hu

/-- An identity `u = v` of the corner ring is the identity `e * U = e * V`. -/
theorem eq (hu : IsCut he u U) (hv : IsCut he v V) (h : u = v) : e * U = e * V := by
  rw [← hu.val_eq, ← hv.val_eq, h]

/-- An identity `e * U = e * V` is an identity of the corner ring. -/
theorem ext (hu : IsCut he u U) (hv : IsCut he v V) (h : e * U = e * V) : u = v :=
  Subtype.ext (by rw [hu.val_eq, hv.val_eq, h])

variable {t x : ℕ → he.Corner} {T X : ℕ → A}

/-- The word `T (j - 1) * ⋯ * T 0` in the corner ring. -/
protected theorem nilCyc {j : ℕ} (h : ∀ a, a < j → IsCut he (t a) (T a)) :
    IsCut he (nilCyc t j) (nilCyc T j) := by
  induction j with
  | zero => exact IsCut.one
  | succ j ih => exact (h j (by omega)).mul (ih fun a ha => h a (by omega))

/-- The word `T 0 * ⋯ * T (j - 1)` in the corner ring. -/
protected theorem nilCycUp {j : ℕ} (h : ∀ a, a < j → IsCut he (t a) (T a)) :
    IsCut he (nilCycUp t j) (nilCycUp T j) := by
  induction j with
  | zero => exact IsCut.one
  | succ j ih => exact (ih fun a ha => h a (by omega)).mul (h j (by omega))

/-- The longest word in the crossings of `m` strands in the corner ring. -/
protected theorem nilLong {m : ℕ} (h : ∀ a, a + 1 < m → IsCut he (t a) (T a)) :
    IsCut he (nilLong t m) (nilLong T m) := by
  induction m with
  | zero => exact IsCut.one
  | succ m ih =>
    exact (ih fun a ha => h a (by omega)).mul (IsCut.nilCyc fun a ha => h a (by omega))

/-- The product `X 0 * ⋯ * X (j - 1)` in the corner ring. -/
protected theorem nilDots {j : ℕ} (h : ∀ a, a < j → IsCut he (x a) (X a)) :
    IsCut he (nilDots x j) (nilDots X j) := by
  induction j with
  | zero => exact IsCut.one
  | succ j ih => exact (ih fun a ha => h a (by omega)).mul (h j (by omega))

/-- The staircase of dots on `m` strands in the corner ring. -/
protected theorem nilStair {m : ℕ} (h : ∀ a, a + 1 < m → IsCut he (x a) (X a)) :
    IsCut he (nilStair x m) (nilStair X m) := by
  induction m with
  | zero => exact IsCut.one
  | succ m ih =>
    exact (IsCut.nilDots fun a ha => h a (by omega)).mul (ih fun a ha => h a (by omega))

end IsCut

end Cut

/-- The relations of the nilHecke ring on `n` strands up to an idempotent `e`: the elements
`X a` (`a < n`) and `T a` (`a + 1 < n`) commute with `e`, and the relations that involve the
square of a crossing, a crossing and a dot on one of its strands, or three crossings hold after
multiplication by `e`. -/
structure IsNilHeckeAt (e : A) (X T : ℕ → A) (n : ℕ) : Prop where
  idem : e * e = e
  dot_idem : ∀ a, a < n → e * X a = X a * e
  cross_idem : ∀ a, a + 1 < n → e * T a = T a * e
  dot_comm : ∀ a b, a < n → b < n → X a * X b = X b * X a
  cross_sq : ∀ a, a + 1 < n → e * (T a * T a) = 0
  cross_comm : ∀ a b, a + 1 < b → b + 1 < n → T a * T b = T b * T a
  cross_dot : ∀ a b, a + 1 < n → b < n → b ≠ a → b ≠ a + 1 → T a * X b = X b * T a
  cross_dot_lo : ∀ a, a + 1 < n → e * (T a * X a) = e * (X (a + 1) * T a + 1)
  dot_cross_lo : ∀ a, a + 1 < n → e * (X a * T a) = e * (T a * X (a + 1) + 1)
  braid : ∀ a, a + 2 < n → e * (T a * T (a + 1) * T a) = e * (T (a + 1) * T a * T (a + 1))

namespace IsNilHeckeAt

variable {e : A} {X T : ℕ → A} {n : ℕ} (h : IsNilHeckeAt e X T n)

include h

/-- The element `e` is an idempotent. -/
theorem isIdempotentElem : IsIdempotentElem e := h.idem

/-- A dot of the block in the corner ring. -/
theorem isCut_dot {a : ℕ} (ha : a < n) :
    IsCut h.isIdempotentElem (cut h.isIdempotentElem (X a)) (X a) :=
  isCut_cut (h.dot_idem a ha)

/-- A crossing of the block in the corner ring. -/
theorem isCut_cross {a : ℕ} (ha : a + 1 < n) :
    IsCut h.isIdempotentElem (cut h.isIdempotentElem (T a)) (T a) :=
  isCut_cut (h.cross_idem a ha)

/-- In the corner ring of `e` the dots and the crossings satisfy the relations of the nilHecke
ring. -/
theorem isNilHecke :
    IsNilHecke (fun a => cut h.isIdempotentElem (X a)) (fun a => cut h.isIdempotentElem (T a))
      n where
  dot_comm a b ha hb :=
    ((h.isCut_dot ha).mul (h.isCut_dot hb)).ext ((h.isCut_dot hb).mul (h.isCut_dot ha))
      (by rw [h.dot_comm a b ha hb])
  cross_sq a ha :=
    ((h.isCut_cross ha).mul (h.isCut_cross ha)).ext IsCut.zero
      (by rw [h.cross_sq a ha, mul_zero])
  cross_comm a b hab hb :=
    ((h.isCut_cross (by omega)).mul (h.isCut_cross hb)).ext
      ((h.isCut_cross hb).mul (h.isCut_cross (by omega))) (by rw [h.cross_comm a b hab hb])
  cross_dot a b ha hb h1 h2 :=
    ((h.isCut_cross ha).mul (h.isCut_dot hb)).ext ((h.isCut_dot hb).mul (h.isCut_cross ha))
      (by rw [h.cross_dot a b ha hb h1 h2])
  cross_dot_lo a ha :=
    ((h.isCut_cross ha).mul (h.isCut_dot (by omega))).ext
      (((h.isCut_dot ha).mul (h.isCut_cross ha)).add IsCut.one) (h.cross_dot_lo a ha)
  dot_cross_lo a ha :=
    ((h.isCut_dot (by omega)).mul (h.isCut_cross ha)).ext
      (((h.isCut_cross ha).mul (h.isCut_dot ha)).add IsCut.one) (h.dot_cross_lo a ha)
  braid a ha :=
    (((h.isCut_cross (by omega)).mul (h.isCut_cross ha)).mul (h.isCut_cross (by omega))).ext
      (((h.isCut_cross ha).mul (h.isCut_cross (by omega))).mul (h.isCut_cross ha))
      (h.braid a ha)

/-- The word `T (j - 1) * ⋯ * T 0` of the block in the corner ring. -/
theorem isCut_nilCyc {j : ℕ} (hj : j ≤ n - 1) :
    IsCut h.isIdempotentElem (nilCyc (fun a => cut h.isIdempotentElem (T a)) j) (nilCyc T j) :=
  IsCut.nilCyc fun _ ha => h.isCut_cross (by omega)

/-- The word `T 0 * ⋯ * T (j - 1)` of the block in the corner ring. -/
theorem isCut_nilCycUp {j : ℕ} (hj : j ≤ n - 1) :
    IsCut h.isIdempotentElem (nilCycUp (fun a => cut h.isIdempotentElem (T a)) j)
      (nilCycUp T j) :=
  IsCut.nilCycUp fun _ ha => h.isCut_cross (by omega)

/-- The longest word in the crossings of the first `m` strands of the block in the corner
ring. -/
theorem isCut_nilLong {m : ℕ} (hm : m ≤ n) :
    IsCut h.isIdempotentElem (nilLong (fun a => cut h.isIdempotentElem (T a)) m)
      (nilLong T m) :=
  IsCut.nilLong fun _ ha => h.isCut_cross (by omega)

/-- The staircase of dots on the first `m` strands of the block in the corner ring. -/
theorem isCut_nilStair {m : ℕ} (hm : m ≤ n) :
    IsCut h.isIdempotentElem (nilStair (fun a => cut h.isIdempotentElem (X a)) m)
      (nilStair X m) :=
  IsCut.nilStair fun _ ha => h.isCut_dot (by omega)

/-- The idempotent of the first `m` strands of the block, the staircase of dots followed by the
longest word, in the corner ring. -/
theorem isCut_stair_mul_long {m : ℕ} (hm : m ≤ n) :
    IsCut h.isIdempotentElem
      (nilStair (fun a => cut h.isIdempotentElem (X a)) m *
        nilLong (fun a => cut h.isIdempotentElem (T a)) m) (nilStair X m * nilLong T m) :=
  (h.isCut_nilStair hm).mul (h.isCut_nilLong hm)

/-- The longest word commutes with `e`. -/
theorem nilLong_comm {m : ℕ} (hm : m ≤ n) : e * nilLong T m = nilLong T m * e :=
  (h.isCut_nilLong hm).comm

/-- Up to `e`, the longest word on `m` strands followed by a crossing of two of them is
zero. -/
theorem nilLong_mul_cross {m a : ℕ} (ha : a + 1 < m) (hm : m ≤ n) :
    e * (nilLong T m * T a) = 0 := by
  have h1 := ((h.isCut_nilLong hm).mul (h.isCut_cross (by omega))).eq IsCut.zero
    (h.isNilHecke.nilLong_mul_cross ha hm)
  rwa [mul_zero] at h1

/-- Up to `e`, the staircase of dots followed by the longest word on `m` strands is an
idempotent. -/
theorem stair_mul_long_mul_self {m : ℕ} (hm : m ≤ n) :
    e * (nilStair X m * nilLong T m * (nilStair X m * nilLong T m)) =
      e * (nilStair X m * nilLong T m) :=
  ((h.isCut_stair_mul_long hm).mul (h.isCut_stair_mul_long hm)).eq (h.isCut_stair_mul_long hm)
    (h.isNilHecke.stair_mul_long_mul_self hm)

/-- Up to `e`, an element `M` commuting with `e` that is killed by the crossings of the first
`m` strands on its right is unchanged by the idempotent of these strands on its right. -/
theorem mul_stair_mul_long {m : ℕ} (hm : m ≤ n) {M : A} (hM : e * M = M * e)
    (hT : ∀ a, a + 1 < m → e * (M * T a) = 0) :
    e * (M * nilStair X m * nilLong T m) = e * M := by
  have hc := isCut_cut (he := h.isIdempotentElem) hM
  refine ((hc.mul (h.isCut_nilStair hm)).mul (h.isCut_nilLong hm)).eq hc
    (h.isNilHecke.mul_nilStair_mul_nilLong hm _ fun a ha => ?_)
  exact (hc.mul (h.isCut_cross (by omega))).ext IsCut.zero (by rw [hT a ha, mul_zero])

/-- Up to `e`, the longest word on `m` strands, the staircase of dots and the longest word
again are the longest word. -/
theorem long_mul_stair_mul_long {m : ℕ} (hm : m ≤ n) :
    e * (nilLong T m * nilStair X m * nilLong T m) = e * nilLong T m :=
  h.mul_stair_mul_long hm (h.nilLong_comm hm) fun _ ha => h.nilLong_mul_cross ha hm

/-- Up to `e`: dots on the strand `q` of the block followed by the word that drags this strand
to the first place, after an element `M` commuting with `e` that the crossings of the first
`q + 1` strands kill on its right, give `(-1) ^ q • M` for `q` dots and zero for fewer. -/
theorem mul_dot_pow_mul_nilCyc {q : ℕ} (hq : q < n) {M : A} (hM : e * M = M * e)
    (hT : ∀ a, a < q → e * (M * T a) = 0) {c : ℕ} (hc : c ≤ q) :
    e * (M * X q ^ c * nilCyc T q) = if c = q then ((-1 : ℤ) ^ q) • (e * M) else 0 := by
  have hcM := isCut_cut (he := h.isIdempotentElem) hM
  have h1 := h.isNilHecke.mul_dot_pow_mul_nilCyc hq (cut h.isIdempotentElem M)
    (fun a ha => (hcM.mul (h.isCut_cross (by omega))).ext IsCut.zero
      (by rw [hT a ha, mul_zero])) hc
  have h2 := (hcM.mul ((h.isCut_dot hq).pow c)).mul (h.isCut_nilCyc (j := q) (by omega))
  by_cases hcq : c = q
  · rw [if_pos hcq] at h1 ⊢
    rw [h2.eq (hcM.zsmul _) h1, mul_smul_comm]
  · rw [if_neg hcq] at h1 ⊢
    rw [h2.eq IsCut.zero h1, mul_zero]

/-- Up to `e`: dots on the first strand of the block followed by the word that drags this
strand to the place `q`, after an element `M` commuting with `e` that the crossings of the
first `q + 1` strands kill on its right, give `M` for `q` dots and zero for fewer. -/
theorem mul_dot_pow_mul_nilCycUp {q : ℕ} (hq : q < n) {M : A} (hM : e * M = M * e)
    (hT : ∀ a, a < q → e * (M * T a) = 0) {c : ℕ} (hc : c ≤ q) :
    e * (M * X 0 ^ c * nilCycUp T q) = if c = q then e * M else 0 := by
  have hcM := isCut_cut (he := h.isIdempotentElem) hM
  have h1 := h.isNilHecke.mul_dot_pow_mul_nilCycUp hq (cut h.isIdempotentElem M)
    (fun a ha => (hcM.mul (h.isCut_cross (by omega))).ext IsCut.zero
      (by rw [hT a ha, mul_zero])) hc
  have h2 := (hcM.mul ((h.isCut_dot (a := 0) (by omega)).pow c)).mul
    (h.isCut_nilCycUp (j := q) (by omega))
  by_cases hcq : c = q
  · rw [if_pos hcq] at h1 ⊢
    exact h2.eq hcM h1
  · rw [if_neg hcq] at h1 ⊢
    rw [h2.eq IsCut.zero h1, mul_zero]

/-- Up to `e`, the word `T 0 * ⋯ * T (q - 1)` followed by a crossing `T a` of two strands that
it has moved is the crossing `T (a + 1)` followed by the word. -/
theorem nilCycUp_mul_cross {q a : ℕ} (ha : a + 1 < q) (hq : q < n) :
    e * (nilCycUp T q * T a) = e * (T (a + 1) * nilCycUp T q) :=
  ((h.isCut_nilCycUp (j := q) (by omega)).mul (h.isCut_cross (by omega))).eq
    ((h.isCut_cross (by omega)).mul (h.isCut_nilCycUp (j := q) (by omega)))
    (h.isNilHecke.nilCycUp_mul_cross ha hq)

/-- Up to `e`, two strands dragged to the front one after the other cross first. -/
theorem nilCyc_mul_nilCyc_succ {b : ℕ} (hb : b + 1 < n) :
    e * (nilCyc T b * nilCyc T (b + 1)) =
      e * (T b * nilCyc T b * nilCyc (fun a => T (1 + a)) b) :=
  ((h.isCut_nilCyc (j := b) (by omega)).mul (h.isCut_nilCyc (j := b + 1) (by omega))).eq
    (((h.isCut_cross hb).mul (h.isCut_nilCyc (j := b) (by omega))).mul
      (IsCut.nilCyc fun a ha => h.isCut_cross (a := 1 + a) (by omega)))
    (h.isNilHecke.nilCyc_mul_nilCyc_succ hb)

end IsNilHeckeAt

end KLRAlgebra
