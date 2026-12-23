/-
The series of a marking of a string picture and its chords to the extra strand.
-/
import Canon.Lemmas.Jacobi.Forest.TopDeg
import Canon.Lemmas.Kontsevich.Milnor.HierarchyInduction
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZ
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The series of a marking

Let `Θ` be a family of noncommutative series along the edges of a string picture `N`, given by
coefficients, for instance a solution of the Wirtinger–KZ system.  The *series of a marking*
(a list of marks `(e, t)`) is the product `Θ e₁ t₁ ⋯ Θ eₙ tₙ` of the series at its marks.

For a sequence `Z 0, Z 1, …` of combinations of diagrams on the strands and one extra strand `*`
(in the application: the parts of the Kontsevich integral of the picture), `markTop Z Θ d μ` is
the part of total degree `d + n` of `top (Θ e₁ t₁ ⋯ Θ eₙ tₙ) · Z`: the chords of the series of
the marking, stacked on `Z`.  When `Θ` solves the Wirtinger–KZ system this family satisfies a
hierarchy of differential equations: the derivative with respect to the height of one mark
`(e, t)` is a combination of the values at the markings with one more mark `(f, t)`, right after
or right before `(e, t)`, on another edge `f` at the same height.  The Kontsevich integral with
marks satisfies the same hierarchy; this is how the two are compared.

## Main definitions

* `Kontsevich.Milnor.wordSingle`: a word as a series.
* `StringPicture.markProd`: the series of a marking.
* `StringPicture.topSum`: the part of a given total degree of the chords of a series stacked on
  a sequence.
* `StringPicture.markTop`: the chords of the series of a marking stacked on a sequence.

## Main results

* `Kontsevich.Milnor.wordMul_assoc`: the product of series is associative.
* `StringPicture.markTop_of_isTopMark`, `StringPicture.markTop_singleton`: the values for marks at
  the top ends of the strings, and for one mark.
* `StringPicture.IsWirtingerKZ.markTop_tip`, `StringPicture.IsWirtingerKZ.continuousOn_markTop`,
  `StringPicture.IsWirtingerKZ.hasDerivAt_markTop_succ`,
  `StringPicture.IsWirtingerKZ.hasDerivAt_markTop_zero`: the hierarchy.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

variable {m : ℕ}

/-! ### Series in coefficients -/

/-- The coefficients of the word `v` regarded as a noncommutative series. -/
def wordSingle (v : List (Fin m)) (w : List (Fin m)) : ℂ :=
  if w = v then 1 else 0

/-- The constant term of a product of series. -/
@[simp]
theorem wordMul_nil (x y : List (Fin m) → ℂ) : wordMul x y [] = x [] * y [] := by
  simp [wordMul]

/-- The coefficient of a product at a word with a first letter. -/
theorem wordMul_cons (x y : List (Fin m) → ℂ) (a : Fin m) (w : List (Fin m)) :
    wordMul x y (a :: w) = x [] * y (a :: w) + wordMul (fun u => x (a :: u)) y w := by
  unfold wordMul
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  simp

/-- The product of series is additive in the first factor. -/
theorem wordMul_add_left (x x' y : List (Fin m) → ℂ) :
    wordMul (x + x') y = wordMul x y + wordMul x' y := by
  funext w
  simp only [wordMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The product of series is additive in the second factor. -/
theorem wordMul_add_right (x y y' : List (Fin m) → ℂ) :
    wordMul x (y + y') = wordMul x y + wordMul x y' := by
  funext w
  simp only [wordMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- A scalar comes out of the first factor of a product of series. -/
theorem wordMul_smul_left (r : ℂ) (x y : List (Fin m) → ℂ) :
    wordMul (r • x) y = r • wordMul x y := by
  funext w
  simp only [wordMul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- A scalar comes out of the second factor of a product of series. -/
theorem wordMul_smul_right (r : ℂ) (x y : List (Fin m) → ℂ) :
    wordMul x (r • y) = r • wordMul x y := by
  funext w
  simp only [wordMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The product of the zero series with a series is zero. -/
@[simp]
theorem wordMul_zero_left (y : List (Fin m) → ℂ) : wordMul 0 y = 0 := by
  funext w
  simp [wordMul]

/-- The product of series is associative. -/
theorem wordMul_assoc (x y z : List (Fin m) → ℂ) :
    wordMul (wordMul x y) z = wordMul x (wordMul y z) := by
  funext w
  induction w generalizing x with
  | nil => simp [mul_assoc]
  | cons a w ih =>
    have h : (fun u => wordMul x y (a :: u)) =
        x [] • (fun u => y (a :: u)) + wordMul (fun u => x (a :: u)) y := by
      funext u
      rw [wordMul_cons]
      rfl
    rw [wordMul_cons, wordMul_cons x (wordMul y z), h, wordMul_add_left, wordMul_smul_left,
      Pi.add_apply, Pi.smul_apply, ih, wordMul_nil, wordMul_cons y z, smul_eq_mul]
    ring

/-- The empty word is a left unit. -/
@[simp]
theorem wordSingle_nil_wordMul (y : List (Fin m) → ℂ) : wordMul (wordSingle []) y = y := by
  funext w
  cases w with
  | nil => simp [wordSingle]
  | cons a w =>
    have h : (fun u => wordSingle ([] : List (Fin m)) (a :: u)) = 0 := by
      funext u
      simp [wordSingle]
    rw [wordMul_cons, h, wordMul_zero_left]
    simp [wordSingle]

/-- The empty word is a right unit. -/
@[simp]
theorem wordMul_wordSingle_nil (x : List (Fin m) → ℂ) : wordMul x (wordSingle []) = x := by
  funext w
  induction w generalizing x with
  | nil => simp [wordSingle]
  | cons a w ih =>
    rw [wordMul_cons, ih]
    simp [wordSingle]

/-- The product of a variable and a word is the longer word. -/
theorem wordGen_wordMul_wordSingle (i : Fin m) (v : List (Fin m)) :
    wordMul (wordGen i) (wordSingle v) = wordSingle (i :: v) := by
  funext w
  cases w with
  | nil => simp [wordGen, wordSingle]
  | cons a w =>
    rw [wordMul_cons]
    by_cases ha : a = i
    · subst ha
      have h : (fun u => wordGen a (a :: u)) = wordSingle [] := by
        funext u
        simp [wordGen, wordSingle]
      rw [h, wordSingle_nil_wordMul]
      simp [wordGen, wordSingle]
    · have h : (fun u => wordGen i (a :: u)) = 0 := by
        funext u
        simp [wordGen, ha]
      rw [h, wordMul_zero_left]
      simp [wordGen, wordSingle, ha]

/-- A product of a series without constant term and a series without terms of length below `n`
has no terms of length at most `n`. -/
theorem wordMul_eq_zero_of_length_le {x y : List (Fin m) → ℂ} {n : ℕ} (hx : x [] = 0)
    (hy : ∀ u : List (Fin m), u.length < n → y u = 0) {u : List (Fin m)} (hu : u.length ≤ n) :
    wordMul x y u = 0 := by
  unfold wordMul
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [List.take_zero, hx, zero_mul]
  · have hi' := Finset.mem_range.1 hi
    rw [hy _ (by rw [List.length_drop]; omega), mul_zero]

/-- Multiplication of series on the left by `x` and on the right by `y`, as a linear map. -/
def wordMulMid (x y : List (Fin m) → ℂ) : (List (Fin m) → ℂ) →ₗ[ℂ] (List (Fin m) → ℂ) where
  toFun z := wordMul x (wordMul z y)
  map_add' z z' := by rw [wordMul_add_left, wordMul_add_right]
  map_smul' r z := by rw [wordMul_smul_left, wordMul_smul_right]; rfl

/-- The product of three series as a function of the middle one. -/
theorem wordMulMid_apply (x y z : List (Fin m) → ℂ) :
    wordMulMid x y z = wordMul x (wordMul z y) :=
  rfl

/-- The coefficients of `x z y` depend continuously on a parameter if those of `z` do. -/
theorem continuousOn_wordMulMid (x y : List (Fin m) → ℂ) {z : ℝ → List (Fin m) → ℂ} {s : Set ℝ}
    (hz : ∀ u, ContinuousOn (fun t => z t u) s) (u : List (Fin m)) :
    ContinuousOn (fun t => wordMulMid x y (z t) u) s := by
  simp only [wordMulMid_apply, wordMul]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    (continuousOn_finsetSum _ fun j _ => (hz _).mul continuousOn_const)

/-- The coefficients of a product of two series depend continuously on a parameter if those of
the factors do. -/
theorem continuousOn_wordMul {x y : ℝ → List (Fin m) → ℂ} {s : Set ℝ}
    (hx : ∀ u, ContinuousOn (fun t => x t u) s) (hy : ∀ u, ContinuousOn (fun t => y t u) s)
    (u : List (Fin m)) : ContinuousOn (fun t => wordMul (x t) (y t) u) s := by
  simp only [wordMul]
  exact continuousOn_finsetSum _ fun i _ => (hx _).mul (hy _)

/-- The coefficients of `x z y` are differentiated coefficient by coefficient of `z`. -/
theorem hasDerivAt_wordMulMid (x y : List (Fin m) → ℂ) {z : ℝ → List (Fin m) → ℂ}
    {z' : List (Fin m) → ℂ} {t : ℝ} (hz : ∀ u, HasDerivAt (fun t => z t u) (z' u) t)
    (u : List (Fin m)) :
    HasDerivAt (fun t => wordMulMid x y (z t) u) (wordMulMid x y z' u) t := by
  simp only [wordMulMid_apply, wordMul]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _
    (HasDerivAt.fun_sum fun j _ => (hz _).mul_const _)

namespace StringPicture

variable (N : StringPicture m) (Θ : Fin N.c → ℝ → List (Fin m) → ℂ)

/-! ### The series of a marking -/

/-- The series of a list of marks of a string picture, in coefficients: the product of the
series `Θ e t` at the marks `(e, t)` of the list, in the order of the list. -/
def markProd : List (Fin N.c × ℝ) → List (Fin m) → ℂ
  | [] => wordSingle []
  | x :: μ => wordMul (Θ x.1 x.2) (markProd μ)

/-- The product of the series of no mark is the unit series. -/
@[simp]
theorem markProd_nil : N.markProd Θ [] = wordSingle [] :=
  rfl

/-- The product of the series of the marks of a list with a first mark. -/
@[simp]
theorem markProd_cons (x : Fin N.c × ℝ) (μ : List (Fin N.c × ℝ)) :
    N.markProd Θ (x :: μ) = wordMul (Θ x.1 x.2) (N.markProd Θ μ) :=
  rfl

/-- The product of the series of one mark is the series of the mark. -/
theorem markProd_singleton (x : Fin N.c × ℝ) : N.markProd Θ [x] = Θ x.1 x.2 := by
  rw [markProd_cons, markProd_nil, wordMul_wordSingle_nil]

/-- The product of the series of the marks of two lists put together is the product of the two
products. -/
theorem markProd_append (μ₁ μ₂ : List (Fin N.c × ℝ)) :
    N.markProd Θ (μ₁ ++ μ₂) = wordMul (N.markProd Θ μ₁) (N.markProd Θ μ₂) := by
  induction μ₁ with
  | nil => rw [List.nil_append, markProd_nil, wordSingle_nil_wordMul]
  | cons x μ₁ ih => rw [List.cons_append, markProd_cons, ih, markProd_cons, wordMul_assoc]

/-- The series of a marking as a function of the series at one of its marks. -/
theorem markProd_insert (μ₁ μ₂ : List (Fin N.c × ℝ)) (x : Fin N.c × ℝ) :
    N.markProd Θ (μ₁ ++ x :: μ₂) =
      wordMulMid (N.markProd Θ μ₁) (N.markProd Θ μ₂) (Θ x.1 x.2) := by
  rw [markProd_append, markProd_cons, wordMulMid_apply]

/-- The series of a marking with two marks next to each other. -/
theorem markProd_insert_two (μ₁ μ₂ : List (Fin N.c × ℝ)) (x y : Fin N.c × ℝ) :
    N.markProd Θ (μ₁ ++ x :: y :: μ₂) =
      wordMulMid (N.markProd Θ μ₁) (N.markProd Θ μ₂) (wordMul (Θ x.1 x.2) (Θ y.1 y.2)) := by
  rw [markProd_append, markProd_cons, markProd_cons, wordMulMid_apply, wordMul_assoc]

variable {N Θ}

/-- The series of a marking with `n` marks has no terms of length below `n`, when the series at
the marks have no constant terms. -/
theorem markProd_eq_zero_of_length_lt
    (hnil : ∀ e, ∀ t ∈ Icc (N.lo e) (N.hi e), Θ e t [] = 0) {μ : List (Fin N.c × ℝ)}
    (hμ : N.IsMarking μ) {u : List (Fin m)} (hu : u.length < μ.length) :
    N.markProd Θ μ u = 0 := by
  induction μ generalizing u with
  | nil => exact absurd hu (Nat.not_lt_zero _)
  | cons x μ ih =>
    obtain ⟨hx, hμ'⟩ := isMarking_cons.1 hμ
    rw [markProd_cons]
    exact wordMul_eq_zero_of_length_le (hnil x.1 x.2 hx) (fun v hv => ih hμ' hv)
      (Nat.lt_succ_iff.1 hu)

/-- The series of a marking whose marks are top ends of strings is the word of these strings,
when the series at the top end of each string is its variable. -/
theorem markProd_of_isTopMark (hfirst : ∀ e, N.IsFirst e → Θ e (N.hi e) = wordGen (N.strand e))
    {μ : List (Fin N.c × ℝ)} (hμ : ∀ x ∈ μ, N.IsTopMark x) :
    N.markProd Θ μ = wordSingle (μ.map fun x => N.strand x.1) := by
  induction μ with
  | nil => rfl
  | cons x μ ih =>
    obtain ⟨hx, hμ'⟩ := List.forall_mem_cons.1 hμ
    rw [markProd_cons, ih hμ', hx.2, hfirst x.1 hx.1, wordGen_wordMul_wordSingle, List.map_cons]

variable (N Θ)

/-! ### The chords of the series of a marking -/

/-- The part of total degree `D` of the chords of the series `c` stacked on the sequence `Z`: the
sum over `a + b = D` of the chords of the part of degree `a` of `c` stacked on `Z b`, as a linear
map in `c`. -/
def topSum (Z : ℕ → TangleSpace ℂ (starKinds m)) (D : ℕ) :
    (List (Fin m) → ℂ) →ₗ[ℂ] TangleSpace ℂ (starKinds m) where
  toFun c := ∑ ab ∈ Finset.antidiagonal D,
    TangleSpace.stack ℂ (starKinds m) (starKinds_free m) (topDeg ab.1 c) (Z ab.2)
  map_add' c c' := by
    simp only [topDeg_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [topDeg_smul, map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]

/-- The value of the sum of the chords of a series stacked on the parts of `Z`. -/
theorem topSum_apply (Z : ℕ → TangleSpace ℂ (starKinds m)) (D : ℕ) (c : List (Fin m) → ℂ) :
    topSum Z D c = ∑ ab ∈ Finset.antidiagonal D,
      TangleSpace.stack ℂ (starKinds m) (starKinds_free m) (topDeg ab.1 c) (Z ab.2) :=
  rfl

/-- A linear functional on the chords of a series stacked on a sequence, in coefficients. -/
theorem apply_topSum (L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (Z : ℕ → TangleSpace ℂ (starKinds m)) (D : ℕ) (c : List (Fin m) → ℂ) :
    L (topSum Z D c) = ∑ ab ∈ Finset.antidiagonal D, ∑ u : Fin ab.1 → Fin m,
      c (List.ofFn u) * L (TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
        (TangleSpace.of ℂ (starKinds m) (topDiagram (List.ofFn u))) (Z ab.2)) := by
  simp only [topSum_apply, topDeg, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- The chords of a series without terms of length at most `D` have no part of total degree
`D`. -/
theorem topSum_eq_zero (Z : ℕ → TangleSpace ℂ (starKinds m)) (D : ℕ) {c : List (Fin m) → ℂ}
    (hc : ∀ u : List (Fin m), u.length ≤ D → c u = 0) : topSum Z D c = 0 := by
  rw [topSum_apply]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have ha : ab.1 ≤ D := by
    rw [Finset.mem_antidiagonal] at hab
    omega
  have : topDeg ab.1 c = 0 := by
    unfold topDeg
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hc _ (by rw [List.length_ofFn]; exact ha), zero_smul]
  rw [this, map_zero, LinearMap.zero_apply]

/-- The chords of a word stacked on a sequence: the diagram of the chords of the word on the
term of the sequence of the complementary degree. -/
theorem topSum_wordSingle (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) (v : List (Fin m)) :
    topSum Z (d + v.length) (wordSingle v) =
      TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
        (TangleSpace.of ℂ (starKinds m) (topDiagram v)) (Z d) := by
  classical
  rw [topSum_apply, Finset.sum_eq_single (v.length, d)]
  · have h := topDeg_single (k := ℂ) v.length v
    rw [if_pos rfl] at h
    have h' : topDeg v.length (wordSingle v) = TangleSpace.of ℂ (starKinds m) (topDiagram v) := by
      rw [← h]
      unfold topDeg wordSingle
      exact Finset.sum_congr rfl fun u _ => by congr 1
    rw [h']
  · intro ab hab hne
    have hab' : ab.1 + ab.2 = d + v.length := Finset.mem_antidiagonal.1 hab
    have hne' : ¬ v.length = ab.1 := by
      intro h
      exact hne (Prod.ext h.symm (by simp only; omega))
    have h := topDeg_single (k := ℂ) ab.1 v
    rw [if_neg hne'] at h
    have h' : topDeg ab.1 (wordSingle v) = 0 := by
      rw [← h]
      unfold topDeg wordSingle
      exact Finset.sum_congr rfl fun u _ => by congr 1
    rw [h', map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (add_comm _ _)) h

/-- The chords of the series of a marking `μ` with `n` marks stacked on the sequence `Z`, in the
total degree `d + n`: the part of that degree of `top (Θ e₁ t₁ ⋯ Θ eₙ tₙ) · Z`. -/
def markTop (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) (μ : List (Fin N.c × ℝ)) :
    TangleSpace ℂ (starKinds m) :=
  topSum Z (d + μ.length) (N.markProd Θ μ)

/-- One mark: the sum over `a + b = d + 1` of the chords of the part of degree `a` of the series
at the mark, stacked on `Z b`. -/
theorem markTop_singleton (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) (x : Fin N.c × ℝ) :
    N.markTop Θ Z d [x] = ∑ ab ∈ Finset.antidiagonal (d + 1),
      TangleSpace.stack ℂ (starKinds m) (starKinds_free m) (topDeg ab.1 (Θ x.1 x.2)) (Z ab.2) := by
  rw [markTop, markProd_singleton, topSum_apply]
  rfl

variable {N Θ}

/-- All marks at the top ends of strings: the chords of the word of these strings, stacked on
`Z d`. -/
theorem markTop_of_isTopMark (hfirst : ∀ e, N.IsFirst e → Θ e (N.hi e) = wordGen (N.strand e))
    (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) {μ : List (Fin N.c × ℝ)}
    (hμ : ∀ x ∈ μ, N.IsTopMark x) :
    N.markTop Θ Z d μ = TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
      (TangleSpace.of ℂ (starKinds m) (topDiagram (μ.map fun x => N.strand x.1))) (Z d) := by
  rw [markTop, markProd_of_isTopMark hfirst hμ]
  have h := topSum_wordSingle Z d (μ.map fun x => N.strand x.1)
  rwa [List.length_map] at h

/-- With more marks than the total degree, the chords of the series of a marking vanish. -/
theorem topSum_markProd_eq_zero (hnil : ∀ e, ∀ t ∈ Icc (N.lo e) (N.hi e), Θ e t [] = 0)
    (Z : ℕ → TangleSpace ℂ (starKinds m)) {D : ℕ} {μ : List (Fin N.c × ℝ)}
    (hμ : N.IsMarking μ) (hD : D < μ.length) : topSum Z D (N.markProd Θ μ) = 0 :=
  topSum_eq_zero Z D fun _ hu => markProd_eq_zero_of_length_lt hnil hμ (hu.trans_lt hD)

namespace IsWirtingerKZ

variable (hΘ : N.IsWirtingerKZ Θ)
include hΘ

/-- A mark at a critical point may be put on either of the two edges. -/
theorem markTop_tip (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) (μ₁ μ₂ : List (Fin N.c × ℝ))
    {q : Fin N.c} (hq : N.IsTip q) :
    N.markTop Θ Z d (μ₁ ++ (N.next q, N.tipLevel q) :: μ₂) =
      N.markTop Θ Z d (μ₁ ++ (q, N.tipLevel q) :: μ₂) := by
  unfold markTop
  rw [markProd_insert, markProd_insert, hΘ.tip q hq]
  simp only [List.length_append, List.length_cons]

/-- The chords of the series of a marking depend continuously on the height of each mark. -/
theorem continuousOn_markTop (L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) (μ₁ μ₂ : List (Fin N.c × ℝ)) (e : Fin N.c) :
    ContinuousOn (fun t => L (N.markTop Θ Z d (μ₁ ++ (e, t) :: μ₂)))
      (Icc (N.lo e) (N.hi e)) := by
  have hlen : ∀ t : ℝ, (μ₁ ++ (e, t) :: μ₂).length = μ₁.length + (μ₂.length + 1) := fun t => by
    rw [List.length_append, List.length_cons]
  simp only [markTop, hlen, apply_topSum, markProd_insert]
  exact continuousOn_finsetSum _ fun ab _ => continuousOn_finsetSum _ fun u _ =>
    (continuousOn_wordMulMid _ _ (fun w => hΘ.continuousOn e w) _).mul continuousOn_const

open Classical in
/-- The series of a marking as a function of the height `t` of one mark `(e, t)`: its
coefficients have the derivative given by the Wirtinger–KZ system, a combination of the series
of the markings with one more mark `(f, t)`, right after or right before `(e, t)`. -/
theorem hasDerivAt_markProd (μ₁ μ₂ : List (Fin N.c × ℝ)) (e : Fin N.c) {t : ℝ}
    (ht : t ∈ Ioo (N.lo e) (N.hi e)) (hreg : ∀ f, t ≠ N.lo f ∧ t ≠ N.hi f) (u : List (Fin m)) :
    HasDerivAt (fun t => N.markProd Θ (μ₁ ++ (e, t) :: μ₂) u)
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f t then
          (N.dir f * N.form (e, f) t) • (N.markProd Θ (μ₁ ++ (e, t) :: (f, t) :: μ₂) -
            N.markProd Θ (μ₁ ++ (f, t) :: (e, t) :: μ₂))
        else 0) u) t := by
  have h1 : HasDerivAt (fun t => wordMulMid (N.markProd Θ μ₁) (N.markProd Θ μ₂) (Θ e t) u)
      (wordMulMid (N.markProd Θ μ₁) (N.markProd Θ μ₂) (N.kzRate Θ e t) u) t :=
    hasDerivAt_wordMulMid _ _ (fun w => hΘ.hasDerivAt e t ht hreg w) u
  have h2 : N.kzRate Θ e t = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin N.c,
      if f ≠ e ∧ N.Alive f t then
        (N.dir f * N.form (e, f) t) • (wordMul (Θ e t) (Θ f t) - wordMul (Θ f t) (Θ e t))
      else 0 := by
    funext w
    simp only [kzRate, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs
    · rfl
    · rfl
  have h3 : wordMulMid (N.markProd Θ μ₁) (N.markProd Θ μ₂) (N.kzRate Θ e t) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f t then
          (N.dir f * N.form (e, f) t) • (N.markProd Θ (μ₁ ++ (e, t) :: (f, t) :: μ₂) -
            N.markProd Θ (μ₁ ++ (f, t) :: (e, t) :: μ₂))
        else 0 := by
    rw [h2, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs
    · rw [map_smul, map_sub, markProd_insert_two, markProd_insert_two]
    · rw [map_zero]
  rw [← h3]
  simpa only [markProd_insert] using h1

open Classical in
/-- **The hierarchy for the chords of the series of a marking.**  For a solution `Θ` of the
Wirtinger–KZ system, the derivative of `markTop Z (d + 1)` with respect to the height `t` of one
mark `(e, t)` is `(2πi)⁻¹` times the sum, over the other edges `f` at the height `t`, of the
sign of `f` times the form of `(e, f)` times the difference of `markTop Z d` at the markings with
the new mark `(f, t)` right after and right before `(e, t)`. -/
theorem hasDerivAt_markTop_succ (L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) (μ₁ μ₂ : List (Fin N.c × ℝ)) (e : Fin N.c)
    {t : ℝ} (ht : t ∈ Ioo (N.lo e) (N.hi e)) (hreg : ∀ f, t ≠ N.lo f ∧ t ≠ N.hi f) :
    HasDerivAt (fun t => L (N.markTop Θ Z (d + 1) (μ₁ ++ (e, t) :: μ₂)))
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f t then
          N.dir f * N.form (e, f) t * (L (N.markTop Θ Z d (μ₁ ++ (e, t) :: (f, t) :: μ₂)) -
            L (N.markTop Θ Z d (μ₁ ++ (f, t) :: (e, t) :: μ₂)))
        else 0) t := by
  set D := d + 1 + (μ₁.length + (μ₂.length + 1)) with hD
  have hlen1 : ∀ s : ℝ, d + 1 + (μ₁ ++ (e, s) :: μ₂).length = D := fun s => by
    rw [List.length_append, List.length_cons]
  have hlen2 : ∀ x y : Fin N.c × ℝ, d + (μ₁ ++ x :: y :: μ₂).length = D := fun x y => by
    rw [List.length_append, List.length_cons, List.length_cons, hD]
    omega
  have key : HasDerivAt (fun s => L (topSum Z D (N.markProd Θ (μ₁ ++ (e, s) :: μ₂))))
      (L (topSum Z D ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f t then
          (N.dir f * N.form (e, f) t) • (N.markProd Θ (μ₁ ++ (e, t) :: (f, t) :: μ₂) -
            N.markProd Θ (μ₁ ++ (f, t) :: (e, t) :: μ₂))
        else 0))) t := by
    simp only [apply_topSum]
    exact HasDerivAt.fun_sum fun ab _ => HasDerivAt.fun_sum fun u _ =>
      (hΘ.hasDerivAt_markProd μ₁ μ₂ e ht hreg _).mul_const _
  have hval : L (topSum Z D ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f t then
          (N.dir f * N.form (e, f) t) • (N.markProd Θ (μ₁ ++ (e, t) :: (f, t) :: μ₂) -
            N.markProd Θ (μ₁ ++ (f, t) :: (e, t) :: μ₂))
        else 0)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f t then
          N.dir f * N.form (e, f) t * (L (N.markTop Θ Z d (μ₁ ++ (e, t) :: (f, t) :: μ₂)) -
            L (N.markTop Θ Z d (μ₁ ++ (f, t) :: (e, t) :: μ₂)))
        else 0 := by
    rw [map_smul, map_smul, smul_eq_mul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs
    · rw [map_smul, map_smul, smul_eq_mul, map_sub, map_sub, markTop, markTop, hlen2, hlen2]
    · rw [map_zero, map_zero]
  rw [← hval]
  simpa only [markTop, hlen1] using key

/-- With no chord left, the chords of the series of a marking do not depend on the heights of the
marks: the derivative with respect to the height of one mark vanishes. -/
theorem hasDerivAt_markTop_zero (L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (Z : ℕ → TangleSpace ℂ (starKinds m)) {μ₁ μ₂ : List (Fin N.c × ℝ)} (h₁ : N.IsMarking μ₁)
    (h₂ : N.IsMarking μ₂) (e : Fin N.c) {t : ℝ} (ht : t ∈ Ioo (N.lo e) (N.hi e))
    (hreg : ∀ f, t ≠ N.lo f ∧ t ≠ N.hi f) :
    HasDerivAt (fun t => L (N.markTop Θ Z 0 (μ₁ ++ (e, t) :: μ₂))) 0 t := by
  classical
  set D := μ₁.length + (μ₂.length + 1) with hD
  have hlen1 : ∀ s : ℝ, 0 + (μ₁ ++ (e, s) :: μ₂).length = D := fun s => by
    rw [List.length_append, List.length_cons, zero_add]
  have key : HasDerivAt (fun s => L (topSum Z D (N.markProd Θ (μ₁ ++ (e, s) :: μ₂))))
      (L (topSum Z D ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f t then
          (N.dir f * N.form (e, f) t) • (N.markProd Θ (μ₁ ++ (e, t) :: (f, t) :: μ₂) -
            N.markProd Θ (μ₁ ++ (f, t) :: (e, t) :: μ₂))
        else 0))) t := by
    simp only [apply_topSum]
    exact HasDerivAt.fun_sum fun ab _ => HasDerivAt.fun_sum fun u _ =>
      (hΘ.hasDerivAt_markProd μ₁ μ₂ e ht hreg _).mul_const _
  have hval : L (topSum Z D ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f t then
          (N.dir f * N.form (e, f) t) • (N.markProd Θ (μ₁ ++ (e, t) :: (f, t) :: μ₂) -
            N.markProd Θ (μ₁ ++ (f, t) :: (e, t) :: μ₂))
        else 0)) = 0 := by
    rw [map_smul, map_smul, map_sum, map_sum, Finset.sum_eq_zero, smul_zero]
    intro f _
    split_ifs with hf
    · have hte : t ∈ Icc (N.lo e) (N.hi e) := Ioo_subset_Icc_self ht
      have htf : t ∈ Icc (N.lo f) (N.hi f) := ⟨hf.2.1.le, hf.2.2.le⟩
      have hlen : ∀ x y : Fin N.c × ℝ, D < (μ₁ ++ x :: y :: μ₂).length := fun x y => by
        rw [List.length_append, List.length_cons, List.length_cons, hD]
        omega
      rw [map_smul, map_smul, map_sub, map_sub,
        topSum_markProd_eq_zero hΘ.nil Z
          (h₁.insert (isMarking_cons.2 ⟨htf, h₂⟩) hte) (hlen _ _),
        topSum_markProd_eq_zero hΘ.nil Z
          (h₁.insert (isMarking_cons.2 ⟨hte, h₂⟩) htf) (hlen _ _),
        map_zero, sub_zero, smul_zero]
    · rw [map_zero, map_zero]
  rw [← hval]
  simpa only [markTop, hlen1] using key

/-- The chords of the series of a marking depend continuously on the common height of two marks
next to each other. -/
theorem continuousOn_markTop_two (L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) (μ₁ μ₂ : List (Fin N.c × ℝ)) (e f : Fin N.c) :
    ContinuousOn (fun t => L (N.markTop Θ Z d (μ₁ ++ (e, t) :: (f, t) :: μ₂)))
      (Icc (N.lo e) (N.hi e) ∩ Icc (N.lo f) (N.hi f)) := by
  have hlen : ∀ t : ℝ, (μ₁ ++ (e, t) :: (f, t) :: μ₂).length = μ₁.length + (μ₂.length + 2) :=
    fun t => by rw [List.length_append, List.length_cons, List.length_cons]
  simp only [markTop, hlen, apply_topSum, markProd_insert_two]
  exact continuousOn_finsetSum _ fun ab _ => continuousOn_finsetSum _ fun u _ =>
    (continuousOn_wordMulMid _ _ (continuousOn_wordMul
      (fun w => (hΘ.continuousOn e w).mono inter_subset_left)
      (fun w => (hΘ.continuousOn f w).mono inter_subset_right)) _).mul continuousOn_const

/-- With no chord left, the chords of the series of a marking do not depend on the height of a
mark. -/
theorem apply_markTop_zero_eq (L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (Z : ℕ → TangleSpace ℂ (starKinds m)) {μ₁ μ₂ : List (Fin N.c × ℝ)} (h₁ : N.IsMarking μ₁)
    (h₂ : N.IsMarking μ₂) (e : Fin N.c) {t t' : ℝ} (ht : t ∈ Icc (N.lo e) (N.hi e))
    (ht' : t' ∈ Icc (N.lo e) (N.hi e)) :
    L (N.markTop Θ Z 0 (μ₁ ++ (e, t) :: μ₂)) = L (N.markTop Θ Z 0 (μ₁ ++ (e, t') :: μ₂)) := by
  have key : ∀ a ∈ Icc (N.lo e) (N.hi e), ∀ b ∈ Icc (N.lo e) (N.hi e), a ≤ b →
      L (N.markTop Θ Z 0 (μ₁ ++ (e, a) :: μ₂)) = L (N.markTop Θ Z 0 (μ₁ ++ (e, b) :: μ₂)) := by
    intro a ha b hb hab
    have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t => L (N.markTop Θ Z 0 (μ₁ ++ (e, t) :: μ₂))) (fun _ => 0) hab
      ((finite_range N.lo).union (finite_range N.hi)).countable
      ((hΘ.continuousOn_markTop L Z 0 μ₁ μ₂ e).mono (Icc_subset_Icc ha.1 hb.2))
      (fun x hx => hΘ.hasDerivAt_markTop_zero L Z h₁ h₂ e
        ⟨ha.1.trans_lt hx.1.1, hx.1.2.trans_le hb.2⟩
        fun f => ⟨fun h => hx.2 (Or.inl ⟨f, h.symm⟩), fun h => hx.2 (Or.inr ⟨f, h.symm⟩)⟩)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  rcases le_total t t' with h | h
  · exact key t ht t' ht' h
  · exact (key t' ht' t ht h).symm

open Classical in
/-- **The hierarchy for the chords of the series of a marking, integrated.**  For a solution `Θ`
of the Wirtinger–KZ system of a string picture whose forms are integrable, and heights `t' ≤ t`
of the edge `e`: the value of `markTop Z (d + 1)` with the mark `(e, t')` minus its value with
the mark `(e, t)` is `-(2πi)⁻¹` times the integral over the heights `s` from `t'` to `t` of the
sum, over the other edges `f` at the height `s`, of the sign of `f` times the form of `(e, f)`
times the difference of `markTop Z d` at the markings with the new mark `(f, s)` right after and
right before `(e, s)`. -/
theorem apply_markTop_succ_sub (L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (hint : ∀ e f : Fin N.c, e ≠ f → MeasureTheory.Integrable
      (fun s => if N.Alive e s ∧ N.Alive f s then N.form (e, f) s else 0))
    (Z : ℕ → TangleSpace ℂ (starKinds m)) (d : ℕ) (μ₁ μ₂ : List (Fin N.c × ℝ)) (e : Fin N.c)
    {t' t : ℝ} (ht' : t' ∈ Icc (N.lo e) (N.hi e)) (ht : t ∈ Icc (N.lo e) (N.hi e))
    (htt : t' ≤ t) :
    L (N.markTop Θ Z (d + 1) (μ₁ ++ (e, t') :: μ₂)) -
        L (N.markTop Θ Z (d + 1) (μ₁ ++ (e, t) :: μ₂)) =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ s in t'..t, ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f s then
          N.dir f * N.form (e, f) s * (L (N.markTop Θ Z d (μ₁ ++ (e, s) :: (f, s) :: μ₂)) -
            L (N.markTop Θ Z d (μ₁ ++ (f, s) :: (e, s) :: μ₂)))
        else 0 := by
  set K : Fin N.c → ℝ → ℂ := fun f s =>
    L (N.markTop Θ Z d (μ₁ ++ (e, s) :: (f, s) :: μ₂)) -
      L (N.markTop Θ Z d (μ₁ ++ (f, s) :: (e, s) :: μ₂)) with hK
  -- integrability of each term of the rate
  have hterm : ∀ f : Fin N.c, IntervalIntegrable
      (fun s => if f ≠ e ∧ N.Alive f s then N.dir f * N.form (e, f) s * K f s else 0)
      MeasureTheory.volume t' t := by
    intro f
    by_cases hfe : f = e
    · simp [hfe]
    set J : Set ℝ := Icc (N.lo e) (N.hi e) ∩ Icc (N.lo f) (N.hi f) with hJ
    have hJc : IsCompact J := isCompact_Icc.inter isCompact_Icc
    have hKc : ContinuousOn (K f) J :=
      (hΘ.continuousOn_markTop_two L Z d μ₁ μ₂ e f).sub
        ((hΘ.continuousOn_markTop_two L Z d μ₁ μ₂ f e).mono (inter_comm _ _).subset)
    obtain ⟨C, hC⟩ := hJc.exists_bound_of_continuousOn hKc
    have hmeas : MeasureTheory.AEStronglyMeasurable (J.indicator (K f)) MeasureTheory.volume :=
      (aestronglyMeasurable_indicator_iff (measurableSet_Icc.inter measurableSet_Icc)).2
        (hKc.aestronglyMeasurable (measurableSet_Icc.inter measurableSet_Icc))
    have hbound : ∀ s, ‖N.dir f * J.indicator (K f) s‖ ≤ |C| := by
      intro s
      have hdir : ‖N.dir f‖ = 1 := by
        unfold dir
        split_ifs <;> simp
      rw [norm_mul, hdir, one_mul]
      by_cases hs : s ∈ J
      · rw [indicator_of_mem hs]
        exact (hC s hs).trans (le_abs_self C)
      · rw [indicator_of_notMem hs, norm_zero]
        exact abs_nonneg C
    have hprod : MeasureTheory.Integrable (fun s =>
        (if N.Alive e s ∧ N.Alive f s then N.form (e, f) s else 0) *
          (N.dir f * J.indicator (K f) s)) :=
      (hint e f (Ne.symm hfe)).mul_bdd (hmeas.const_mul _) (Filter.Eventually.of_forall hbound)
    refine hprod.intervalIntegrable.congr_uIoo fun s hs => ?_
    rw [uIoo_of_le htt] at hs
    have hse : N.Alive e s := ⟨ht'.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
    by_cases hsf : N.Alive f s
    · have hsJ : s ∈ J := ⟨⟨hse.1.le, hse.2.le⟩, ⟨hsf.1.le, hsf.2.le⟩⟩
      simp only [if_pos (And.intro hse hsf), if_pos (And.intro hfe hsf), indicator_of_mem hsJ]
      ring
    · simp only [if_neg (fun h : N.Alive e s ∧ N.Alive f s => hsf h.2),
        if_neg (fun h : f ≠ e ∧ N.Alive f s => hsf h.2), zero_mul]
  have hsum : IntervalIntegrable (fun s => ∑ f : Fin N.c,
      if f ≠ e ∧ N.Alive f s then N.dir f * N.form (e, f) s * K f s else 0)
      MeasureTheory.volume t' t := by
    have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := t') (b := t) Finset.univ
      (f := fun (f : Fin N.c) (s : ℝ) =>
        if f ≠ e ∧ N.Alive f s then N.dir f * N.form (e, f) s * K f s else 0)
      (fun f _ => hterm f)
    have hfun : (fun s => ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f s then N.dir f * N.form (e, f) s * K f s else 0) =
        ∑ f : Fin N.c, fun s =>
          if f ≠ e ∧ N.Alive f s then N.dir f * N.form (e, f) s * K f s else 0 := by
      funext s
      rw [Finset.sum_apply]
    rw [hfun]
    exact this
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => L (N.markTop Θ Z (d + 1) (μ₁ ++ (e, t) :: μ₂)))
    (fun s => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ f : Fin N.c,
      if f ≠ e ∧ N.Alive f s then N.dir f * N.form (e, f) s * K f s else 0) htt
    ((finite_range N.lo).union (finite_range N.hi)).countable
    ((hΘ.continuousOn_markTop L Z (d + 1) μ₁ μ₂ e).mono (Icc_subset_Icc ht'.1 ht.2))
    (fun x hx => hΘ.hasDerivAt_markTop_succ L Z d μ₁ μ₂ e
      ⟨ht'.1.trans_lt hx.1.1, hx.1.2.trans_le ht.2⟩
      fun f => ⟨fun h => hx.2 (Or.inl ⟨f, h.symm⟩), fun h => hx.2 (Or.inr ⟨f, h.symm⟩)⟩)
    (hsum.const_mul _)
  rw [intervalIntegral.integral_const_mul] at h
  rw [neg_mul, h, neg_sub]

end IsWirtingerKZ

end StringPicture

end Milnor

end Kontsevich

end
