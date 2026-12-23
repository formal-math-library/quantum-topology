/-
The series of the gaps of a word that is put into another one.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Kontsevich.Bracketed.GapTerms
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence

/-!
# The gaps of a word that is put at a leaf

When a word is put at a leaf of a tree, the series of the gaps outside it see only the sum of its
letters, and the series of the gaps inside it are those of the word between two series that see only
this sum.

## Main definitions

* `Kontsevich.Bracketed.evalUnit`, `Kontsevich.Bracketed.halfUnit`: the values of the associator and
  the series `exp(T x / 2)` as units.
* `Kontsevich.Bracketed.collect`: letters with some neighbouring ones put together to their sum.

## Main results

* `Kontsevich.Bracketed.halfUnit_add`: the hexagon relation in these terms.
* `Kontsevich.Bracketed.gap_mul_of_le`, `Kontsevich.Bracketed.gap_mul_of_ge`: the gaps of a product.
* `Kontsevich.Bracketed.gap_of_length_le`: the gap on the right of a word.
* `Kontsevich.Bracketed.gap_substAt_of_le`, `Kontsevich.Bracketed.gap_substAt_of_ge`: the gaps
  outside a word at a leaf.
* `Kontsevich.Bracketed.exists_gap_substAt`: the gaps inside it.
-/

open Associator PowerSeries

noncomputable section

namespace Kontsevich.Bracketed

variable {k : Type*} [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k A]
  {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-! ### Series with coefficients in a subalgebra -/

omit [Algebra ℚ k] in
theorem coeff_mul_mem {S : Subalgebra k A} {f g : PowerSeries A} (hf : ∀ d, coeff d f ∈ S)
    (hg : ∀ d, coeff d g ∈ S) (d : ℕ) : coeff d (f * g) ∈ S := by
  rw [coeff_mul]
  exact sum_mem fun p _ => mul_mem (hf _) (hg _)

omit [Algebra ℚ k] in
theorem coeff_one_mem (S : Subalgebra k A) (d : ℕ) : coeff d (1 : PowerSeries A) ∈ S := by
  rw [coeff_one]
  split_ifs
  exacts [one_mem S, zero_mem S]

theorem coeff_halfExp_mem {S : Subalgebra k A} {a : A} (ha : a ∈ S) (d : ℕ) :
    coeff d (halfExp k a) ∈ S := by
  rw [coeff_halfExp]
  exact S.smul_mem (pow_mem ha d) _

/-! ### The gaps of a product -/

/-- The exponential series is the square of the series `exp(T a / 2)`. -/
theorem expSeries_one_eq (a : A) : expSeries (1 : k) a = halfExp k a * halfExp k a := by
  rw [← halfExp_add k (Commute.refl a)]
  ext n
  rw [coeff_halfExp, expSeries, coeff_mk, one_pow, mul_one, ← two_nsmul, smul_pow,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul]
  congr 2
  push_cast
  field_simp

/-- The value of the associator at `x` and `-x - y` when `x` and `y` commute. -/
theorem eval_neg_sub (hφ : IsDrinfeldAssociator (1 : k) φ) {x y : A} (h : Commute x y) :
    eval φ x (-x - y) = 1 := by
  have := hφ.eval_add_right (x := x) (y := 0) (w := -x - y)
    ((Commute.refl x).neg_right.sub_right h) (Commute.zero_left _)
  rwa [zero_add, hφ.eval_left] at this

/-- The value of the associator at two letters as a unit. -/
def evalUnit (hφ : IsDrinfeldAssociator (1 : k) φ) (x y : A) : (PowerSeries A)ˣ :=
  ⟨eval φ x y, eval φ y x, hφ.eval_swap_mul y x, hφ.eval_swap_mul x y⟩

/-- The series `exp(T x / 2)` as a unit. -/
def halfUnit (k : Type*) [CommRing k] [Algebra ℚ k] [Algebra k A] (x : A) : (PowerSeries A)ˣ :=
  ⟨halfExp k x, halfExp k (-x), halfExp_mul_neg k x, halfExp_neg_mul k x⟩

variable (hφ : IsDrinfeldAssociator (1 : k) φ)

theorem evalUnit_inv (x y : A) : (evalUnit hφ x y)⁻¹ = evalUnit hφ y x := rfl

/-- The hexagon relation: passing a strand around two others one after the other. -/
theorem halfUnit_add (x y : A) :
    halfUnit k (x + y) = evalUnit hφ x (-x - y) * halfUnit k x * evalUnit hφ y x * halfUnit k y *
      evalUnit hφ (-x - y) y := by
  have h := hφ.eval_hexagon y (-x - y) x (by simp) (by simp) (by simp)
  have h' : evalUnit hφ (-x - y) x * halfUnit k (x + y) * evalUnit hφ y (-x - y) =
      halfUnit k x * evalUnit hφ y x * halfUnit k y :=
    Units.ext (by rw [add_comm y x] at h; exact h)
  rw [← evalUnit_inv hφ x, ← evalUnit_inv hφ (-x - y) y, mul_assoc, inv_mul_eq_iff_eq_mul] at h'
  rw [mul_assoc (evalUnit hφ x (-x - y)), mul_assoc (evalUnit hφ x (-x - y)), ← h']
  group

omit [Algebra ℚ k] [Algebra k A] in
theorem letterSum_zero (a : ℕ → A) (s : ℕ) : letterSum a s 0 = 0 := Finset.sum_range_zero _

omit [Algebra ℚ k] [Algebra k A] in
theorem letterSum_shift (a : ℕ → A) (s m n : ℕ) :
    letterSum (fun p => a (m + p)) s n = letterSum a (m + s) n := by
  simp only [letterSum, add_assoc]

theorem treeGap_eq_shift (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a : ℕ → A)
    (t : FreeMagma Unit) (m s i : ℕ) :
    treeGap φ (fun p => a (m + p)) t s i = treeGap φ a t (m + s) i := by
  induction t generalizing s i with
  | ih1 x => rfl
  | ih2 u v hu hv =>
    change (if i ≤ u.length then _ else _) = if i ≤ u.length then _ else _
    simp only [hu, hv, letterSum_shift, add_assoc]

/-- The series of the gaps up to the end of the first factor. -/
theorem gap_coe_mul_of_le (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a : ℕ → A)
    (u v : FreeMagma Unit) {i : ℕ} (hi : i ≤ u.length) :
    gap φ a ((u : NonAssocWord Unit) * (v : NonAssocWord Unit)) i =
      eval φ (letterSum a 0 u.length) (-letterSum a 0 u.length - letterSum a u.length v.length) *
        gap φ a (u : NonAssocWord Unit) i *
        eval φ (-letterSum a 0 u.length - letterSum a u.length v.length)
          (letterSum a 0 u.length) := by
  change (if i ≤ u.length then _ else _) = _
  rw [if_pos hi, zero_add]
  rfl

/-- The series of the gaps behind the first factor. -/
theorem gap_coe_mul_of_lt (a : ℕ → A) (u v : FreeMagma Unit) {i : ℕ} (hi : u.length < i) :
    gap φ a ((u : NonAssocWord Unit) * (v : NonAssocWord Unit)) i =
      evalUnit hφ (letterSum a 0 u.length)
          (-letterSum a 0 u.length - letterSum a u.length v.length) *
        halfUnit k (letterSum a 0 u.length) *
        evalUnit hφ (letterSum a u.length v.length) (letterSum a 0 u.length) *
        gap φ (fun p => a (u.length + p)) (v : NonAssocWord Unit) (i - u.length) *
        evalUnit hφ (letterSum a 0 u.length) (letterSum a u.length v.length) *
        halfUnit k (letterSum a 0 u.length) *
        evalUnit hφ (-letterSum a 0 u.length - letterSum a u.length v.length)
          (letterSum a 0 u.length) := by
  change (if i ≤ u.length then _ else _) = _
  rw [if_neg (not_le.2 hi), zero_add]
  have h := treeGap_eq_shift φ a v u.length 0 (i - u.length)
  rw [add_zero] at h
  rw [← h]
  rfl

include hφ in
/-- On the right of a word the series is the exponential of the sum of its letters. -/
theorem gap_coe_of_length_le (a : ℕ → A) (t : FreeMagma Unit) {i : ℕ} (hi : t.length ≤ i) :
    gap φ a (t : NonAssocWord Unit) i =
      (halfUnit k (letterSum a 0 t.length) * halfUnit k (letterSum a 0 t.length) :
        (PowerSeries A)ˣ) := by
  induction t generalizing a i with
  | ih1 x =>
    have h1 : i ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one hi).ne'
    have h2 : letterSum a 0 (FreeMagma.of x).length = a 0 := Finset.sum_range_one _
    rw [h2]
    change (if i = 0 then _ else _) = _
    rw [if_neg h1, expSeries_one_eq]
    rfl
  | ih2 u v hu hv =>
    have hv0 := v.length_pos
    have hl : (u * v).length = u.length + v.length := rfl
    rw [WithOne.coe_mul, gap_coe_mul_of_lt hφ a u v (by omega), hv _ (by omega), hl, letterSum_add,
      letterSum_shift, add_zero, zero_add]
    generalize letterSum a 0 u.length = x
    generalize letterSum a u.length v.length = y
    have h1 := halfUnit_add hφ x y
    have h2 := halfUnit_add hφ y x
    rw [add_comm y x, show -y - x = -x - y by abel] at h2
    nth_rw 1 [h1]
    rw [h2, ← evalUnit_inv hφ y (-x - y)]
    simp only [← Units.val_mul]
    congr 1
    group

omit [Algebra ℚ k] in
theorem evalUnit_zero_left [Algebra ℚ k] (hφ : IsDrinfeldAssociator (1 : k) φ) (x : A) :
    evalUnit hφ 0 x = 1 := Units.ext (hφ.eval_right x)

theorem evalUnit_zero_right (x : A) : evalUnit hφ x 0 = 1 := Units.ext (hφ.eval_left x)

theorem evalUnit_neg_right (x : A) : evalUnit hφ x (-x) = 1 := by
  have := eval_neg_sub hφ (Commute.zero_right x)
  rw [sub_zero] at this
  exact Units.ext this

theorem evalUnit_neg_left (x : A) : evalUnit hφ (-x) x = 1 := by
  rw [← evalUnit_inv, evalUnit_neg_right, inv_one]

theorem halfUnit_zero : halfUnit k (0 : A) = 1 := Units.ext (halfExp_zero k)

include hφ in
/-- On the right of a word the series is the exponential of the sum of its letters. -/
theorem gap_of_length_le (a : ℕ → A) (w : NonAssocWord Unit) {i : ℕ} (hi : w.length ≤ i) :
    gap φ a w i = (halfUnit k (letterSum a 0 w.length) * halfUnit k (letterSum a 0 w.length) :
      (PowerSeries A)ˣ) := by
  revert hi
  refine WithOne.cases_on w (fun _ => ?_) fun t => gap_coe_of_length_le hφ a t
  rw [NonAssocWord.length_one, letterSum_zero, halfUnit_zero, mul_one]
  rfl

/-- The series of the gaps up to the end of the first factor. -/
theorem gap_mul_of_le (a : ℕ → A) (u v : NonAssocWord Unit) {i : ℕ} (hi : i ≤ u.length) :
    gap φ a (u * v) i =
      evalUnit hφ (letterSum a 0 u.length)
          (-letterSum a 0 u.length - letterSum a u.length v.length) *
        gap φ a u i *
        evalUnit hφ (-letterSum a 0 u.length - letterSum a u.length v.length)
          (letterSum a 0 u.length) := by
  revert hi
  refine WithOne.cases_on u (fun hi => ?_) fun u => ?_
  · obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [one_mul, gap_zero hφ, gap_zero hφ, NonAssocWord.length_one, letterSum_zero,
      evalUnit_zero_left, evalUnit_zero_right]
    simp
  · refine WithOne.cases_on v (fun hi => ?_) fun v hi => gap_coe_mul_of_le φ a u v hi
    rw [mul_one, NonAssocWord.length_one, letterSum_zero, sub_zero, evalUnit_neg_right,
      evalUnit_neg_left]
    simp

/-- The series of the gaps from the end of the first factor on. -/
theorem gap_mul_of_ge (a : ℕ → A) (u v : NonAssocWord Unit) {i : ℕ} (hi : u.length ≤ i) :
    gap φ a (u * v) i =
      evalUnit hφ (letterSum a 0 u.length)
          (-letterSum a 0 u.length - letterSum a u.length v.length) *
        halfUnit k (letterSum a 0 u.length) *
        evalUnit hφ (letterSum a u.length v.length) (letterSum a 0 u.length) *
        gap φ (fun p => a (u.length + p)) v (i - u.length) *
        evalUnit hφ (letterSum a 0 u.length) (letterSum a u.length v.length) *
        halfUnit k (letterSum a 0 u.length) *
        evalUnit hφ (-letterSum a 0 u.length - letterSum a u.length v.length)
          (letterSum a 0 u.length) := by
  revert hi
  refine WithOne.cases_on u (fun hi => ?_) fun u => ?_
  · rw [one_mul, NonAssocWord.length_one, letterSum_zero, evalUnit_zero_left, evalUnit_zero_right,
      evalUnit_zero_left, evalUnit_zero_right, halfUnit_zero]
    simp
  · refine WithOne.cases_on v (fun hi => ?_) fun v hi => ?_
    · rw [mul_one, gap_of_length_le hφ a _ hi, NonAssocWord.length_one, letterSum_zero,
        sub_zero, evalUnit_neg_right, evalUnit_neg_left, evalUnit_zero_left, evalUnit_zero_right]
      simp [gap]
    · rcases hi.lt_or_eq with hi | hi
      · exact gap_coe_mul_of_lt hφ a u v hi
      · rw [← hi, Nat.sub_self, gap_zero hφ, gap_mul_of_le hφ a _ _ le_rfl,
          gap_of_length_le hφ a _ le_rfl, mul_one]
        simp only [← Units.val_mul]
        congr 1
        rw [← evalUnit_inv hφ (letterSum a 0 _) (letterSum a _ _)]
        group

open NonAssocWord (substAt length_substAt length_mul length_coe)

/-! ### A word at a leaf -/

/-- The letters `a` with the `n` letters from the place `i` on put together to one letter, their
sum. -/
def collect (a : ℕ → A) (i n p : ℕ) : A :=
  if p < i then a p else if p = i then letterSum a i n else a (p - 1 + n)

section Collect

variable (a : ℕ → A) {i m : ℕ} (n : ℕ)

omit [Algebra ℚ k] [Algebra k A]

theorem collect_of_lt {p : ℕ} (hp : p < i) : collect a i n p = a p := if_pos hp

theorem collect_self : collect a i n i = letterSum a i n := by
  rw [collect, if_neg (lt_irrefl i), if_pos rfl]

theorem collect_add_one {p : ℕ} (hp : i ≤ p) : collect a i n (p + 1) = a (p + n) := by
  rw [collect, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

theorem collect_shift (hm : m ≤ i) :
    collect (fun p => a (m + p)) (i - m) n = fun p => collect a i n (m + p) := by
  funext p
  rcases lt_trichotomy p (i - m) with h | rfl | h
  · rw [collect_of_lt _ _ h, collect_of_lt _ _ (by omega)]
  · rw [Nat.add_sub_cancel' hm, collect_self, collect_self, letterSum_shift,
      Nat.add_sub_cancel' hm]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [collect_add_one _ _ (by omega)]
    exact (congrArg a (add_assoc m q n).symm).trans (collect_add_one a n (by omega)).symm

theorem letterSum_collect_of_le (hm : m ≤ i) :
    letterSum (collect a i n) 0 m = letterSum a 0 m :=
  Finset.sum_congr rfl fun p hp =>
    collect_of_lt a n (by have := Finset.mem_range.1 hp; omega)

theorem letterSum_collect_of_lt (hm : i ≤ m) (l : ℕ) :
    letterSum (collect a i n) (m + 1) l = letterSum a (m + n) l :=
  Finset.sum_congr rfl fun p _ => by
    rw [add_right_comm, collect_add_one _ _ (by omega), add_right_comm]

theorem letterSum_collect (hm : i ≤ m) :
    letterSum (collect a i n) 0 (m + 1) = letterSum a 0 (m + n) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show i + l + 1 = i + (1 + l) by omega, show i + l + n = i + (n + l) by omega, letterSum_add,
    letterSum_add _ _ 1, letterSum_add a, letterSum_add a _ n, letterSum_collect_of_le a n le_rfl,
    zero_add, letterSum_collect_of_lt a n le_rfl]
  congr 2
  exact (Finset.sum_range_one _).trans (collect_self a n)

/-- The sums of the letters of the two factors of a product with a word at a leaf of the first. -/
theorem letterSum_substAt (w : NonAssocWord Unit) {t : FreeMagma Unit} (hi : i < t.length)
    (l : ℕ) :
    letterSum a 0 (substAt w t i).length = letterSum (collect a i w.length) 0 t.length ∧
      letterSum a (substAt w t i).length l = letterSum (collect a i w.length) t.length l := by
  have e := length_substAt w t i hi
  obtain ⟨m, hm⟩ : ∃ m, t.length = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have e' : (substAt w t i).length = m + w.length := by omega
  rw [hm, e', letterSum_collect _ _ (by omega), letterSum_collect_of_lt _ _ (by omega)]
  exact ⟨rfl, rfl⟩

end Collect

theorem substAt_mul_of_lt (w : NonAssocWord Unit) {u : FreeMagma Unit} (v : FreeMagma Unit) {i : ℕ}
    (hi : i < u.length) : substAt w (u * v) i = substAt w u i * (v : NonAssocWord Unit) :=
  if_pos hi

theorem substAt_mul_of_ge (w : NonAssocWord Unit) {u : FreeMagma Unit} (v : FreeMagma Unit) {i : ℕ}
    (hi : u.length ≤ i) :
    substAt w (u * v) i = (u : NonAssocWord Unit) * substAt w v (i - u.length) :=
  if_neg (not_lt.2 hi)

include hφ in
/-- The gaps on the left of a word that is put at a leaf see the sum of its letters. -/
theorem gap_substAt_of_le (w : NonAssocWord Unit) {t : FreeMagma Unit} (a : ℕ → A) {i : ℕ}
    (hi : i < t.length) {q : ℕ} (hq : q ≤ i) :
    gap φ a (substAt w t i) q = gap φ (collect a i w.length) (t : NonAssocWord Unit) q := by
  induction t generalizing a i q with
  | ih1 x =>
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    obtain rfl : q = 0 := Nat.le_zero.1 hq
    rw [gap_zero hφ, gap_zero hφ]
  | ih2 u v hu hv =>
    have hl : (u * v).length = u.length + v.length := rfl
    rw [WithOne.coe_mul]
    rcases Nat.lt_or_ge i u.length with h1 | h1
    · have e := length_substAt w u i h1
      rw [substAt_mul_of_lt w v h1, gap_mul_of_le hφ a _ _ (by omega), hu a h1 hq,
        gap_mul_of_le hφ _ _ _ (by rw [length_coe]; omega), length_coe, length_coe,
        (letterSum_substAt a w h1 v.length).1, (letterSum_substAt a w h1 v.length).2]
    · have h2 : i - u.length < v.length := by omega
      have e := (letterSum_substAt (fun p => a (u.length + p)) w h2 0).1
      rw [collect_shift a _ h1, letterSum_shift, letterSum_shift, add_zero] at e
      rw [substAt_mul_of_ge w v h1]
      rcases le_total q u.length with h3 | h3
      · rw [gap_mul_of_le hφ a _ _ h3, gap_mul_of_le hφ _ _ _ h3, length_coe, length_coe, e,
          letterSum_collect_of_le a _ h1, gap_congr (w := (u : NonAssocWord Unit)) fun p hp =>
            (collect_of_lt a w.length (Nat.lt_of_lt_of_le hp h1)).symm]
      · rw [gap_mul_of_ge hφ a _ _ h3, gap_mul_of_ge hφ _ _ _ h3, length_coe, length_coe, e,
          letterSum_collect_of_le a _ h1, hv _ h2 (by omega), collect_shift a _ h1]

include hφ in
/-- The gaps on the right of a word that is put at a leaf see the sum of its letters. -/
theorem gap_substAt_of_ge (w : NonAssocWord Unit) {t : FreeMagma Unit} (a : ℕ → A) {i : ℕ}
    (hi : i < t.length) {q : ℕ} (hq : i ≤ q) :
    gap φ a (substAt w t i) (q + w.length) =
      gap φ (collect a i w.length) (t : NonAssocWord Unit) (q + 1) := by
  induction t generalizing a i q with
  | ih1 x =>
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    have e : letterSum (collect a 0 w.length) 0 1 = letterSum a 0 w.length :=
      (Finset.sum_range_one _).trans (collect_self a _)
    change gap φ a w _ = _
    rw [gap_of_length_le hφ _ _ (Nat.le_add_left _ _),
      gap_of_length_le hφ _ _ (show 1 ≤ q + 1 by omega), ← e]
    rfl
  | ih2 u v hu hv =>
    have hl : (u * v).length = u.length + v.length := rfl
    rw [WithOne.coe_mul]
    rcases Nat.lt_or_ge i u.length with h1 | h1
    · have e := length_substAt w u i h1
      rw [substAt_mul_of_lt w v h1]
      rcases Nat.lt_or_ge q u.length with h4 | h4
      · rw [gap_mul_of_le hφ a _ _ (by omega), hu a h1 hq,
          gap_mul_of_le hφ _ _ _ (by rw [length_coe]; omega), length_coe, length_coe,
          (letterSum_substAt a w h1 v.length).1, (letterSum_substAt a w h1 v.length).2]
      · rw [gap_mul_of_ge hφ a _ _ (by omega),
          gap_mul_of_ge hφ _ _ _ (by rw [length_coe]; omega), length_coe, length_coe,
          (letterSum_substAt a w h1 v.length).1, (letterSum_substAt a w h1 v.length).2,
          show q + w.length - (substAt w u i).length = q + 1 - u.length by omega,
          show (fun p => a ((substAt w u i).length + p)) =
              fun p => collect a i w.length (u.length + p) from funext fun p => by
            rw [show u.length + p = u.length + p - 1 + 1 by omega, collect_add_one _ _ (by omega)]
            congr 1
            omega]
    · have h2 : i - u.length < v.length := by omega
      have e := (letterSum_substAt (fun p => a (u.length + p)) w h2 0).1
      rw [collect_shift a _ h1, letterSum_shift, letterSum_shift, add_zero] at e
      rw [substAt_mul_of_ge w v h1, gap_mul_of_ge hφ a _ _ (by rw [length_coe]; omega),
        gap_mul_of_ge hφ _ _ _ (by rw [length_coe]; omega), length_coe, length_coe, e,
        letterSum_collect_of_le a _ h1,
        show q + w.length - u.length = q - u.length + w.length by omega, hv _ h2 (by omega),
        collect_shift a _ h1, show q - u.length + 1 = q + 1 - u.length by omega]

omit [Algebra ℚ k] in
theorem letterSum_mem {S : Subalgebra k A} {a : ℕ → A} {s n : ℕ} (h : ∀ p < n, a (s + p) ∈ S) :
    letterSum a s n ∈ S :=
  sum_mem fun p hp => h p (Finset.mem_range.1 hp)

theorem coeff_evalUnit_mem {S : Subalgebra k A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) (d : ℕ) :
    coeff d (evalUnit hφ x y).val ∈ S :=
  coeff_eval_mem φ S hx hy d

include hφ in
/-- **The gaps of a word at a leaf.**  The series of the gaps of a word that is put at the leaf `i`
of a tree are those of the word itself between two series `L` and `R` that see only the sum of its
letters. -/
theorem exists_gap_substAt {t : FreeMagma Unit} {i : ℕ} (hi : i < t.length) (b : ℕ → A) :
    ∃ L R : (PowerSeries A)ˣ, (∀ S : Subalgebra k A, (∀ p, b p ∈ S) →
        (∀ d, coeff d L.val ∈ S) ∧ ∀ d, coeff d R.val ∈ S) ∧
      ∀ (w : NonAssocWord Unit) (a : ℕ → A), collect a i w.length = b → ∀ q ≤ w.length,
        gap φ a (substAt w t i) (i + q) = L * gap φ (fun p => a (i + p)) w q * R := by
  induction t generalizing b i with
  | ih1 x =>
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    refine ⟨1, 1, fun S _ => ⟨coeff_one_mem S, coeff_one_mem S⟩, fun w a _ q _ => ?_⟩
    rw [Units.val_one, one_mul, mul_one, zero_add]
    simp only [zero_add]
    rfl
  | ih2 u v hu hv =>
    have hl : (u * v).length = u.length + v.length := rfl
    rcases Nat.lt_or_ge i u.length with h1 | h1
    · obtain ⟨L, R, hS, hw⟩ := hu h1 b
      refine ⟨evalUnit hφ (letterSum b 0 u.length)
          (-letterSum b 0 u.length - letterSum b u.length v.length) * L,
        R * evalUnit hφ (-letterSum b 0 u.length - letterSum b u.length v.length)
          (letterSum b 0 u.length), fun S h => ?_, ?_⟩
      · have hx : letterSum b 0 u.length ∈ S := letterSum_mem fun _ _ => h _
        have hz := S.sub_mem (S.neg_mem hx)
          (letterSum_mem (s := u.length) (n := v.length) fun _ _ => h _)
        exact ⟨coeff_mul_mem (coeff_evalUnit_mem hφ hx hz) (hS S h).1,
          coeff_mul_mem (hS S h).2 (coeff_evalUnit_mem hφ hz hx)⟩
      · rintro w a rfl q hq
        have e := length_substAt w u i h1
        rw [substAt_mul_of_lt w v h1, gap_mul_of_le hφ a _ _ (by omega), hw w a rfl q hq,
          length_coe, (letterSum_substAt a w h1 v.length).1, (letterSum_substAt a w h1 v.length).2]
        simp only [Units.val_mul, mul_assoc]
    · have h2 : i - u.length < v.length := by omega
      obtain ⟨L, R, hS, hw⟩ := hv h2 fun p => b (u.length + p)
      refine ⟨evalUnit hφ (letterSum b 0 u.length)
            (-letterSum b 0 u.length - letterSum b u.length v.length) *
          halfUnit k (letterSum b 0 u.length) *
          evalUnit hφ (letterSum b u.length v.length) (letterSum b 0 u.length) * L,
        R * evalUnit hφ (letterSum b 0 u.length) (letterSum b u.length v.length) *
          halfUnit k (letterSum b 0 u.length) *
          evalUnit hφ (-letterSum b 0 u.length - letterSum b u.length v.length)
            (letterSum b 0 u.length), fun S h => ?_, ?_⟩
      · have hx : letterSum b 0 u.length ∈ S := letterSum_mem fun _ _ => h _
        have hy : letterSum b u.length v.length ∈ S := letterSum_mem fun _ _ => h _
        have hz := S.sub_mem (S.neg_mem hx) hy
        have hL := hS S fun p => h _
        exact ⟨coeff_mul_mem (coeff_mul_mem (coeff_mul_mem (coeff_evalUnit_mem hφ hx hz)
          (coeff_halfExp_mem hx)) (coeff_evalUnit_mem hφ hy hx)) hL.1,
          coeff_mul_mem (coeff_mul_mem (coeff_mul_mem hL.2 (coeff_evalUnit_mem hφ hx hy))
          (coeff_halfExp_mem hx)) (coeff_evalUnit_mem hφ hz hx)⟩
      · rintro w a rfl q hq
        have e := (letterSum_substAt (fun p => a (u.length + p)) w h2 0).1
        rw [collect_shift a _ h1, letterSum_shift, letterSum_shift, add_zero] at e
        rw [substAt_mul_of_ge w v h1, gap_mul_of_ge hφ a _ _ (by rw [length_coe]; omega),
          length_coe, e, letterSum_collect_of_le a _ h1,
          show i + q - u.length = i - u.length + q by omega,
          hw w _ (collect_shift a _ h1) q hq]
        simp only [Units.val_mul, mul_assoc, show ∀ p, u.length + (i - u.length + p) = i + p from
          fun p => by omega]

include hφ in
/-- The coefficients of the series of the gaps lie in every subalgebra that contains the letters. -/
theorem coeff_gap_mem {S : Subalgebra k A} {a : ℕ → A} {w : NonAssocWord Unit}
    (h : ∀ p < w.length, a p ∈ S) (i d : ℕ) : coeff d (gap φ a w i) ∈ S := by
  revert h i d
  refine WithOne.cases_on w (fun _ i => coeff_one_mem S) fun t => ?_
  induction t generalizing a with
  | ih1 x =>
    intro h i
    rcases i.eq_zero_or_pos with rfl | hi
    · exact coeff_one_mem S
    · have h0 : letterSum a 0 (FreeMagma.of x).length ∈ S := letterSum_mem fun p hp => by
        rw [zero_add]
        exact h p hp
      rw [gap_of_length_le hφ a _ (Nat.succ_le_of_lt hi)]
      exact coeff_mul_mem (coeff_halfExp_mem h0) (coeff_halfExp_mem h0)
  | ih2 u v hu hv =>
    intro h i
    have hl : NonAssocWord.length ((u * v : FreeMagma Unit) : NonAssocWord Unit) =
      u.length + v.length := rfl
    have hx : letterSum a 0 u.length ∈ S := letterSum_mem fun p hp => by
      rw [zero_add]
      exact h _ (by omega)
    have hy : letterSum a u.length v.length ∈ S := letterSum_mem fun p hp => h _ (by omega)
    have hz := S.sub_mem (S.neg_mem hx) hy
    rw [WithOne.coe_mul]
    rcases le_total i u.length with hi | hi
    · rw [gap_mul_of_le hφ a _ _ hi]
      exact coeff_mul_mem (coeff_mul_mem (coeff_evalUnit_mem hφ hx hz)
        (hu (fun p hp => h p (by rw [length_coe] at hp; omega)) i)) (coeff_evalUnit_mem hφ hz hx)
    · rw [gap_mul_of_ge hφ a _ _ hi]
      exact coeff_mul_mem (coeff_mul_mem (coeff_mul_mem (coeff_mul_mem (coeff_mul_mem (coeff_mul_mem
        (coeff_evalUnit_mem hφ hx hz) (coeff_halfExp_mem hx)) (coeff_evalUnit_mem hφ hy hx))
        (hv (fun p hp => h _ (by rw [length_coe] at hp ⊢; omega)) _)) (coeff_evalUnit_mem hφ hx hy))
        (coeff_halfExp_mem hx)) (coeff_evalUnit_mem hφ hz hx)

include hφ in
/-- The series of the gaps are invertible. -/
theorem isUnit_gap (a : ℕ → A) (w : NonAssocWord Unit) (i : ℕ) : IsUnit (gap φ a w i) := by
  revert i
  refine WithOne.cases_on w (fun i => isUnit_one) fun t => ?_
  induction t generalizing a with
  | ih1 x =>
    intro i
    rcases i.eq_zero_or_pos with rfl | hi
    · exact isUnit_one
    · rw [gap_of_length_le hφ a _ (Nat.succ_le_of_lt hi)]
      exact Units.isUnit _
  | ih2 u v hu hv =>
    intro i
    rw [WithOne.coe_mul]
    rcases le_total i u.length with hi | hi
    · rw [gap_mul_of_le hφ a _ _ hi]
      exact ((Units.isUnit _).mul (hu a i)).mul (Units.isUnit _)
    · rw [gap_mul_of_ge hφ a _ _ hi]
      exact ((((((Units.isUnit _).mul (Units.isUnit _)).mul (Units.isUnit _)).mul
        (hv _ _)).mul (Units.isUnit _)).mul (Units.isUnit _)).mul (Units.isUnit _)

end Kontsevich.Bracketed
