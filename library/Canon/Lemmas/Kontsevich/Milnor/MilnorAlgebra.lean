/-
The algebra of the Milnor side of the theorem of Habegger and Masbaum.
-/
import Canon.Lemmas.GroupTheory.MagnusLie
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Conjugation relations in the completed free algebra

The end values of a flat connection on the complement of a string link are tied to its
longitudes by conjugation relations between holonomies. This file contains the algebra that
extracts the end values from the relations; it has no analysis and no topology in it.

* `FreeAlgebra.eq_zero_of_sum_ι_mul_eq`: a homogeneous noncommutative polynomial which commutes
  with the sum `∑ l, ι l` of the variables has all its coefficients equal; if moreover the sum of
  its coefficients vanishes, it is zero (characteristic zero).
* `GradedCompletion.component_succ_add_of_mul_eq_mul`: the term of degree `n + 1` of a relation
  `E * G = G * B` between series with constant term `1`, when `G` has no term in the degrees
  from `1` to `n - 1`.
* `Kontsevich.Milnor.component_eq_of_mul_eq_mul`: the induction on the degree. Series `α l`, one
  for each variable, are compared with the variables themselves: if loops with the same linear
  terms are conjugate through series `h j * F` (for the loop of `j`) and `F` (for the loop
  around all the variables), as soon as the sum of the `α l` has no term of degree at least `2`
  and the sum of the coefficients of `F` vanishes in every positive degree, `α j` has no term of
  degree `2, …, k` and its term of degree `k + 1` is the commutator of the variable `j` with
  the term of degree `k` of `h j`, where `k` is a degree below which all the `h j` are `1`.
-/

open GradedCompletion

namespace FreeAlgebra

variable {K : Type*} [CommRing K] {X : Type*}

/-- The coefficient of a one-letter word in the sum of the variables is `1`. -/
theorem repr_sum_ι_of [Fintype X] (x : X) :
    (basisFreeMonoid K X).repr (∑ l, ι K l) (FreeMonoid.of x) = 1 := by
  classical
  have h : ∀ l, ι K l = basisFreeMonoid K X (FreeMonoid.of l) := fun l => by
    rw [basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  simp only [h, map_sum, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, FreeMonoid.of_injective.eq_iff]
  simp

/-- The sum of the variables is homogeneous of degree `1`. -/
theorem sum_ι_mem_gradedPart_one [Fintype X] : ∑ l, ι K l ∈ gradedPart K X 1 :=
  Submodule.sum_mem _ fun l _ => by
    rw [gradedPart, pow_one]
    exact Submodule.subset_span ⟨l, rfl⟩

/-- The coefficient of the word `x :: w` in the product of the sum of the variables with `f` is
the coefficient of `w` in `f`. -/
theorem repr_sum_ι_mul [Fintype X] (f : FreeAlgebra K X) (x : X) (w : List X) :
    (basisFreeMonoid K X).repr ((∑ l, ι K l) * f) (FreeMonoid.ofList (x :: w)) =
      (basisFreeMonoid K X).repr f (FreeMonoid.ofList w) := by
  rw [repr_mul_of_mem_gradedPart sum_ι_mem_gradedPart_one]
  change (basisFreeMonoid K X).repr (∑ l, ι K l) (FreeMonoid.of x) * _ = _
  rw [repr_sum_ι_of, one_mul]
  rfl

/-- The coefficient of the word `w ++ [y]` in the product of a homogeneous `f` of degree
`w.length` with the sum of the variables is the coefficient of `w` in `f`. -/
theorem repr_mul_sum_ι [Fintype X] {f : FreeAlgebra K X} {w : List X}
    (hf : f ∈ gradedPart K X w.length) (y : X) :
    (basisFreeMonoid K X).repr (f * ∑ l, ι K l) (FreeMonoid.ofList (w ++ [y])) =
      (basisFreeMonoid K X).repr f (FreeMonoid.ofList w) := by
  rw [repr_mul_of_mem_gradedPart hf]
  have h1 : (FreeMonoid.toList (FreeMonoid.ofList (w ++ [y]))).take w.length = w :=
    List.take_left
  have h2 : (FreeMonoid.toList (FreeMonoid.ofList (w ++ [y]))).drop w.length = [y] :=
    List.drop_left
  rw [h1, h2]
  change _ * (basisFreeMonoid K X).repr (∑ l, ι K l) (FreeMonoid.of y) = _
  rw [repr_sum_ι_of, mul_one]

/-- If a homogeneous `f` of degree `n` commutes with the sum of the variables, the coefficient
of a word of length `n` does not change when its last letter is removed and a letter is put in
front of it. -/
theorem repr_append_singleton_eq_repr_cons [Fintype X] {n : ℕ} {f : FreeAlgebra K X}
    (hf : f ∈ gradedPart K X n) (hc : (∑ l, ι K l) * f = f * ∑ l, ι K l) {s : List X}
    (hs : s.length + 1 = n) (x y : X) :
    (basisFreeMonoid K X).repr f (FreeMonoid.ofList (s ++ [y])) =
      (basisFreeMonoid K X).repr f (FreeMonoid.ofList (x :: s)) := by
  have hf' : f ∈ gradedPart K X (x :: s).length := by rwa [List.length_cons, hs]
  rw [← repr_sum_ι_mul f x (s ++ [y]), hc, ← repr_mul_sum_ι hf' y]
  rfl

/-- If a homogeneous `f` of degree `n` commutes with the sum of the variables, the coefficient
of a word of length `n` does not change when its last `k` letters are removed and `k` letters
are put in front of it. -/
theorem repr_append_eq_repr_append [Fintype X] {n : ℕ} {f : FreeAlgebra K X}
    (hf : f ∈ gradedPart K X n) (hc : (∑ l, ι K l) * f = f * ∑ l, ι K l) :
    ∀ (k : ℕ) (a b b' : List X), b.length = k → b'.length = k → a.length + k = n →
      (basisFreeMonoid K X).repr f (FreeMonoid.ofList (a ++ b)) =
        (basisFreeMonoid K X).repr f (FreeMonoid.ofList (b' ++ a))
  | 0, a, b, b', hb, hb', _ => by
    obtain rfl := List.length_eq_zero_iff.mp hb
    obtain rfl := List.length_eq_zero_iff.mp hb'
    rw [List.append_nil, List.nil_append]
  | k + 1, a, b, b', hb, hb', ha => by
    have hbne : b ≠ [] := by rintro rfl; simp at hb
    have hb'ne : b' ≠ [] := by rintro rfl; simp at hb'
    rw [← List.dropLast_append_getLast hbne, ← List.dropLast_append_getLast hb'ne,
      ← List.append_assoc,
      repr_append_singleton_eq_repr_cons hf hc (s := a ++ b.dropLast)
        (by rw [List.length_append, List.length_dropLast, hb]; omega) (b'.getLast hb'ne),
      ← List.cons_append,
      repr_append_eq_repr_append hf hc k (b'.getLast hb'ne :: a) b.dropLast b'.dropLast
        (by rw [List.length_dropLast, hb]; rfl) (by rw [List.length_dropLast, hb']; rfl)
        (by rw [List.length_cons]; omega),
      List.append_assoc, List.singleton_append]

/-- If a homogeneous `f` of degree `n` commutes with the sum of the variables, all the words of
length `n` have the same coefficient in `f`. -/
theorem repr_eq_repr_of_sum_ι_mul_eq [Fintype X] {n : ℕ} {f : FreeAlgebra K X}
    (hf : f ∈ gradedPart K X n) (hc : (∑ l, ι K l) * f = f * ∑ l, ι K l) {w v : FreeMonoid X}
    (hw : w.length = n) (hv : v.length = n) :
    (basisFreeMonoid K X).repr f w = (basisFreeMonoid K X).repr f v := by
  have h := repr_append_eq_repr_append hf hc n [] (FreeMonoid.toList w) (FreeMonoid.toList v)
    hw hv (by simp)
  rwa [List.nil_append, List.append_nil] at h

/-- The algebra map of the free algebra which sends every variable to `1` sends every word
to `1`. -/
theorem lift_one_basisFreeMonoid (w : FreeMonoid X) :
    lift K (fun _ : X => (1 : K)) (basisFreeMonoid K X w) = 1 := by
  rw [basisFreeMonoid_apply]
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x w ih => rw [map_mul, map_mul, ih, FreeMonoid.lift_eval_of, lift_ι_apply, mul_one]

/-- The algebra map of the free algebra which sends every variable to `1` takes the sum of the
coefficients. -/
theorem lift_one_eq_sum_repr (f : FreeAlgebra K X) :
    lift K (fun _ : X => (1 : K)) f =
      ((basisFreeMonoid K X).repr f).sum fun _ c => c := by
  conv_lhs => rw [← (basisFreeMonoid K X).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, lift_one_basisFreeMonoid, smul_eq_mul, mul_one]

/-- A homogeneous noncommutative polynomial which commutes with the sum of the variables and
whose coefficients add up to zero is zero, in characteristic zero: its coefficients are all
equal. -/
theorem eq_zero_of_sum_ι_mul_eq [Fintype X] [NoZeroDivisors K] [CharZero K] {n : ℕ}
    {f : FreeAlgebra K X} (hf : f ∈ gradedPart K X n)
    (hc : (∑ l, ι K l) * f = f * ∑ l, ι K l) (h1 : lift K (fun _ : X => (1 : K)) f = 0) :
    f = 0 := by
  by_contra hne
  have hr : (basisFreeMonoid K X).repr f ≠ 0 := fun h =>
    hne ((basisFreeMonoid K X).repr.map_eq_zero_iff.mp h)
  obtain ⟨w₀, hw₀⟩ := Finsupp.support_nonempty_iff.mpr hr
  have hlen : ∀ w ∈ ((basisFreeMonoid K X).repr f).support, w.length = n := fun w hw =>
    (mem_gradedPart_iff K X).mp hf w (Finsupp.mem_support_iff.mp hw)
  rw [lift_one_eq_sum_repr, Finsupp.sum,
    Finset.sum_congr rfl fun w hw =>
      repr_eq_repr_of_sum_ι_mul_eq hf hc (hlen w hw) (hlen w₀ hw₀),
    Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h1
  rcases h1 with h1 | h1
  · rw [h1] at hw₀
    exact Finset.notMem_empty _ hw₀
  · exact Finsupp.mem_support_iff.mp hw₀ h1

end FreeAlgebra

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- A series with constant term `1` and no term in the degrees from `1` to `n - 1` is `1` plus
terms of degree at least `n`. -/
theorem sub_one_mem_degreeGE_of_component {n : ℕ} {G : GradedCompletion 𝒜}
    (hG0 : component 𝒜 0 G = 1) (hG : ∀ d, 0 < d → d < n → component 𝒜 d G = 0) :
    G - 1 ∈ degreeGE 𝒜 n := by
  refine mem_degreeGE.mpr fun d hd => ?_
  rcases Nat.eq_zero_or_pos d with rfl | h0
  · rw [map_sub, hG0, component_zero_one, sub_self]
  · rw [map_sub, hG d h0 hd, component_one, if_neg h0.ne', sub_zero]

/-- The term of degree `n + 1` of a relation `E * G = G * B` between series with constant term
`1`, when `G` has no term in the degrees from `1` to `n - 1`: only the terms of degree `n + 1`
of `E` and `B` and the products of their linear terms with the term of degree `n` of `G`
remain. -/
theorem component_succ_add_of_mul_eq_mul {n : ℕ} (hn : 1 ≤ n) {E B G : GradedCompletion 𝒜}
    (hE : component 𝒜 0 E = 1) (hB : component 𝒜 0 B = 1) (hG0 : component 𝒜 0 G = 1)
    (hG : ∀ d, 0 < d → d < n → component 𝒜 d G = 0) (h : E * G = G * B) :
    component 𝒜 (n + 1) E + component 𝒜 1 E * component 𝒜 n G =
      component 𝒜 (n + 1) B + component 𝒜 n G * component 𝒜 1 B := by
  have hE' : E - 1 ∈ degreeGE 𝒜 1 :=
    sub_one_mem_degreeGE_of_component hE fun d h0 h1 => absurd h1 (by omega)
  have hB' : B - 1 ∈ degreeGE 𝒜 1 :=
    sub_one_mem_degreeGE_of_component hB fun d h0 h1 => absurd h1 (by omega)
  have hG' : G - 1 ∈ degreeGE 𝒜 n := sub_one_mem_degreeGE_of_component hG0 hG
  have e1 : E * G = E + (G - 1) + (E - 1) * (G - 1) := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one]; abel
  have e2 : G * B = B + (G - 1) + (G - 1) * (B - 1) := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one]; abel
  have h1 : ∀ x : GradedCompletion 𝒜, component 𝒜 1 (x - 1) = component 𝒜 1 x := fun x => by
    rw [map_sub, component_one, if_neg one_ne_zero, sub_zero]
  have hn' : ∀ x : GradedCompletion 𝒜, component 𝒜 n (x - 1) = component 𝒜 n x := fun x => by
    rw [map_sub, component_one, if_neg (by omega), sub_zero]
  have key := congrArg (component 𝒜 (n + 1)) h
  rw [e1, e2, map_add, map_add, map_add, map_add, add_comm n 1,
    component_add_mul_of_mem_degreeGE hE' hG', add_comm 1 n,
    component_add_mul_of_mem_degreeGE hG' hB', h1, h1, hn'] at key
  have key' : component 𝒜 (n + 1) E + component 𝒜 1 E * component 𝒜 n G +
      component 𝒜 (n + 1) (G - 1) =
      component 𝒜 (n + 1) B + component 𝒜 n G * component 𝒜 1 B +
        component 𝒜 (n + 1) (G - 1) := by
    rw [add_right_comm, key, add_right_comm]
  exact add_right_cancel key'

end GradedCompletion

namespace Kontsevich.Milnor

open FreeAlgebra

variable {K : Type*} [Field K] [CharZero K] {X : Type*} [Fintype X]

/-- **End values from conjugation relations.** Let `α l`, for every variable `l`, be a series in
the completed free algebra, and let `E j`, `B j` (for every `j`), `Ebig`, `Bbig`, `F`, `h j` be
series with constant term `1` such that

* `E j` and `B j` have linear term the variable `j`, `Ebig` and `Bbig` the sum of the variables;
* whenever the `α l` have no term in the degrees `2, …, n`, the term of degree `n + 1` of `B j`
  is that of `E j` plus that of `α j`, and the term of degree `n + 1` of `Bbig` is that of
  `Ebig` plus those of all the `α l`;
* the sum of the `α l` has no term of degree at least `2`;
* in every positive degree, the coefficients of `F` add up to zero;
* `h j` has no term in the degrees `1, …, k - 1`, and `c j` is its term of degree `k`;
* `E j * (h j * F) = h j * F * B j` for every `j`, and `Ebig * F = F * Bbig`.

Then every `α j` has no term in the degrees `2, …, k`, and its term of degree `k + 1` is the
commutator of the variable `j` with `c j`.

In the application `α l` is the value at the bottom end of the `l`-th string of the solution of
the Wirtinger–Knizhnik–Zamolodchikov system, `E j` and `B j` are the holonomies of the loops
around the ends of the `j`-th string in the top and in the bottom face, `Ebig` and `Bbig` those
of the loops around all the ends, `F` is the holonomy of the front edge and `h j` that of the
longitude of the `j`-th string. -/
theorem component_eq_of_mul_eq_mul {k : ℕ} (hk : 1 ≤ k)
    {α E B h : X → GradedCompletion (gradedPart K X)}
    {Ebig Bbig F : GradedCompletion (gradedPart K X)} {c : X → FreeAlgebra K X}
    (hαsum : ∀ d, 2 ≤ d → ∑ l, component (gradedPart K X) d (α l) = 0)
    (hE0 : ∀ j, component (gradedPart K X) 0 (E j) = 1)
    (hE1 : ∀ j, component (gradedPart K X) 1 (E j) = ι K j)
    (hB0 : ∀ j, component (gradedPart K X) 0 (B j) = 1)
    (hB1 : ∀ j, component (gradedPart K X) 1 (B j) = ι K j)
    (hEB : ∀ n, 1 ≤ n → (∀ l d, 2 ≤ d → d ≤ n → component (gradedPart K X) d (α l) = 0) →
      ∀ j, component (gradedPart K X) (n + 1) (B j) =
        component (gradedPart K X) (n + 1) (E j) + component (gradedPart K X) (n + 1) (α j))
    (hEbig0 : component (gradedPart K X) 0 Ebig = 1)
    (hEbig1 : component (gradedPart K X) 1 Ebig = ∑ l, ι K l)
    (hBbig0 : component (gradedPart K X) 0 Bbig = 1)
    (hBbig1 : component (gradedPart K X) 1 Bbig = ∑ l, ι K l)
    (hEBbig : ∀ n, 1 ≤ n → (∀ l d, 2 ≤ d → d ≤ n → component (gradedPart K X) d (α l) = 0) →
      component (gradedPart K X) (n + 1) Bbig =
        component (gradedPart K X) (n + 1) Ebig + ∑ l, component (gradedPart K X) (n + 1) (α l))
    (hF0 : component (gradedPart K X) 0 F = 1)
    (hF : ∀ d, 1 ≤ d → lift K (fun _ : X => (1 : K)) (component (gradedPart K X) d F) = 0)
    (hh0 : ∀ j, component (gradedPart K X) 0 (h j) = 1)
    (hh : ∀ j d, 0 < d → d < k → component (gradedPart K X) d (h j) = 0)
    (hhk : ∀ j, component (gradedPart K X) k (h j) = c j)
    (hrel : ∀ j, E j * (h j * F) = h j * F * B j) (hrelbig : Ebig * F = F * Bbig) (j : X) :
    (∀ d, 2 ≤ d → d ≤ k → component (gradedPart K X) d (α j) = 0) ∧
      component (gradedPart K X) (k + 1) (α j) = ι K j * c j - c j * ι K j := by
  -- one step: from the vanishing below, the term of degree `n` of `F` and the terms of degree
  -- `n + 1` of the `α j`
  have step : ∀ n, 1 ≤ n → n ≤ k →
      (∀ l d, 2 ≤ d → d ≤ n → component (gradedPart K X) d (α l) = 0) →
      (∀ d, 0 < d → d < n → component (gradedPart K X) d F = 0) →
      component (gradedPart K X) n F = 0 ∧ ∀ j, component (gradedPart K X) (n + 1) (α j) =
        ι K j * component (gradedPart K X) n (h j) -
          component (gradedPart K X) n (h j) * ι K j := by
    intro n hn hnk hα hFlow
    have hFn : component (gradedPart K X) n F = 0 := by
      have key := component_succ_add_of_mul_eq_mul hn hEbig0 hBbig0 hF0 hFlow hrelbig
      rw [hEBbig n hn hα, hαsum (n + 1) (by omega), add_zero, hEbig1, hBbig1] at key
      exact eq_zero_of_sum_ι_mul_eq (component_mem n F) (add_left_cancel key) (hF n hn)
    refine ⟨hFn, fun j => ?_⟩
    have hF' : F - 1 ∈ degreeGE (gradedPart K X) n := sub_one_mem_degreeGE_of_component hF0 hFlow
    have hh' : h j - 1 ∈ degreeGE (gradedPart K X) n :=
      sub_one_mem_degreeGE_of_component (hh0 j) fun d h0 hd => hh j d h0 (by omega)
    have hG' := sub_one_mul_mem_degreeGE hh' hF'
    have hGn : component (gradedPart K X) n (h j * F) = component (gradedPart K X) n (h j) := by
      have e := component_mul_of_sub_one_mem_degreeGE (by omega) hh' hF'
      rw [map_sub, map_sub, map_sub, hFn, component_one, if_neg (by omega), sub_zero, sub_zero,
        zero_sub, neg_zero, add_zero] at e
      exact e
    have hGlow : ∀ d, 0 < d → d < n → component (gradedPart K X) d (h j * F) = 0 :=
      fun d h0 hd => by
        have e := mem_degreeGE.mp hG' d hd
        rwa [map_sub, component_one, if_neg h0.ne', sub_zero] at e
    have hG0 : component (gradedPart K X) 0 (h j * F) = 1 := by
      rw [component_zero_mul, hh0, hF0, one_mul]
    have key := component_succ_add_of_mul_eq_mul hn (hE0 j) (hB0 j) hG0 hGlow (hrel j)
    rw [hEB n hn hα j, hE1, hB1, hGn, add_assoc] at key
    rw [eq_sub_iff_add_eq, add_left_cancel key]
  -- induction on the degree
  have ind : ∀ n, 1 ≤ n → n ≤ k →
      (∀ l d, 2 ≤ d → d ≤ n → component (gradedPart K X) d (α l) = 0) ∧
        ∀ d, 0 < d → d < n → component (gradedPart K X) d F = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => ⟨fun l d h2 h1 => absurd h1 (by omega),
        fun d h0 h1 => absurd h1 (by omega)⟩
    | succ n hn ih =>
      intro hnk
      obtain ⟨hα, hFlow⟩ := ih (by omega)
      obtain ⟨hFn, hαn⟩ := step n hn (by omega) hα hFlow
      refine ⟨fun l d h2 hd => ?_, fun d h0 hd => ?_⟩
      · rcases Nat.lt_or_ge d (n + 1) with hlt | hge
        · exact hα l d h2 (by omega)
        · obtain rfl : d = n + 1 := by omega
          rw [hαn l, hh l n (by omega) (by omega), mul_zero, zero_mul, sub_zero]
      · rcases Nat.lt_or_ge d n with hlt | hge
        · exact hFlow d h0 hlt
        · obtain rfl : d = n := by omega
          exact hFn
  obtain ⟨hα, hFlow⟩ := ind k hk le_rfl
  refine ⟨fun d h2 hd => hα j d h2 hd, ?_⟩
  rw [(step k hk le_rfl hα hFlow).2 j, hhk]

end Kontsevich.Milnor
