import Canon.KashiwaraVergne.Ass
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Canon.KashiwaraVergne.AssExtend

section

/-!
# Coefficients of noncommutative formal series

A series in `KV.Ass K X` is determined by its coefficients `KV.Ass.coeff w` on words, and the
coefficients of a product are given by the rule for multiplying series: cut the word in two in
all possible ways.
-/

namespace KV

namespace Ass

variable {K : Type*} [Field K] {X : Type*}

/-- The coefficient of a word, unfolded: the coordinate on that word of the term of the series
whose degree is the length of the word. -/
theorem coeff_apply (w : List X) (f : Ass K X) :
    coeff w f = (FreeAlgebra.basisFreeMonoid K X).repr
      (PowerSeries.coeff w.length (f : PowerSeries (FreeAlgebra K X))) (FreeMonoid.ofList w) :=
  rfl

/-- In the term of degree `d` of a series, words of another length do not occur. -/
theorem repr_coeff_eq_zero (f : Ass K X) {d : ℕ} {w : FreeMonoid X} (h : w.length ≠ d) :
    (FreeAlgebra.basisFreeMonoid K X).repr
      (PowerSeries.coeff d (f : PowerSeries (FreeAlgebra K X))) w = 0 :=
  FreeAlgebra.repr_eq_zero_of_mem_gradedPart (f.2 d) h

/-- Two noncommutative formal series with the same coefficients on all words are equal. -/
theorem ext {f g : Ass K X} (h : ∀ w, coeff w f = coeff w g) : f = g := by
  apply Subtype.ext
  ext d
  apply (FreeAlgebra.basisFreeMonoid K X).repr.injective
  ext w
  by_cases hw : w.length = d
  · subst hw
    exact h (FreeMonoid.toList w)
  · rw [repr_coeff_eq_zero f hw, repr_coeff_eq_zero g hw]

/-- Two noncommutative formal series are equal exactly when their coefficients agree. -/
theorem ext_iff {f g : Ass K X} : f = g ↔ ∀ w, coeff w f = coeff w g :=
  ⟨fun h _ => h ▸ rfl, ext⟩

/-- The coefficient of a word in a product of two series: the sum, over all ways of cutting
the word into a beginning and an end, of the coefficient of the beginning in the first factor
times the coefficient of the end in the second. -/
theorem coeff_mul (f g : Ass K X) (w : List X) :
    coeff w (f * g) =
      ∑ i ∈ Finset.range (w.length + 1), coeff (w.take i) f * coeff (w.drop i) g := by
  rw [coeff_apply, Subalgebra.coe_mul, PowerSeries.coeff_mul, map_sum, Finsupp.finsetSum_apply,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [FreeAlgebra.repr_mul_of_mem_gradedPart (f.2 i), coeff_apply, coeff_apply,
    List.length_take, List.length_drop, min_eq_left hi]
  rfl

/-- The series `1` has coefficient one on the empty word and zero on every other word. -/
theorem coeff_one (w : List X) : coeff w (1 : Ass K X) = if w = [] then 1 else 0 := by
  classical
  rw [coeff_apply, Subalgebra.coe_one, PowerSeries.coeff_one]
  split_ifs with h1 h2 h2
  · subst h2
    have : (1 : FreeAlgebra K X) = FreeAlgebra.basisFreeMonoid K X 1 := by
      simp [FreeAlgebra.basisFreeMonoid_apply]
    rw [this, Module.Basis.repr_self]
    exact Finsupp.single_eq_same
  · exact absurd (List.length_eq_zero_iff.mp h1) h2
  · subst h2
    exact absurd rfl h1
  · simp

/-- The generator `x` has coefficient one on the one-letter word `x` and zero on every other
word. -/
theorem coeff_gen [DecidableEq X] (x : X) (w : List X) :
    coeff w (gen x : Ass K X) = if w = [x] then 1 else 0 := by
  have hx : FreeAlgebra.ι K x = FreeAlgebra.basisFreeMonoid K X (FreeMonoid.of x) := by
    simp [FreeAlgebra.basisFreeMonoid_apply]
  rw [coeff_apply]
  change (FreeAlgebra.basisFreeMonoid K X).repr
    (PowerSeries.coeff w.length (PowerSeries.monomial 1 (FreeAlgebra.ι K x)))
    (FreeMonoid.ofList w) = _
  rw [PowerSeries.coeff_monomial, hx]
  by_cases h2 : w = [x]
  · subst h2
    rw [if_pos rfl, if_pos (by simp), Module.Basis.repr_self]
    exact Finsupp.single_eq_same
  · rw [if_neg h2]
    split_ifs with h1
    · rw [Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne fun h => h2 h
    · simp


/-- The coefficient of a word in `gen x * f`: strip the first letter if it is `x`. -/
theorem coeff_gen_mul [DecidableEq X] (x : X) (f : Ass K X) (w : List X) :
    coeff w (gen x * f) = if w.head? = some x then coeff w.tail f else 0 := by
  rw [coeff_mul]
  cases w with
  | nil => simp [coeff_gen]
  | cons y w =>
    rw [Finset.sum_eq_single 1]
    · simp [coeff_gen, eq_comm]
    · intro i hi' hi
      rw [coeff_gen, if_neg, zero_mul]
      intro h
      have := congrArg List.length h
      simp at this hi'
      omega
    · intro h
      simp at h

/-- The coefficient of a word in `f * gen x`: strip the last letter if it is `x`. -/
theorem coeff_mul_gen [DecidableEq X] (x : X) (f : Ass K X) (w : List X) :
    coeff w (f * gen x) = if w.getLast? = some x then coeff w.dropLast f else 0 := by
  rw [coeff_mul]
  rcases List.eq_nil_or_concat w with rfl | ⟨l, y, rfl⟩
  · simp [coeff_gen]
  · rw [List.concat_eq_append, Finset.sum_eq_single l.length]
    · simp [coeff_gen, eq_comm]
    · intro i hi hne
      rw [coeff_gen, if_neg, mul_zero]
      intro h
      have := congrArg List.length h
      simp at this hi
      omega
    · intro h
      simp at h

end Ass

end KV


end

section

/-!
# Terms, starting degrees and infinite sums of noncommutative formal series

Lemmas on the homogeneous terms of the elements of `KV.Ass K X`, on the submodules
`GradedCompletion.degreeGE` of series that start in a given degree (they are two-sided ideals
and only `0` lies in all of them), on `KV.Ass.sum` and `KV.Ass.extend`, on the substitution
`KV.Ass.subst` (it is multiplicative and sends the generator `x` to `b x`), and on the
derivations `KV.Ass.polyDer d` and `KV.Ass.der d` (Leibniz rule, values on the generators,
linearity in `d`), and on the value `KV.Ass.evalSeries p f` of a power series in one variable
at a series (linearity in `p`, values of constants, of `X` and of monomials, coefficients of
`p(x)` for a generator `x`).
-/

open Finset

namespace FreeAlgebra

variable {K : Type*} [CommSemiring K] {X : Type*}

/-- The homogeneous component of degree `e` of a word is the word itself if its length is `e`,
and zero otherwise. -/
theorem homogeneousComponent_basis (e : ℕ) (w : FreeMonoid X) :
    homogeneousComponent K X e (basisFreeMonoid K X w) =
      if w.length = e then basisFreeMonoid K X w else 0 := by
  rw [homogeneousComponent, Module.Basis.constr_basis]

/-- A polynomial that is homogeneous of degree `e` is its own component of degree `e`. -/
theorem homogeneousComponent_of_mem {e : ℕ} {a : FreeAlgebra K X} (ha : a ∈ gradedPart K X e) :
    homogeneousComponent K X e a = a := by
  rw [gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    rw [homogeneousComponent_basis, if_pos (show w.length = e from hw)]
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, iha, ihb]
  | smul r a _ iha => rw [map_smul, iha]

end FreeAlgebra

namespace KV

namespace Ass

variable {K : Type*} [Field K] {X Y : Type*}

/-- The term of degree `e` of a series is homogeneous of degree `e`. -/
theorem component_mem (e : ℕ) (f : Ass K X) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) e f ∈ FreeAlgebra.gradedPart K X e :=
  f.2 e

/-- Two series with the same terms in every degree are equal. -/
theorem ext_component {f g : Ass K X}
    (h : ∀ e, GradedCompletion.component (FreeAlgebra.gradedPart K X) e f =
      GradedCompletion.component (FreeAlgebra.gradedPart K X) e g) : f = g :=
  Subtype.ext (PowerSeries.ext h)

/-- The term of degree `e` of a product of series. -/
theorem component_mul (f g : Ass K X) (e : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) e (f * g) =
      ∑ p ∈ antidiagonal e, GradedCompletion.component (FreeAlgebra.gradedPart K X) p.1 f *
        GradedCompletion.component (FreeAlgebra.gradedPart K X) p.2 g :=
  PowerSeries.coeff_mul e _ _

/-- The term of degree `d` of a commutator of series. -/
theorem component_lie (f g : Ass K X) (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) d ⁅f, g⁆ =
      ∑ p ∈ antidiagonal d, ⁅GradedCompletion.component (FreeAlgebra.gradedPart K X) p.1 f,
        GradedCompletion.component (FreeAlgebra.gradedPart K X) p.2 g⁆ := by
  rw [Ring.lie_def, map_sub, component_mul, component_mul,
    ← Finset.Nat.sum_antidiagonal_swap (n := d)
      (f := fun p => GradedCompletion.component (FreeAlgebra.gradedPart K X) p.1 g *
        GradedCompletion.component (FreeAlgebra.gradedPart K X) p.2 f),
    ← Finset.sum_sub_distrib]
  rfl

/-- The coefficient of a word is read off from the term whose degree is the length of the
word. -/
theorem coeff_eq_repr_component (w : List X) (f : Ass K X) :
    coeff w f = (FreeAlgebra.basisFreeMonoid K X).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart K X) w.length f)
      (FreeMonoid.ofList w) :=
  rfl

/-- The terms of a series built by `mkLinear`. -/
theorem component_mkLinear {M : Type*} [AddCommMonoid M] [Module K M]
    (L : ℕ → M →ₗ[K] FreeAlgebra K X) (e : ℕ) (m : M) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) e (mkLinear L m) =
      FreeAlgebra.homogeneousComponent K X e (L e m) := by
  exact PowerSeries.coeff_mk e fun e => FreeAlgebra.homogeneousComponent K X e (L e m)

/-- The term of degree `e` of the sum of a sequence of series: only the first `e + 1` members
of the sequence contribute. -/
theorem component_sum (s : ℕ → Ass K X) (e : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) e (sum s) =
      ∑ d ∈ range (e + 1), GradedCompletion.component (FreeAlgebra.gradedPart K X) e (s d) := by
  rw [sum, component_mkLinear, FreeAlgebra.homogeneousComponent_of_mem]
  · simp
  · simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact Submodule.sum_mem _ fun d _ => component_mem e (s d)

/-- The coefficient of a word `w` in the sum of a sequence of series: only the members up to
the length of `w` contribute. -/
theorem coeff_sum (s : ℕ → Ass K X) (w : List X) :
    coeff w (sum s) = ∑ d ∈ range (w.length + 1), coeff w (s d) := by
  simp only [coeff_eq_repr_component, component_sum, map_sum, Finsupp.finsetSum_apply]

/-- A series has no terms of degree below `n` exactly when its terms of degree `d < n`
vanish. -/
theorem mem_degreeGE_iff {f : Ass K X} {n : ℕ} :
    f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n ↔
      ∀ d < n, GradedCompletion.component (FreeAlgebra.gradedPart K X) d f = 0 := by
  simp [GradedCompletion.degreeGE, Submodule.mem_iInf]

/-- A series has no terms of degree below `n` exactly when its coefficients on the words of
length less than `n` vanish. -/
theorem mem_degreeGE_iff_coeff {f : Ass K X} {n : ℕ} :
    f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n ↔
      ∀ w : List X, w.length < n → coeff w f = 0 := by
  rw [mem_degreeGE_iff]
  constructor
  · intro h w hw
    rw [coeff_eq_repr_component, h _ hw]
    simp
  · intro h d hd
    apply (FreeAlgebra.basisFreeMonoid K X).repr.injective
    ext w
    by_cases hw : w.length = d
    · subst hw
      rw [map_zero]
      exact h (FreeMonoid.toList w) hd
    · rw [FreeAlgebra.repr_eq_zero_of_mem_gradedPart (component_mem d f) hw]
      simp

/-- Series without terms of degree below `n` have no terms of degree below `m ≤ n`. -/
theorem degreeGE_antitone {m n : ℕ} (h : m ≤ n) :
    GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n ≤
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) m := by
  intro f hf
  rw [mem_degreeGE_iff] at hf ⊢
  exact fun d hd => hf d (lt_of_lt_of_le hd h)

/-- The product of a series starting in degree `m` and a series starting in degree `n` starts
in degree `m + n`. -/
theorem mul_mem_degreeGE {f g : Ass K X} {m n : ℕ}
    (hf : f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) m)
    (hg : g ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) :
    f * g ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) (m + n) := by
  rw [mem_degreeGE_iff] at hf hg ⊢
  intro d hd
  rw [component_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : p.1 < m
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- Multiplying on the right keeps the starting degree. -/
theorem mul_mem_degreeGE_left {f : Ass K X} {n : ℕ}
    (hf : f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) (g : Ass K X) :
    f * g ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n := by
  have h := mul_mem_degreeGE hf (n := 0) (g := g) (by rw [mem_degreeGE_iff]; intro d hd; omega)
  simpa using h

/-- Multiplying on the left keeps the starting degree. -/
theorem mul_mem_degreeGE_right (f : Ass K X) {g : Ass K X} {n : ℕ}
    (hg : g ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) :
    f * g ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n := by
  have h := mul_mem_degreeGE (m := 0) (f := f) (by rw [mem_degreeGE_iff]; intro d hd; omega) hg
  simpa using h

/-- Two series whose difference starts in arbitrarily high degree are equal. -/
theorem eq_of_forall_sub_mem_degreeGE {f g : Ass K X}
    (h : ∀ n, f - g ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) : f = g := by
  apply ext_component
  intro e
  have := mem_degreeGE_iff.mp (h (e + 1)) e (Nat.lt_succ_self e)
  rwa [map_sub, sub_eq_zero] at this

/-- The sum of a sequence of series in which the `d`-th member starts in degree `d` agrees
with its partial sum of length `N` up to terms of degree at least `N`. -/
theorem sum_sub_partial_mem_degreeGE {s : ℕ → Ass K X}
    (hs : ∀ d, s d ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) d) (N : ℕ) :
    sum s - ∑ d ∈ range N, s d ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) N := by
  rw [mem_degreeGE_iff]
  intro e he
  rw [map_sub, component_sum, map_sum, sub_eq_zero]
  refine Finset.sum_subset (fun d hd => ?_) (fun d _ hd => ?_)
  · rw [mem_range] at hd ⊢
    omega
  · rw [mem_range] at hd
    exact mem_degreeGE_iff.mp (hs d) e (by omega)


/-- The generator `x`, as a power series over the free algebra, is the letter `x` in degree
one. -/
theorem coe_gen (x : X) :
    ((gen x : Ass K X) : PowerSeries (FreeAlgebra K X)) =
      PowerSeries.monomial 1 (FreeAlgebra.ι K x) :=
  rfl

/-- A word of length `d`, viewed as a series, has a single term, in degree `d`. -/
theorem coe_lift_gen_basis (w : FreeMonoid X) :
    ((FreeAlgebra.lift K (gen : X → Ass K X) (FreeAlgebra.basisFreeMonoid K X w) : Ass K X) :
      PowerSeries (FreeAlgebra K X)) =
      PowerSeries.monomial w.length (FreeAlgebra.basisFreeMonoid K X w) := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [FreeAlgebra.basisFreeMonoid_apply, map_one, map_one, Subalgebra.coe_one,
      FreeMonoid.length_one, PowerSeries.monomial_zero_eq_C_apply, map_one]
  | of_mul x w ih =>
    rw [← FreeAlgebra.basisFreeMonoid_mul, map_mul, Subalgebra.coe_mul, ih,
      FreeAlgebra.basisFreeMonoid_apply K X (FreeMonoid.of x), FreeMonoid.lift_eval_of,
      FreeAlgebra.lift_ι_apply, coe_gen, PowerSeries.monomial_mul_monomial,
      FreeMonoid.length_mul, FreeMonoid.length_of]

/-- The term of degree `e` of a polynomial that is homogeneous of degree `d`, viewed as a
series: the polynomial itself if `e = d`, and zero otherwise. -/
theorem component_lift_gen_of_mem {d : ℕ} {a : FreeAlgebra K X}
    (ha : a ∈ FreeAlgebra.gradedPart K X d) (e : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) e
      (FreeAlgebra.lift K (gen : X → Ass K X) a) = if e = d then a else 0 := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    have hw : w.length = d := hw
    subst hw
    change PowerSeries.coeff e ((FreeAlgebra.lift K (gen : X → Ass K X)
      (FreeAlgebra.basisFreeMonoid K X w) : Ass K X) : PowerSeries (FreeAlgebra K X)) = _
    rw [coe_lift_gen_basis, PowerSeries.coeff_monomial]
  | zero => simp
  | add a b _ _ iha ihb =>
    rw [map_add, map_add, iha, ihb]
    split_ifs <;> simp
  | smul r a _ iha =>
    rw [map_smul, map_smul, iha]
    split_ifs <;> simp

/-- A polynomial that is homogeneous of degree `d`, viewed as a series, starts in degree
`d`. -/
theorem lift_gen_mem_degreeGE {d : ℕ} {a : FreeAlgebra K X}
    (ha : a ∈ FreeAlgebra.gradedPart K X d) :
    FreeAlgebra.lift K (gen : X → Ass K X) a ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) d := by
  rw [mem_degreeGE_iff]
  intro e he
  rw [component_lift_gen_of_mem ha, if_neg (ne_of_lt he)]

/-- A series agrees with the polynomial made of its terms of degree less than `N` up to
terms of degree at least `N`. -/
theorem sub_lift_gen_mem_degreeGE (f : Ass K X) (N : ℕ) :
    f - FreeAlgebra.lift K (gen : X → Ass K X)
        (∑ d ∈ range N, GradedCompletion.component (FreeAlgebra.gradedPart K X) d f) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) N := by
  rw [mem_degreeGE_iff]
  intro e he
  rw [map_sub, map_sum, map_sum, sub_eq_zero]
  rw [Finset.sum_eq_single e]
  · rw [component_lift_gen_of_mem (component_mem e f), if_pos rfl]
  · intro d _ hd
    rw [component_lift_gen_of_mem (component_mem d f), if_neg (Ne.symm hd)]
  · intro h
    exact absurd (mem_range.mpr he) h

/-- Every series is a polynomial up to terms of degree at least `N`. -/
theorem exists_sub_lift_gen_mem_degreeGE (f : Ass K X) (N : ℕ) :
    ∃ a : FreeAlgebra K X, f - FreeAlgebra.lift K (gen : X → Ass K X) a ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) N :=
  ⟨_, sub_lift_gen_mem_degreeGE f N⟩

/-- The extension of a linear map on polynomials sends series starting in degree `n` to
series starting in degree `n`. -/
theorem extend_mem_degreeGE (φ : FreeAlgebra K X →ₗ[K] Ass K Y) {f : Ass K X} {n : ℕ}
    (hf : f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) :
    extend φ f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) n := by
  rw [mem_degreeGE_iff] at hf ⊢
  intro e he
  change GradedCompletion.component _ e (sum fun d => φ (GradedCompletion.component _ d f)) = 0
  rw [component_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [mem_range] at hd
  rw [hf d (by omega), map_zero, map_zero]

/-- On a polynomial, the extension of a linear map `φ` that does not lower degrees is `φ`. -/
theorem extend_lift_gen {φ : FreeAlgebra K X →ₗ[K] Ass K Y}
    (hφ : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart K X d,
      φ a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) d) (a : FreeAlgebra K X) :
    extend φ (FreeAlgebra.lift K (gen : X → Ass K X) a) = φ a := by
  suffices h : extend φ ∘ₗ (FreeAlgebra.lift K (gen : X → Ass K X)).toLinearMap = φ from
    LinearMap.congr_fun h a
  apply (FreeAlgebra.basisFreeMonoid K X).ext
  intro w
  apply ext_component
  intro e
  change GradedCompletion.component _ e (sum fun d => φ (GradedCompletion.component _ d
    (FreeAlgebra.lift K (gen : X → Ass K X) (FreeAlgebra.basisFreeMonoid K X w)))) = _
  rw [component_sum]
  simp only [component_lift_gen_of_mem (FreeAlgebra.basisFreeMonoid_mem_gradedPart w)]
  by_cases he : w.length ≤ e
  · rw [Finset.sum_eq_single w.length]
    · rw [if_pos rfl]
    · intro d _ hd
      rw [if_neg hd, map_zero, map_zero]
    · intro h
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le he)) h
  · rw [mem_degreeGE_iff.mp (hφ _ _ (FreeAlgebra.basisFreeMonoid_mem_gradedPart w)) e
      (not_le.mp he)]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [mem_range] at hd
    rw [if_neg (by omega), map_zero, map_zero]


/-- Products of series that agree up to terms of degree at least `n` agree up to terms of
degree at least `n`. -/
theorem mul_sub_mul_mem_degreeGE {f f' g g' : Ass K X} {n : ℕ}
    (hf : f - f' ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n)
    (hg : g - g' ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) :
    f * g - f' * g' ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n := by
  have h : f * g - f' * g' = (f - f') * g + f' * (g - g') := by
    rw [sub_mul, mul_sub]
    abel
  rw [h]
  exact Submodule.add_mem _ (mul_mem_degreeGE_left hf g) (mul_mem_degreeGE_right f' hg)

/-- The extension of a linear map `φ` that does not lower degrees agrees with `φ` on a
polynomial approximation, up to terms of high degree. -/
theorem extend_sub_mem_degreeGE {φ : FreeAlgebra K X →ₗ[K] Ass K Y}
    (hφ : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart K X d,
      φ a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) d)
    {f : Ass K X} {a : FreeAlgebra K X} {n : ℕ}
    (h : f - FreeAlgebra.lift K (gen : X → Ass K X) a ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) :
    extend φ f - φ a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) n := by
  have := extend_mem_degreeGE φ h
  rwa [map_sub, extend_lift_gen hφ] at this

/-- The extension to series of an algebra map on polynomials that does not lower degrees is
multiplicative. -/
theorem extend_mul {φ : FreeAlgebra K X →ₐ[K] Ass K Y}
    (hφ : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart K X d,
      φ a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) d) (f g : Ass K X) :
    extend φ.toLinearMap (f * g) = extend φ.toLinearMap f * extend φ.toLinearMap g := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  obtain ⟨a, ha⟩ := exists_sub_lift_gen_mem_degreeGE f N
  obtain ⟨b, hb⟩ := exists_sub_lift_gen_mem_degreeGE g N
  have hab : f * g - FreeAlgebra.lift K (gen : X → Ass K X) (a * b) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) N := by
    rw [map_mul]
    exact mul_sub_mul_mem_degreeGE ha hb
  have h1 := extend_sub_mem_degreeGE (φ := φ.toLinearMap) hφ hab
  have h2 := mul_sub_mul_mem_degreeGE (extend_sub_mem_degreeGE (φ := φ.toLinearMap) hφ ha)
    (extend_sub_mem_degreeGE (φ := φ.toLinearMap) hφ hb)
  have h3 := Submodule.sub_mem _ h1 h2
  simpa using h3

/-- The extension to series of an algebra map on polynomials that does not lower degrees
sends `1` to `1`. -/
theorem extend_one {φ : FreeAlgebra K X →ₐ[K] Ass K Y}
    (hφ : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart K X d,
      φ a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) d) :
    extend φ.toLinearMap (1 : Ass K X) = 1 := by
  have h := extend_lift_gen (φ := φ.toLinearMap) hφ 1
  simpa using h

/-- The extension of a linear map `φ` that does not lower degrees takes the value `φ x` on
the generator `x`. -/
theorem extend_gen {φ : FreeAlgebra K X →ₗ[K] Ass K Y}
    (hφ : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart K X d,
      φ a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) d) (x : X) :
    extend φ (gen x) = φ (FreeAlgebra.ι K x) := by
  have h := extend_lift_gen hφ (FreeAlgebra.ι K x)
  simpa using h

/-- If a linear map `φ` on polynomials that does not lower degrees satisfies the Leibniz rule,
so does its extension to series. -/
theorem extend_leibniz {φ : FreeAlgebra K X →ₗ[K] Ass K X}
    (hφ : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart K X d,
      φ a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) d)
    (hL : ∀ a b, φ (a * b) = FreeAlgebra.lift K (gen : X → Ass K X) a * φ b +
      φ a * FreeAlgebra.lift K (gen : X → Ass K X) b) (f g : Ass K X) :
    extend φ (f * g) = f * extend φ g + extend φ f * g := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  obtain ⟨a, ha⟩ := exists_sub_lift_gen_mem_degreeGE f N
  obtain ⟨b, hb⟩ := exists_sub_lift_gen_mem_degreeGE g N
  have hab : f * g - FreeAlgebra.lift K (gen : X → Ass K X) (a * b) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) N := by
    rw [map_mul]
    exact mul_sub_mul_mem_degreeGE ha hb
  have h1 := extend_sub_mem_degreeGE hφ hab
  have h2 := mul_sub_mul_mem_degreeGE ha (extend_sub_mem_degreeGE hφ hb)
  have h3 := mul_sub_mul_mem_degreeGE (extend_sub_mem_degreeGE hφ ha) hb
  have h4 := Submodule.sub_mem _ h1 (Submodule.add_mem _ h2 h3)
  rw [hL] at h4
  have e : extend φ (f * g) - (f * extend φ g + extend φ f * g) =
      extend φ (f * g) - (FreeAlgebra.lift K (gen : X → Ass K X) a * φ b +
        φ a * FreeAlgebra.lift K (gen : X → Ass K X) b) -
      (f * extend φ g - FreeAlgebra.lift K (gen : X → Ass K X) a * φ b +
        (extend φ f * g - φ a * FreeAlgebra.lift K (gen : X → Ass K X) b)) := by
    abel
  rw [e]
  exact h4

/-- Two linear maps between algebras of series that keep starting degrees and agree on
polynomials are equal. -/
theorem linearMap_ext_of_lift_gen {T T' : Ass K X →ₗ[K] Ass K Y}
    (hT : ∀ n, ∀ f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n,
      T f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) n)
    (hT' : ∀ n, ∀ f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n,
      T' f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) n)
    (h : ∀ a, T (FreeAlgebra.lift K (gen : X → Ass K X) a) =
      T' (FreeAlgebra.lift K (gen : X → Ass K X) a)) : T = T' := by
  refine LinearMap.ext fun f => ?_
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  obtain ⟨a, ha⟩ := exists_sub_lift_gen_mem_degreeGE f N
  have h1 := Submodule.sub_mem _ (hT N _ ha) (hT' N _ ha)
  rw [map_sub, map_sub, h a] at h1
  simpa using h1


/-- A series starts in degree one exactly when its constant term vanishes. -/
theorem mem_degreeGE_one_iff {f : Ass K X} :
    f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1 ↔ coeff [] f = 0 := by
  rw [mem_degreeGE_iff_coeff]
  constructor
  · intro h
    exact h [] (by simp)
  · intro h w hw
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [this, h]

/-- The generators start in degree one. -/
theorem gen_mem_degreeGE_one (x : X) :
    (gen x : Ass K X) ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1 := by
  classical
  rw [mem_degreeGE_one_iff, coeff_gen, if_neg (by simp)]

/-- The constant term of a scalar, viewed as a series, is the scalar. -/
theorem coeff_nil_algebraMap (r : K) : coeff [] (algebraMap K (Ass K X) r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, coeff_one, if_pos rfl, smul_eq_mul, mul_one]

/-- A series minus its constant term starts in degree one. -/
theorem sub_algebraMap_coeff_nil_mem (f : Ass K X) :
    f - algebraMap K (Ass K X) (coeff [] f) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1 := by
  rw [mem_degreeGE_one_iff, map_sub, coeff_nil_algebraMap, sub_self]

/-- An algebra map from polynomials to series that sends every letter to a series without
constant term sends a word of length `d` to a series starting in degree `d`. -/
theorem lift_basis_mem_degreeGE {c : X → Ass K Y}
    (hc : ∀ x, c x ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) 1)
    (w : FreeMonoid X) :
    FreeAlgebra.lift K c (FreeAlgebra.basisFreeMonoid K X w) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) w.length := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [mem_degreeGE_iff]
    intro e he
    simp at he
  | of_mul x w ih =>
    rw [← FreeAlgebra.basisFreeMonoid_mul, map_mul, FreeMonoid.length_mul, FreeMonoid.length_of,
      FreeAlgebra.basisFreeMonoid_apply K X (FreeMonoid.of x), FreeMonoid.lift_eval_of,
      FreeAlgebra.lift_ι_apply]
    exact mul_mem_degreeGE (hc x) ih

/-- An algebra map from polynomials to series that sends every letter to a series without
constant term does not lower degrees. -/
theorem lift_mem_degreeGE {c : X → Ass K Y}
    (hc : ∀ x, c x ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) 1) (d : ℕ)
    (a : FreeAlgebra K X) (ha : a ∈ FreeAlgebra.gradedPart K X d) :
    FreeAlgebra.lift K c a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) d := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    have hw : w.length = d := hw
    subst hw
    exact lift_basis_mem_degreeGE hc w
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha

/-- The extension of a sum of linear maps is the sum of the extensions. -/
theorem extend_add (φ ψ : FreeAlgebra K X →ₗ[K] Ass K Y) :
    extend (φ + ψ) = extend φ + extend ψ := by
  refine LinearMap.ext fun f => ?_
  simp only [extend, LinearMap.comp_apply, LinearMap.add_apply]
  rw [← map_add]
  rfl

/-- The extension of a scalar multiple of a linear map is the multiple of the extension. -/
theorem extend_smul (c : K) (φ : FreeAlgebra K X →ₗ[K] Ass K Y) :
    extend (c • φ) = c • extend φ := by
  refine LinearMap.ext fun f => ?_
  simp only [extend, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [← map_smul]
  rfl

/-! ### Substitution -/


/-- The algebra map on polynomials that underlies substitution does not lower degrees. -/
theorem subst_aux_mem_degreeGE (b : X → Ass K Y) (d : ℕ) (a : FreeAlgebra K X)
    (ha : a ∈ FreeAlgebra.gradedPart K X d) :
    FreeAlgebra.lift K (fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x))) a ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) d :=
  lift_mem_degreeGE (fun x => sub_algebraMap_coeff_nil_mem (b x)) d a ha

/-- Substitution is multiplicative. -/
theorem subst_mul (b : X → Ass K Y) (f g : Ass K X) :
    subst b (f * g) = subst b f * subst b g :=
  extend_mul (subst_aux_mem_degreeGE b) f g

/-- Substitution sends `1` to `1`. -/
theorem subst_one (b : X → Ass K Y) : subst b (1 : Ass K X) = 1 :=
  extend_one (subst_aux_mem_degreeGE b)

/-- Substitution sends the generator `x` to `b x` without its constant term. -/
theorem subst_gen (b : X → Ass K Y) (x : X) :
    subst b (gen x) = b x - algebraMap K (Ass K Y) (coeff [] (b x)) := by
  have h := extend_gen (φ := (FreeAlgebra.lift K fun x =>
    b x - algebraMap K (Ass K Y) (coeff [] (b x))).toLinearMap) (subst_aux_mem_degreeGE b) x
  rw [AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply] at h
  exact h

/-- Substitution sends the generator `x` to `b x` when `b x` has no constant term. -/
theorem subst_gen_of_coeff_nil {b : X → Ass K Y} {x : X} (h : coeff [] (b x) = 0) :
    subst b (gen x) = b x := by
  rw [subst_gen, h, map_zero, sub_zero]

/-- Substitution keeps starting degrees. -/
theorem subst_mem_degreeGE (b : X → Ass K Y) {f : Ass K X} {n : ℕ}
    (hf : f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) :
    subst b f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) n :=
  extend_mem_degreeGE _ hf

/-- Substitution fixes scalars. -/
theorem subst_algebraMap (b : X → Ass K Y) (r : K) :
    subst b (algebraMap K (Ass K X) r) = algebraMap K (Ass K Y) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, subst_one, Algebra.algebraMap_eq_smul_one]

end Ass

/-! ### Derivations with prescribed values on the generators -/


namespace Ass

variable {K : Type*} [Field K] {X : Type*}

/-- The algebra map into the square-zero extension that defines `polyDer` has the inclusion of
polynomials into series as its first component. -/
theorem fst_lift_inl_add_inr (d : X → Ass K X) (a : FreeAlgebra K X) :
    TrivSqZeroExt.fst (FreeAlgebra.lift K (fun x => (TrivSqZeroExt.inl (gen x) +
      TrivSqZeroExt.inr (d x) : TrivSqZeroExt (Ass K X) (Ass K X))) a) =
      FreeAlgebra.lift K (gen : X → Ass K X) a := by
  have h : (TrivSqZeroExt.fstHom K (Ass K X) (Ass K X)).comp
      (FreeAlgebra.lift K (fun x => (TrivSqZeroExt.inl (gen x) +
        TrivSqZeroExt.inr (d x) : TrivSqZeroExt (Ass K X) (Ass K X)))) =
      FreeAlgebra.lift K (gen : X → Ass K X) := by
    ext x
    simp
  exact AlgHom.congr_fun h a

/-- The polynomial derivation `polyDer d` satisfies the Leibniz rule. -/
theorem polyDer_mul (d : X → Ass K X) (a b : FreeAlgebra K X) :
    polyDer d (a * b) = FreeAlgebra.lift K (gen : X → Ass K X) a * polyDer d b +
      polyDer d a * FreeAlgebra.lift K (gen : X → Ass K X) b := by
  simp only [polyDer, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    LinearMap.restrictScalars_apply, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul,
    fst_lift_inl_add_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

/-- The polynomial derivation `polyDer d` sends the letter `x` to `d x`. -/
theorem polyDer_ι (d : X → Ass K X) (x : X) : polyDer d (FreeAlgebra.ι K x) = d x := by
  simp [polyDer]

/-- The polynomial derivation `polyDer d` kills `1`. -/
theorem polyDer_one (d : X → Ass K X) : polyDer d 1 = 0 := by
  simp [polyDer]

end Ass

namespace Ass

variable {K : Type*} [Field K] {X : Type*}

/-- If every `d x` is a series without constant term, `polyDer d` sends a word of length `e`
to a series starting in degree `e`. -/
theorem polyDer_basis_mem_degreeGE {d : X → Ass K X}
    (hd : ∀ x, d x ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1)
    (w : FreeMonoid X) :
    polyDer d (FreeAlgebra.basisFreeMonoid K X w) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) w.length := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [mem_degreeGE_iff]
    intro e he
    simp at he
  | of_mul x w ih =>
    rw [← FreeAlgebra.basisFreeMonoid_mul, polyDer_mul, FreeMonoid.length_mul,
      FreeMonoid.length_of, FreeAlgebra.basisFreeMonoid_apply K X (FreeMonoid.of x),
      FreeMonoid.lift_eval_of, FreeAlgebra.lift_ι_apply, polyDer_ι]
    refine Submodule.add_mem _ (mul_mem_degreeGE (gen_mem_degreeGE_one x) ih) ?_
    refine mul_mem_degreeGE (hd x) ?_
    exact lift_gen_mem_degreeGE (FreeAlgebra.basisFreeMonoid_mem_gradedPart w)

/-- If every `d x` is a series without constant term, `polyDer d` does not lower degrees. -/
theorem polyDer_mem_degreeGE {d : X → Ass K X}
    (hd : ∀ x, d x ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1) (e : ℕ)
    (a : FreeAlgebra K X) (ha : a ∈ FreeAlgebra.gradedPart K X e) :
    polyDer d a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) e := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    have hw : w.length = e := hw
    subst hw
    exact polyDer_basis_mem_degreeGE hd w
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha

/-- The derivation `der d` satisfies the Leibniz rule, for series `d x` without constant
term. -/
theorem der_mul {d : X → Ass K X}
    (hd : ∀ x, d x ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1)
    (f g : Ass K X) : der d (f * g) = f * der d g + der d f * g :=
  extend_leibniz (polyDer_mem_degreeGE hd) (polyDer_mul d) f g

/-- The derivation `der d` sends the generator `x` to `d x`, for series `d x` without
constant term. -/
theorem der_gen {d : X → Ass K X}
    (hd : ∀ x, d x ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1) (x : X) :
    der d (gen x) = d x := by
  have h := extend_gen (polyDer_mem_degreeGE hd) x
  rwa [polyDer_ι] at h

/-- The derivation `der d` kills `1`. -/
theorem der_one {d : X → Ass K X}
    (hd : ∀ x, d x ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1) :
    der d (1 : Ass K X) = 0 := by
  have h := extend_lift_gen (polyDer_mem_degreeGE hd) 1
  rwa [map_one, polyDer_one] at h

/-- The derivation `der d` keeps starting degrees. -/
theorem der_mem_degreeGE (d : X → Ass K X) {f : Ass K X} {n : ℕ}
    (hf : f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n) :
    der d f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) n :=
  extend_mem_degreeGE _ hf

/-- The commutator of a generator with any series has no constant term. -/
theorem gen_mul_sub_mul_gen_mem (x : X) (a : Ass K X) :
    gen x * a - a * gen x ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) 1 := by
  have h1 := mul_mem_degreeGE_left (gen_mem_degreeGE_one (K := K) x) a
  have h2 := mul_mem_degreeGE_right a (gen_mem_degreeGE_one (K := K) x)
  exact Submodule.sub_mem _ h1 h2

end Ass

namespace Ass

variable {K : Type*} [Field K] {X : Type*}

/-- A linear map from polynomials to series that satisfies the Leibniz rule and sends each
letter `x` to `d x` is `polyDer d`. -/
theorem eq_polyDer {d : X → Ass K X} {φ : FreeAlgebra K X →ₗ[K] Ass K X}
    (hL : ∀ a b, φ (a * b) = FreeAlgebra.lift K (gen : X → Ass K X) a * φ b +
      φ a * FreeAlgebra.lift K (gen : X → Ass K X) b)
    (hφ : ∀ x, φ (FreeAlgebra.ι K x) = d x) : φ = polyDer d := by
  apply (FreeAlgebra.basisFreeMonoid K X).ext
  intro w
  induction w using FreeMonoid.inductionOn' with
  | one =>
    have h1 := hL 1 1
    have h0 : FreeAlgebra.lift K (gen : X → Ass K X) 1 = 1 := map_one _
    rw [mul_one, h0, one_mul, mul_one] at h1
    have h2 : φ 1 = 0 := by simpa using h1
    rw [FreeAlgebra.basisFreeMonoid_apply, map_one, h2, polyDer_one]
  | of_mul x w ih =>
    rw [← FreeAlgebra.basisFreeMonoid_mul, hL, polyDer_mul, ih,
      FreeAlgebra.basisFreeMonoid_apply K X (FreeMonoid.of x), FreeMonoid.lift_eval_of, hφ,
      polyDer_ι]

/-- `polyDer` is additive in the prescribed values. -/
theorem polyDer_add (d d' : X → Ass K X) : polyDer (d + d') = polyDer d + polyDer d' := by
  symm
  apply eq_polyDer
  · intro a b
    simp only [LinearMap.add_apply, polyDer_mul, mul_add, add_mul]
    abel
  · intro x
    simp [polyDer_ι]

/-- `polyDer` is homogeneous in the prescribed values. -/
theorem polyDer_smul (c : K) (d : X → Ass K X) : polyDer (c • d) = c • polyDer d := by
  symm
  apply eq_polyDer
  · intro a b
    simp only [LinearMap.smul_apply, polyDer_mul, smul_add, mul_smul_comm, smul_mul_assoc]
  · intro x
    simp [polyDer_ι]

/-- `der` is additive in the prescribed values. -/
theorem der_add (d d' : X → Ass K X) : der (d + d') = der d + der d' := by
  rw [der, polyDer_add, extend_add]
  rfl

/-- `der` is homogeneous in the prescribed values. -/
theorem der_smul (c : K) (d : X → Ass K X) : der (c • d) = c • der d := by
  rw [der, polyDer_smul, extend_smul]
  rfl

end Ass

end KV

namespace KV

namespace Ass

variable {K : Type*} [Field K] {X : Type*}

/-! ### The value of a power series in one variable at a series -/

/-- The coefficient of a word `w` in `p(f)` is the sum of the coefficients of `w` in
`p_k f ^ k` for `k` up to the length of `w`. -/
theorem coeff_evalSeries (p : PowerSeries K) (f : Ass K X) (w : List X) :
    coeff w (evalSeries p f) =
      ∑ k ∈ range (w.length + 1), PowerSeries.coeff k p * coeff w (f ^ k) := by
  rw [evalSeries, coeff_sum]
  simp only [map_smul, smul_eq_mul]

/-- The zero power series has value zero. -/
theorem evalSeries_zero (f : Ass K X) : evalSeries (0 : PowerSeries K) f = 0 := by
  apply ext
  intro w
  rw [coeff_evalSeries]
  simp

/-- The value of a sum of power series is the sum of the values. -/
theorem evalSeries_add (p q : PowerSeries K) (f : Ass K X) :
    evalSeries (p + q) f = evalSeries p f + evalSeries q f := by
  apply ext
  intro w
  rw [map_add, coeff_evalSeries, coeff_evalSeries, coeff_evalSeries, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, add_mul]

/-- The value of a scalar multiple of a power series is the multiple of the value. -/
theorem evalSeries_smul (c : K) (p : PowerSeries K) (f : Ass K X) :
    evalSeries (c • p) f = c • evalSeries p f := by
  apply ext
  intro w
  rw [map_smul, coeff_evalSeries, coeff_evalSeries, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_assoc]

/-- The value of a constant power series `c` is the constant series `c`. -/
theorem evalSeries_C (c : K) (f : Ass K X) :
    evalSeries (PowerSeries.C c) f = algebraMap K (Ass K X) c := by
  apply ext
  intro w
  rw [coeff_evalSeries, Finset.sum_eq_single 0]
  · simp [Algebra.algebraMap_eq_smul_one]
  · intro k _ hk
    rw [PowerSeries.coeff_C, if_neg hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- The value of the power series `X` at a series `f` without constant term is `f`. -/
theorem evalSeries_X {f : Ass K X} (hf : coeff [] f = 0) :
    evalSeries (PowerSeries.X : PowerSeries K) f = f := by
  apply ext
  intro w
  rw [coeff_evalSeries]
  cases w with
  | nil => simp [hf, PowerSeries.coeff_X]
  | cons x w =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk
      rw [PowerSeries.coeff_X, if_neg hk, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by simp)) h

/-- A power of a series without constant term starts in the degree of the exponent. -/
theorem pow_mem_degreeGE {f : Ass K X} (hf : coeff [] f = 0) (k : ℕ) :
    f ^ k ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) k := by
  induction k with
  | zero =>
    rw [mem_degreeGE_iff]
    intro d hd
    omega
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_degreeGE ih (mem_degreeGE_one_iff.mpr hf)

/-- The value of the monomial `c X ^ k` at a series `f` without constant term is `c f ^ k`. -/
theorem evalSeries_monomial {f : Ass K X} (hf : coeff [] f = 0) (k : ℕ) (c : K) :
    evalSeries (PowerSeries.monomial k c) f = c • f ^ k := by
  apply ext
  intro w
  rw [coeff_evalSeries, map_smul, smul_eq_mul]
  by_cases hk : k < w.length + 1
  · rw [Finset.sum_eq_single k]
    · rw [PowerSeries.coeff_monomial_same]
    · intro j _ hj
      rw [PowerSeries.coeff_monomial, if_neg hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · rw [mem_degreeGE_iff_coeff.mp (pow_mem_degreeGE hf k) w (by omega), mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [PowerSeries.coeff_monomial, if_neg, zero_mul]
    have := Finset.mem_range.mp hj
    omega

/-- The coefficient of the word `x ^ k` in the power `x ^ j` of a generator. -/
theorem coeff_replicate_gen_pow [DecidableEq X] (x : X) (j k : ℕ) :
    coeff (List.replicate k x) ((gen x : Ass K X) ^ j) = if j = k then 1 else 0 := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]
    cases k <;> simp [List.replicate_succ]
  | succ j ih =>
    rw [pow_succ', coeff_gen_mul]
    cases k with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ, List.head?_cons, if_pos rfl, List.tail_cons, ih]
      simp

/-- If the `m`-th member of a sequence of series starts in degree `d + m * e` with `e ≥ 1`,
then the sum of the sequence minus its first `N` members starts in degree `d + N * e`. -/
theorem sum_sub_partial_mem_degreeGE_add {s : ℕ → Ass K X} {d e : ℕ} (he : 1 ≤ e)
    (hs : ∀ m, s m ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) (d + m * e))
    (N : ℕ) :
    Ass.sum s - ∑ m ∈ range N, s m ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) (d + N * e) := by
  rw [Ass.mem_degreeGE_iff_coeff]
  intro w hw
  have hz : ∀ m, N ≤ m → Ass.coeff w (s m) = 0 := fun m hm =>
    Ass.mem_degreeGE_iff_coeff.mp (hs m) w
      (lt_of_lt_of_le hw (Nat.add_le_add_left (Nat.mul_le_mul_right e hm) d))
  have hz' : ∀ m, w.length < m → Ass.coeff w (s m) = 0 := fun m hm =>
    Ass.mem_degreeGE_iff_coeff.mp (hs m) w (by nlinarith)
  rw [map_sub, Ass.coeff_sum, map_sum, sub_eq_zero]
  rcases le_total N (w.length + 1) with h | h
  · symm
    exact Finset.sum_subset (Finset.range_mono h) fun m _ hm =>
      hz m (not_lt.mp (Finset.mem_range.not.mp hm))
  · exact Finset.sum_subset (Finset.range_mono h) fun m _ hm =>
      hz' m (by have := Finset.mem_range.not.mp hm; omega)

end Ass

end KV


end
