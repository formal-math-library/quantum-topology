/-
Series of words in a graded completion.
-/
import Canon.Lemmas.KZAssociator.Calculus

/-!
# Series of words in a graded completion

Let `τ q` be elements of degree one of a graded algebra, one for each letter `q` of a finite
alphabet.  A function `c` on the words in this alphabet gives the series `∑ c(w) τ_w` of the
graded completion, where `τ_w` is the product of the elements of the letters of `w`.  The
holonomy of a connection `∑ φ_q τ_q` is of this form, the coefficients being iterated
integrals.  This file contains the algebra of such series: sums, multiples, products, and
derivatives term by term.

## Main definitions

* `Kontsevich.Invariance.wordProd`, `Kontsevich.Invariance.wordSeries`: the product of the
  letters of a word, and the series of a function on words.
* `unitCoeff`, `consCoeff`, `convCoeff`, `insertCoeff`: the coefficients of `1`, of a product
  with an element of degree one on the left, of a product of two series, and of a product with
  an element of degree one in the middle.

## Main results

* `wordSeries_unitCoeff`, `wordSeries_add`, `wordSeries_smul`, `ofHomogeneous_mul_wordSeries`,
  `wordSeries_mul_wordSeries`, `wordSeries_mul_ofHomogeneous_mul`: the algebra.
* `dHasDerivAt_wordSeries`: a series with differentiable coefficients is differentiable.
-/

open KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

section WordSeries

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*}

/-- The product `τ q₁ ⋯ τ qₘ` in `A` of the elements of degree one attached to the letters of
the word `q₁ ⋯ qₘ`; the empty word gives `1`. -/
def wordProd (τ : Q → 𝒜 1) (l : List Q) : A :=
  (l.map fun q => (τ q : A)).prod

/-- The product of the letters of a word of length `m` lies in the piece of degree `m`. -/
theorem wordProd_mem (τ : Q → 𝒜 1) (l : List Q) : wordProd τ l ∈ 𝒜 l.length := by
  induction l with
  | nil => exact SetLike.GradedOne.one_mem
  | cons q l ih =>
    have h := SetLike.GradedMul.mul_mem (τ q).2 ih
    rw [add_comm] at h
    exact h

variable [Fintype Q]

/-- The series `∑ c(w) τ_w` over all words `w` in the finite alphabet `Q`, with complex
coefficients `c`: its component of degree `m` is the sum over the words of length `m`. -/
def wordSeries (τ : Q → 𝒜 1) (c : List Q → ℂ) : GradedCompletion 𝒜 :=
  ofComponents 𝒜 (fun m => ∑ w : Fin m → Q, c (List.ofFn w) • wordProd τ (List.ofFn w))
    fun m => Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (by
      have h := wordProd_mem τ (List.ofFn w)
      rwa [List.length_ofFn] at h)

/-- The component of degree `m` of a series of words is its sum over the words of length
`m`. -/
theorem component_wordSeries (τ : Q → 𝒜 1) (c : List Q → ℂ) (m : ℕ) :
    GradedCompletion.component 𝒜 m (wordSeries τ c) =
      ∑ w : Fin m → Q, c (List.ofFn w) • wordProd τ (List.ofFn w) :=
  component_ofComponents _ _ m

/-- The coefficients of the series `1`: the empty word has coefficient `1`, every other word
`0`. -/
def unitCoeff : List Q → ℂ
  | [] => 1
  | _ :: _ => 0

/-- The coefficients of the product of the element `∑ f(q) τ_q` of degree one with the series
of coefficients `c`: the word `q l` has coefficient `f q * c l`, the empty word `0`. -/
def consCoeff (f : Q → ℂ) (c : List Q → ℂ) : List Q → ℂ
  | [] => 0
  | q :: l => f q * c l

/-- The coefficients of the product of two series of words: the coefficient of a word `l` is
the sum of `c u * c' v` over the cuts `l = u v` of the word. -/
def convCoeff (c c' : List Q → ℂ) (l : List Q) : ℂ :=
  ∑ i ∈ Finset.range (l.length + 1), c (l.take i) * c' (l.drop i)

/-- The series with coefficient `1` at the empty word and `0` at the other words is the unit
of the graded completion. -/
theorem wordSeries_unitCoeff (τ : Q → 𝒜 1) : wordSeries τ (unitCoeff (Q := Q)) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_wordSeries, GradedCompletion.component_one]
  cases d with
  | zero =>
    rw [if_pos rfl]
    refine (Fintype.sum_eq_single (fun i : Fin 0 => i.elim0) fun w hw => ?_).trans ?_
    · exact absurd (Subsingleton.elim _ _) hw
    · rw [List.ofFn_zero]
      exact one_smul ℂ (1 : A)
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [List.ofFn_succ]
    exact zero_smul ℂ _

/-- The series of a sum of two coefficient functions is the sum of the two series. -/
theorem wordSeries_add (τ : Q → 𝒜 1) (c c' : List Q → ℂ) :
    wordSeries τ (fun l => c l + c' l) = wordSeries τ c + wordSeries τ c' := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, component_wordSeries, component_wordSeries, component_wordSeries,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => add_smul _ _ _

/-- The series of a scalar multiple of a coefficient function is the scalar multiple of the
series. -/
theorem wordSeries_smul (τ : Q → 𝒜 1) (k : ℂ) (c : List Q → ℂ) :
    wordSeries τ (fun l => k * c l) = k • wordSeries τ c := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_smul, component_wordSeries, component_wordSeries, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_smul _ _ _

/-- Left multiplication by a letter: the product of the element `∑ f(q) τ_q` of degree one
with the series of coefficients `c` is the series of coefficients `consCoeff f c`. -/
theorem ofHomogeneous_mul_wordSeries (τ : Q → 𝒜 1) (f : Q → ℂ) (c : List Q → ℂ) :
    GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, f q • τ q) * wordSeries τ c =
      wordSeries τ (consCoeff f c) := by
  refine GradedCompletion.ext fun d => ?_
  cases d with
  | zero =>
    rw [component_zero_ofHomogeneous_one_mul, component_wordSeries]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    rw [List.ofFn_zero]
    exact zero_smul ℂ _
  | succ n =>
    rw [component_ofHomogeneous_one_mul, component_wordSeries, component_wordSeries,
      AddSubmonoidClass.coe_finsetSum, Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => Q).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v _ => ?_
    have hcons : List.ofFn ((Fin.consEquiv fun _ : Fin (n + 1) => Q) (q, v)) =
        q :: List.ofFn v := List.ofFn_cons q v
    rw [hcons, Submodule.coe_smul, smul_mul_smul_comm]
    rfl

/-- A series of words whose coefficients are differentiable functions of a real variable is
differentiable component by component, and its derivative is the series of the derivatives of
the coefficients. -/
theorem dHasDerivAt_wordSeries (τ : Q → 𝒜 1) {c : ℝ → List Q → ℂ} {c' : List Q → ℂ} {x : ℝ}
    (h : ∀ l, HasDerivAt (fun y => c y l) (c' l) x) :
    DHasDerivAt 𝒜 (fun y => wordSeries τ (c y)) (wordSeries τ c') x := by
  intro d
  simp only [component_wordSeries]
  exact WHasDerivAt.sum _ fun w _ => WHasDerivAt.smul_const (h _) _

omit [SetLike.GradedMonoid 𝒜] [Fintype Q] in
/-- The product of the letters of a concatenation of two words is the product of the products of
the letters of the two words. -/
theorem wordProd_append (τ : Q → 𝒜 1) (l l' : List Q) :
    wordProd τ (l ++ l') = wordProd τ l * wordProd τ l' := by
  simp only [wordProd, List.map_append, List.prod_append]

omit [Algebra ℂ A] in
/-- A sum over the words of length `a`, written as functions on `Fin a`, does not change when
`a` is replaced by an equal number. -/
theorem sum_ofFn_congr {a b : ℕ} (h : a = b) (G : List Q → A) :
    ∑ w : Fin a → Q, G (List.ofFn w) = ∑ w : Fin b → Q, G (List.ofFn w) := by
  subst h
  rfl

omit [SetLike.GradedMonoid 𝒜] in
/-- The product of the sum over the words of length `i` of the first series and the sum over the
words of length `j` of the second one is a sum over the words of length `i + j`: every such word
is cut after its first `i` letters. -/
theorem sum_smul_wordProd_mul_sum (τ : Q → 𝒜 1) (c c' : List Q → ℂ) (i j : ℕ) :
    (∑ u : Fin i → Q, c (List.ofFn u) • wordProd τ (List.ofFn u)) *
        ∑ v : Fin j → Q, c' (List.ofFn v) • wordProd τ (List.ofFn v) =
      ∑ w : Fin (i + j) → Q, (c ((List.ofFn w).take i) * c' ((List.ofFn w).drop i)) •
        wordProd τ (List.ofFn w) := by
  rw [Finset.sum_mul_sum, ← (Fin.appendEquiv i j).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have h : List.ofFn (Fin.appendEquiv i j (u, v)) = List.ofFn u ++ List.ofFn v :=
    List.ofFn_fin_append u v
  rw [h, List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn),
    wordProd_append, smul_mul_smul_comm]

/-- The product of two series of words. -/
theorem wordSeries_mul_wordSeries (τ : Q → 𝒜 1) (c c' : List Q → ℂ) :
    wordSeries τ c * wordSeries τ c' = wordSeries τ (convCoeff c c') := by
  apply GradedCompletion.ext
  intro m
  rw [GradedCompletion.component_mul, component_wordSeries,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [component_wordSeries, convCoeff, List.length_ofFn, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i + (m - i) = m := by
    have := Finset.mem_range.mp hi
    omega
  rw [sum_smul_wordProd_mul_sum]
  exact sum_ofFn_congr him fun l => (c (l.take i) * c' (l.drop i)) • wordProd τ l

/-- The coefficients of the product of a series of words, an element `∑ d(q) τ_q` of degree one
and a second series of words. -/
def insertCoeff (c : List Q → ℂ) (d : Q → ℂ) (c' : List Q → ℂ) (l : List Q) : ℂ :=
  ∑ k : Fin l.length, c (l.take k) * d (l.get k) * c' (l.drop (k + 1))

omit [Fintype Q] in
/-- Cutting a word in two and taking the first letter off the second part is the same as choosing
a letter of the word: the coefficients of a product of two series, the second of which begins
with a letter, are those of the product with the letter in the middle. -/
theorem convCoeff_consCoeff (c c' : List Q → ℂ) (d : Q → ℂ) :
    convCoeff c (consCoeff d c') = insertCoeff c d c' := by
  funext l
  rw [convCoeff, insertCoeff, Finset.sum_range_succ, List.drop_length, consCoeff, mul_zero,
    add_zero, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.drop_eq_getElem_cons k.isLt, consCoeff, List.get_eq_getElem, mul_assoc]

/-- The product of a series of words, an element of degree one and a second series of words. -/
theorem wordSeries_mul_ofHomogeneous_mul (τ : Q → 𝒜 1) (c c' : List Q → ℂ) (d : Q → ℂ) :
    wordSeries τ c * GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, d q • τ q) * wordSeries τ c' =
      wordSeries τ (insertCoeff c d c') := by
  rw [mul_assoc, ofHomogeneous_mul_wordSeries, wordSeries_mul_wordSeries, convCoeff_consCoeff]

end WordSeries

end Invariance

end Kontsevich

end
