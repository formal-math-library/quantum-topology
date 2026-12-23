/-
`n` strands of one colour in Rouquier's category of quiver Hecke algebras: the object `E_s^n` is
the sum of `n!` copies of the divided power `E_s^{(n)}`, with grading shifts whose generating
function is the quantum factorial.
-/
import Canon.Lemmas.KLR.NilHeckeFactor
import Canon.Lemmas.KacMoody.DividedPowerFactorial
import Canon.Lemmas.KacMoody.HalfDecategorificationThree
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The powers of `E_s` in the category `B`

On `E_s^n` the dots and the crossings satisfy the relations of the nilHecke ring on `n` strands
(`KacMoody.isNilHecke_cls`), the staircase of dots followed by the crossing of all the strands
being the idempotent `b_n`. The splitting of `Canon.Lemmas.KLR.NilHeckeFactor` gives `n!` pairs
of 2-endomorphisms `η j`, `θ j` of `E_s^n` with `θ j ≫ η j' = b_n` for `j = j'` and zero
otherwise and `∑ j, η j ≫ θ j = 𝟙` (`KacMoody.B.exists_factor_power`), homogeneous in the
grading of `B` (`KacMoody.B.exists_factor_power_graded`). Hence

* `KacMoody.B.K0.of_power`: `[E_s^n] = n! [E_s^{(n)}]` in `B_i^{≤1}`, and
  `KacMoody.B.K0.of_E_pow`: `[E_s]^n = n! [E_s^{(n)}]`;
* `KacMoody.B.gradedDivClass_smul`: `[E_s^n] = [n]_s! [E_s^{(n)}]` in `B_{•i}^{≤1}`, where
  `[n]_s!` is the product over `j < n` of the quantum integers
  `[j + 1]_s = T^{j d_s} + T^{(j - 2) d_s} + ⋯ + T^{-j d_s}`, and
  `KacMoody.B.gradedK0.of_E_pow`: `[E_s]^n = [n]_s! [E_s^{(n)}]`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

namespace B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- On `E_s^n`, the staircase of the classes of the dots times the longest word in the classes
of the crossings, a product in the order of the diagrams, is the class of the idempotent
`b_n`. -/
theorem nilStair_mul_nilLong_cls (s : I) (n : ℕ) :
    KLRAlgebra.nilStair (fun a => cls (fun _ x y => halfRel k Q x y) (List.replicate n s)
        (oneDot k s a (n - 1 - a))) n *
      KLRAlgebra.nilLong (fun a => cls (fun _ x y => halfRel k Q x y) (List.replicate n s)
        (oneCross k s a (n - 2 - a))) n = MulOpposite.op (divIdem k Q s n) := by
  rw [← cls_halfStair (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) s n,
    ← cls_halfLong s n, ← cls_mul (halfStair_mem_cells s n) (halfLong_mem_cells s n),
    cls_of_mem (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n))]
  rfl

/-- The identity of `E_s^n` is a sum of `n!` orthogonal idempotents that factor through the
idempotent `b_n`: there are `n!` pairs of 2-endomorphisms `η j`, `θ j` of `E_s^n` such that
`θ j ≫ η j'` is `b_n` for `j = j'` and zero otherwise, and the sum of the `η j ≫ θ j` is the
identity. -/
theorem exists_factor_power (s : I) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (η θ : ι → (power k Q s n ⟶ power k Q s n)),
      (∀ j j', θ j ≫ η j' = if j = j' then divIdem k Q s n else 0) ∧
      ∑ j, η j ≫ θ j = 𝟙 (power k Q s n) ∧ Fintype.card ι = n.factorial := by
  obtain ⟨ι, _, _, e, p, i, h₁, h₂, -, -, hc⟩ :=
    (isNilHecke_cls (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) s n).exists_factor
      (fun _ => ⊤) 0 trivial (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial) trivial trivial
  refine ⟨ι, inferInstance, inferInstance, fun j => (i j).unop, fun j => (p j).unop,
    fun j j' => ?_, ?_, ?_⟩
  · refine (congrArg MulOpposite.unop (h₁ j j')).trans ?_
    by_cases hjj : j = j'
    · rw [if_pos hjj, if_pos hjj]
      exact congrArg MulOpposite.unop (nilStair_mul_nilLong_cls k Q s n)
    · rw [if_neg hjj, if_neg hjj]
      rfl
  · have h := congrArg MulOpposite.unop h₂
    rw [Finset.unop_sum] at h
    exact h
  · have h := hc ℕ 1
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Finset.card_range, smul_eq_mul,
      mul_one] at h
    rw [h, Finset.prod_range_add_one_eq_factorial]

/-- In the grading of `B`, with `c` the degree of a dot `x_s`, the identity of `E_s^n` is a sum
of `n!` orthogonal idempotents `η j ≫ θ j` that factor through the idempotent `b_n`, where
`θ j` has degree `(n (n - 1) / 2 - e j) c` and `η j` the opposite degree, and the generating
function of the `e j` is the product of the `1 + q + ⋯ + q ^ j` for `j < n`. -/
theorem exists_factor_power_graded (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : ι → ℕ)
      (η θ : ι → (power k Q s n ⟶ power k Q s n)),
      (∀ j j', θ j ≫ η j' = if j = j' then divIdem k Q s n else 0) ∧
      ∑ j, η j ≫ θ j = 𝟙 (power k Q s n) ∧
      (∀ j, η j ∈ (grading k Q C hQ).deg (power k Q s n) (power k Q s n)
        (-(((n.choose 2 : ℕ) - (e j : ℤ)) * C.pairing s s))) ∧
      (∀ j, θ j ∈ (grading k Q C hQ).deg (power k Q s n) (power k Q s n)
        (((n.choose 2 : ℕ) - (e j : ℤ)) * C.pairing s s)) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ r ∈ Finset.range (j + 1), q ^ r := by
  let _ := grading k Q C hQ
  have h1 : (1 : (End (power k Q s n))ᵐᵒᵖ).unop ∈
      Grading.deg (power k Q s n) (power k Q s n) 0 := Grading.id_mem _
  have hmul : ∀ (m m' : ℤ) (x y : (End (power k Q s n))ᵐᵒᵖ),
      x.unop ∈ Grading.deg (power k Q s n) (power k Q s n) m →
      y.unop ∈ Grading.deg (power k Q s n) (power k Q s n) m' →
      (x * y).unop ∈ Grading.deg (power k Q s n) (power k Q s n) (m + m') :=
    fun _ _ _ _ hx hy => Grading.comp_mem hx hy
  have hX : ∀ a, a < n → (cls (fun _ x y => halfRel k Q x y) (List.replicate n s)
      (oneDot k s a (n - 1 - a))).unop ∈
        Grading.deg (power k Q s n) (power k Q s n) (C.pairing s s) := by
    intro a ha
    rw [cls_of_mem (oneDot_mem_cells s (by omega))]
    exact PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (halfDot_mem_homogeneousPart C.pairing _ s _)
  have hS : (KLRAlgebra.nilStair (fun a => cls (fun _ x y => halfRel k Q x y)
      (List.replicate n s) (oneDot k s a (n - 1 - a))) n).unop ∈
        Grading.deg (power k Q s n) (power k Q s n) ((n.choose 2 : ℕ) * C.pairing s s) := by
    rw [← cls_halfStair (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) s n,
      cls_of_mem (halfStair_mem_cells s n)]
    exact PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (halfStair_mem_homogeneousPart C.pairing s n)
  have hL : (KLRAlgebra.nilLong (fun a => cls (fun _ x y => halfRel k Q x y)
      (List.replicate n s) (oneCross k s a (n - 2 - a))) n).unop ∈
        Grading.deg (power k Q s n) (power k Q s n) ((n.choose 2 : ℕ) * -C.pairing s s) := by
    rw [← cls_halfLong s n, cls_of_mem (halfLong_mem_cells s n)]
    exact Grading.mem_of_eq (by ring)
      (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
        (halfLong_mem_homogeneousPart C.pairing s n))
  obtain ⟨ι, _, _, e, p, i, h₁, h₂, hp, hi, hc⟩ :=
    (isNilHecke_cls (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) s n).exists_factor
      (fun m => (Grading.deg (power k Q s n) (power k Q s n) m).comap
        ((MulOpposite.opAddEquiv (α := End (power k Q s n))).symm :
          (End (power k Q s n))ᵐᵒᵖ →+ End (power k Q s n)))
      (C.pairing s s) h1 hmul hX hS hL
  refine ⟨ι, inferInstance, inferInstance, e, fun j => (i j).unop, fun j => (p j).unop,
    fun j j' => ?_, ?_, hi, hp, hc⟩
  · refine (congrArg MulOpposite.unop (h₁ j j')).trans ?_
    by_cases hjj : j = j'
    · rw [if_pos hjj, if_pos hjj]
      exact congrArg MulOpposite.unop (nilStair_mul_nilLong_cls k Q s n)
    · rw [if_neg hjj, if_neg hjj]
      rfl
  · have h := congrArg MulOpposite.unop h₂
    rw [Finset.unop_sum] at h
    exact h

/-- In `B_i^{≤1}` the class of `E_s^n` is `n!` times the class of the `n`-th divided power:
`[E_s^n] = n! [E_s^{(n)}]`. -/
theorem K0.of_power (s : I) (n : ℕ) :
    K0.of k Q (power k Q s n) = n.factorial • divClass k Q s n := by
  obtain ⟨ι, _, _, η, θ, h₁, h₂, hcard⟩ := exists_factor_power k Q s n
  have h := classOf_eq_sum_of_factor (divIdem_comp_divIdem k Q s n) η θ h₁ h₂
  rw [Finset.sum_const, Finset.card_univ, hcard] at h
  exact h

/-- In `B_i^{≤1}` the `n`-th power of the class of `E_s` is the class of `E_s^n`. -/
theorem K0.of_E_pow_eq (s : I) (n : ℕ) :
    K0.of k Q (E k Q s) ^ n = K0.of k Q (power k Q s n) := by
  induction n with
  | zero => exact (pow_zero _).trans (K0.one_eq k Q)
  | succ n ih =>
    rw [pow_succ, ih]
    refine (K0.of_mul_of k Q (power k Q s n) (E k Q s)).trans ?_
    exact congrArg (K0.of k Q) (congrArg (word k Q) List.replicate_succ'.symm)

/-- In `B_i^{≤1}` the `n`-th power of the class of `E_s` is `n!` times the class of the `n`-th
divided power: `[E_s]^n = n! [E_s^{(n)}]`. -/
theorem K0.of_E_pow (s : I) (n : ℕ) :
    K0.of k Q (E k Q s) ^ n = n.factorial • divClass k Q s n :=
  (K0.of_E_pow_eq k Q s n).trans (K0.of_power k Q s n)

variable (C : QuantumGroup.CartanDatum I)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- In `B_{•i}^{≤1}` the class of `E_s^n` is `[n]_s! [E_s^{(n)}]`, where `[n]_s!` is the product
over `j < n` of the quantum integers
`[j + 1]_s = T^{j d_s} + T^{(j - 2) d_s} + ⋯ + T^{-j d_s}`: the `n!` summands `E_s^{(n)}` of
`E_s^n` carry the grading shifts whose generating function is the quantum factorial. -/
theorem gradedDivClass_smul (s : I) (n : ℕ) :
    (∏ j ∈ Finset.range n, ∑ r ∈ Finset.range (j + 1),
        (LaurentPolynomial.T (((j : ℤ) - 2 * (r : ℤ)) * (C.d s : ℤ)) : LaurentPolynomial ℤ)) •
      gradedDivClass k Q C hQ s n = gradedK0.of k Q C hQ (power k Q s n) 0 := by
  let _ := grading k Q C hQ
  have hp : C.pairing s s = 2 * (C.d s : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  obtain ⟨ι, _, _, e, η, θ, h₁, h₂, hη, hθ, hc⟩ := exists_factor_power_graded k Q C hQ s n
  have hsum := classOfShiftedIdem_eq_sum_of_factor 0
    (fun j : ι => -(((n.choose 2 : ℕ) - (e j : ℤ)) * C.pairing s s))
    (divIdem_comp_divIdem k Q s n) (divIdem_mem_grading k Q C hQ s n) η θ hη
    (fun j => Grading.mem_of_eq (by ring) (hθ j)) h₁ h₂
  have hprod : (∏ j ∈ Finset.range n, ∑ r ∈ Finset.range (j + 1),
      (LaurentPolynomial.T (((j : ℤ) - 2 * (r : ℤ)) * (C.d s : ℤ)) : LaurentPolynomial ℤ)) =
      ∑ j, (LaurentPolynomial.T ((2 * (e j : ℤ) - (n.choose 2 : ℕ)) * -(C.d s : ℤ)) :
        LaurentPolynomial ℤ) := by
    rw [sum_T_eq_prod_quantum (-(C.d s : ℤ)) n e (hc _ _)]
    refine Finset.prod_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ring
  rw [hprod, Finset.sum_smul]
  refine Eq.trans ?_ hsum.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (SplitGrothendieck.T_smul_classOfShiftedIdem (power k Q s n) (divShift C s n) _
    (divIdem k Q s n) (divIdem_comp_divIdem k Q s n) (divIdem_mem_grading k Q C hQ s n)).trans
    (classOfShiftedIdem_congr _ (by rw [divShift, hp]; ring) rfl _ _ _ _)

/-- In `B_{•i}^{≤1}` the `n`-th power of the class of `E_s` is the class of `E_s^n`. -/
theorem gradedK0.of_E_pow_eq (s : I) (n : ℕ) :
    gradedK0.of k Q C hQ (E k Q s) 0 ^ n = gradedK0.of k Q C hQ (power k Q s n) 0 := by
  induction n with
  | zero => exact (pow_zero _).trans (gradedK0.one_eq k Q C hQ)
  | succ n ih =>
    rw [pow_succ, ih]
    refine (gradedK0.of_mul_of k Q C hQ (power k Q s n) (E k Q s) 0 0).trans ?_
    rw [add_zero]
    exact congrArg (fun M => gradedK0.of k Q C hQ M 0)
      (congrArg (word k Q) List.replicate_succ'.symm)

/-- In `B_{•i}^{≤1}` the `n`-th power of the class of `E_s` is `[n]_s! [E_s^{(n)}]`, where
`[n]_s!` is the product over `j < n` of the quantum integers
`[j + 1]_s = T^{j d_s} + T^{(j - 2) d_s} + ⋯ + T^{-j d_s}`. -/
theorem gradedK0.of_E_pow (s : I) (n : ℕ) :
    gradedK0.of k Q C hQ (E k Q s) 0 ^ n =
      (∏ j ∈ Finset.range n, ∑ r ∈ Finset.range (j + 1),
        (LaurentPolynomial.T (((j : ℤ) - 2 * (r : ℤ)) * (C.d s : ℤ)) : LaurentPolynomial ℤ)) •
        gradedDivClass k Q C hQ s n :=
  (gradedK0.of_E_pow_eq k Q C hQ s n).trans (gradedDivClass_smul k Q C hQ s n).symm

end B

end KacMoody
