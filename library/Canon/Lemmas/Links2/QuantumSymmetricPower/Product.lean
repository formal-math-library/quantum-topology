/-
The product of two monomials in variables that commute up to a power of `q`.
-/
import Canon.Lemmas.Links2.QuantumSymmetricPower.Exchange

/-!
# The product of monomials in `q`-commuting variables

* `order a b`: the number of pairs of a factor `x_j` of `x^a` and a factor `x_i` of `x^b` with
  `i < j`.
* `product q`: the product `x^a x^b = q ^ order a b x^(a + b)` of the polynomials of degrees `m` and
  `n` in variables with `x_j x_i = q x_i x_j` for `i < j`.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup

variable {k : Type*} [Field k] {N m n : ℕ}

/-- The number of pairs of a factor `x_j` of the first and `x_i` of the second monomial with
`i < j`. -/
def order (a b : Fin N → ℤ) : ℤ :=
  ∑ j, a j * ∑ i ∈ Finset.univ.filter (· < j), b i

/-- The product of two monomials in variables with `x_j x_i = q x_i x_j` for `i < j`. -/
noncomputable def product (q : kˣ) :
    (Finset.finAntidiagonal N m →₀ k) →ₗ[k] (Finset.finAntidiagonal N n →₀ k) →ₗ[k]
      (Finset.finAntidiagonal N (m + n) →₀ k) :=
  Finsupp.linearCombination k fun a => Finsupp.linearCombination k fun b =>
    Finsupp.single ⟨a.1 + b.1, by
      have ha := Finset.mem_finAntidiagonal.1 a.2
      have hb := Finset.mem_finAntidiagonal.1 b.2
      simp [Finset.sum_add_distrib, ha, hb]⟩
      ((q ^ order (fun i => (a.1 i : ℤ)) (fun i => (b.1 i : ℤ)) : kˣ) : k)

/-- The product of Laurent monomials. -/
noncomputable def laurentProduct (q : kˣ) :
    ((Fin N → ℤ) →₀ k) →ₗ[k] ((Fin N → ℤ) →₀ k) →ₗ[k] ((Fin N → ℤ) →₀ k) :=
  Finsupp.linearCombination k fun a => Finsupp.linearCombination k fun b =>
    Finsupp.single (a + b) ((q ^ order a b : kˣ) : k)

/-- The product of multiples of Laurent monomials. -/
theorem laurentProduct_single (q : kˣ) (a b : Fin N → ℤ) (c d : k) :
    laurentProduct q (Finsupp.single a c) (Finsupp.single b d) =
      Finsupp.single (a + b) (c * d * ((q ^ order a b : kˣ) : k)) := by
  simp [laurentProduct, mul_assoc]

/-- The products agree. -/
theorem toLaurent_product (q : kˣ) (x : Finset.finAntidiagonal N m →₀ k)
    (y : Finset.finAntidiagonal N n →₀ k) :
    toLaurent (product q x y) = laurentProduct q (toLaurent x) (toLaurent y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | single b d =>
      rw [toLaurent_single, toLaurent_single, laurentProduct_single, product,
        Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single,
        Finsupp.smul_single, Finsupp.smul_single, toLaurent_single]
      congr 1
      · simp [mul_assoc]

/-- The order is additive in the first monomial. -/
theorem order_add_left (a a' b : Fin N → ℤ) : order (a + a') b = order a b + order a' b := by
  simp [order, add_mul, Finset.sum_add_distrib]

/-- The order is additive in the second monomial. -/
theorem order_add_right (a b b' : Fin N → ℤ) : order a (b + b') = order a b + order a b' := by
  simp [order, mul_add, Finset.sum_add_distrib]

/-- The order with a variable on the left. -/
theorem order_single_left (j : Fin N) (b : Fin N → ℤ) :
    order (Pi.single j 1) b = ∑ i ∈ Finset.univ.filter (· < j), b i := by
  simp [order, Pi.single_apply]

/-- The order with a variable on the right. -/
theorem order_single_right (a : Fin N → ℤ) (i : Fin N) :
    order a (Pi.single i 1) = ∑ j ∈ Finset.univ.filter (i < ·), a j := by
  simp [order, Pi.single_apply, Finset.sum_ite]

/-- The order is subtractive in the first monomial. -/
theorem order_sub_left (a a' b : Fin N → ℤ) : order (a - a') b = order a b - order a' b := by
  simp [order, sub_mul, Finset.sum_sub_distrib]

/-- The order is subtractive in the second monomial. -/
theorem order_sub_right (a b b' : Fin N → ℤ) : order a (b - b') = order a b - order a b' := by
  simp [order, mul_sub, Finset.sum_sub_distrib]

/-- Two neighbouring variables on the left. -/
theorem order_single_succ_left {i j : Fin N} (h : i.1 + 1 = j) (b : Fin N → ℤ) :
    order (Pi.single j 1) b = order (Pi.single i 1) b + b i := by
  have e : Finset.univ.filter (· < j) = insert i (Finset.univ.filter (· < i)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [order_single_left, order_single_left, e, Finset.sum_insert (by simp), add_comm]

/-- Two neighbouring variables on the right. -/
theorem order_single_succ_right {i j : Fin N} (h : i.1 + 1 = j) (a : Fin N → ℤ) :
    order a (Pi.single i 1) = order a (Pi.single j 1) + a j := by
  have e : Finset.univ.filter (i < ·) = insert j (Finset.univ.filter (j < ·)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [order_single_right, order_single_right, e, Finset.sum_insert (by simp), add_comm]

/-- The exponent of the torus at `e_i - e_j`. -/
theorem sum_single_sub_single (i j : Fin N) (b : Fin N → ℤ) :
    ∑ l, (Pi.single i 1 - Pi.single j 1 : Fin N → ℤ) l * b l = b i - b j := by
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

/-- An exchange of two neighbouring variables, applied to a product, in the form
`E (x y) = (E x) (K y) + x (E y)`. -/
theorem exchange_product (q : kˣ) {i j : Fin N} (h : i.1 + 1 = j)
    (x : Finset.finAntidiagonal N m →₀ k) (y : Finset.finAntidiagonal N n →₀ k) :
    exchange q i j (product q x y) =
      product q (exchange q i j x) (torus q (Pi.single i 1 - Pi.single j 1) y) +
        product q x (exchange q i j y) := by
  refine toLaurent_injective ?_
  simp only [map_add, toLaurent_exchange, toLaurent_product, toLaurent_torus]
  generalize toLaurent x = x, toLaurent y = y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']
    abel
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, hy, hy']
      abel
    | single b d =>
      simp only [laurentProduct_single, laurentExchange_single, laurentTorus_single,
        sum_single_sub_single]
      rw [show a - Pi.single j 1 + Pi.single i 1 + b = a + b - Pi.single j 1 + Pi.single i 1 by abel,
        show a + (b - Pi.single j 1 + Pi.single i 1) = a + b - Pi.single j 1 + Pi.single i 1 by abel,
        ← Finsupp.single_add, order_add_left, order_sub_left, order_single_succ_left h,
        order_add_right, order_sub_right, order_single_succ_right h, Pi.add_apply, qInt_add',
        show order a b - (order (Pi.single i 1) b + b i) + order (Pi.single i 1) b =
          -b i + order a b by ring,
        show order a b - order a (Pi.single j 1) + (order a (Pi.single j 1) + a j) =
          a j + order a b by ring, show b i - b j = -b j + b i by ring]
      simp only [zpow_add, Units.val_mul]
      congr 1
      have e : ((q ^ b i : kˣ) : k) * ((q ^ (-b i) : kˣ) : k) = 1 := val_zpow_mul_neg q _
      linear_combination -(c * d * qInt q (a j) * ((q ^ (-b j) : kˣ) : k) *
        ((q ^ order a b : kˣ) : k)) * e

/-- The reverse exchange, applied to a product, in the form `F (x y) = (F x) y + (K⁻¹ x) (F y)`. -/
theorem exchange_product' (q : kˣ) {i j : Fin N} (h : i.1 + 1 = j)
    (x : Finset.finAntidiagonal N m →₀ k) (y : Finset.finAntidiagonal N n →₀ k) :
    exchange q j i (product q x y) =
      product q (exchange q j i x) y +
        product q (torus q (-(Pi.single i 1 - Pi.single j 1)) x) (exchange q j i y) := by
  refine toLaurent_injective ?_
  simp only [map_add, toLaurent_exchange, toLaurent_product, toLaurent_torus, neg_sub]
  generalize toLaurent x = x, toLaurent y = y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']
    abel
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, hy, hy']
      abel
    | single b d =>
      simp only [laurentProduct_single, laurentExchange_single, laurentTorus_single,
        sum_single_sub_single]
      rw [show a - Pi.single i 1 + Pi.single j 1 + b = a + b - Pi.single i 1 + Pi.single j 1 by abel,
        show a + (b - Pi.single i 1 + Pi.single j 1) = a + b - Pi.single i 1 + Pi.single j 1 by abel,
        ← Finsupp.single_add, order_add_left, order_sub_left, order_single_succ_left h,
        order_add_right, order_sub_right, order_single_succ_right h, Pi.add_apply, qInt_add,
        show order a b - order (Pi.single i 1) b + (order (Pi.single i 1) b + b i) =
          b i + order a b by ring,
        show order a b - (order a (Pi.single j 1) + a j) + order a (Pi.single j 1) =
          -a j + order a b by ring, show a j - a i = -a i + a j by ring]
      simp only [zpow_add, Units.val_mul]
      congr 1
      have e : ((q ^ a j : kˣ) : k) * ((q ^ (-a j) : kˣ) : k) = 1 := val_zpow_mul_neg q _
      linear_combination -(c * d * qInt q (b i) * ((q ^ (-a i) : kˣ) : k) *
        ((q ^ order a b : kˣ) : k)) * e

/-- The torus acts on a product through both factors. -/
theorem torus_product (q : kˣ) (μ : Fin N → ℤ) (x : Finset.finAntidiagonal N m →₀ k)
    (y : Finset.finAntidiagonal N n →₀ k) :
    torus q μ (product q x y) = product q (torus q μ x) (torus q μ y) := by
  refine toLaurent_injective ?_
  simp only [toLaurent_product, toLaurent_torus]
  generalize toLaurent x = x, toLaurent y = y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single b d =>
      simp only [laurentProduct_single, laurentTorus_single, Pi.add_apply, mul_add,
        Finset.sum_add_distrib, zpow_add, Units.val_mul]
      congr 1
      ring

end Published2.QuantumSymmetricPower
