import Canon.Lemmas.KhovanovRozansky.Saddle
import Canon.Lemmas.MatrixFactorization.MonicExclusion
import Canon.Lemmas.MatrixFactorization.QuotientMatrix

/-!
# The polynomials of the second Reidemeister move for two strands of opposite directions

The wiring of two strands of opposite directions that cross twice has the four ends `x₀, …, x₃`
and two inner variables.  After the exclusion of one inner variable its complex is written over
the four ends and one more variable `y`, the other inner variable with `x₂` subtracted, and its
Koszul rows are made of the polynomials of this file.  With `A = x₃ - x₀`, `d = x₀ - x₂`,
`e = A + x₂ - x₁` and `G(u) = π(u + A, u)`, so that `A G(u) = (u + A)ⁿ⁺¹ - uⁿ⁺¹`, they are

* `F0 = G(y + x₂) - G(x₀) = (y - d) f0` and `F2 = G(y + x₂) - G(x₂) = y f2`,
* `sg = G(x₀) - G(x₂) = F2 - F0` and `p = π(x₂ + A, x₁)`, for which `A sg + e p` is the potential
  `w = x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₀ⁿ⁺¹ - x₁ⁿ⁺¹` of the four ends.

They are polynomial expressions with integer coefficients in their arguments, so they are defined
for elements of any commutative ring and commute with ring homomorphisms; at homogeneous
polynomials of degree `2` they are homogeneous.

As a polynomial in `y` over the polynomial ring of the four ends, `f0` for the exponent
`n = k + 1` has degree `k` and leading coefficient `k + 2`.  Its monic form and the monic form of
`F0`, which is `y - d` times it, have homogeneous coefficients, and present `f0` and `F0` as
polynomials that are monic in the variable `y` outside the image of the inclusion of the four
ends, the form in which a variable is excluded through a monic row.

## Main definitions

* `KhovanovRozansky.BigonPoly.F0`, `F2`, `f0`, `f2`, `sg`, `p`: the polynomials, at elements
  `x₀, …, x₃`, `y` of a commutative ring.
* `KhovanovRozansky.Bigon.A`, `d`, `e`, `F0`, `F2`, `f0`, `f2`, `sg`, `p`, `w`: the polynomials at
  the variables of the polynomial ring in five variables, the last of which is `y`.
* `KhovanovRozansky.Bigon.f0Monic`, `F0Monic`: the monic forms of `f0` and `F0`, polynomials in
  one variable over the polynomial ring of the four ends; `f0Coeff`, `F0Coeff`: their
  coefficients below the leading one.

## Main results

* `KhovanovRozansky.Bigon.sub_mul_f0`, `mul_f2`, `F2_sub_F0`: the identities between the
  polynomials.
* `KhovanovRozansky.Bigon.potential_crossing_one`, `potential_crossing_two`: the potentials of
  the two crossings are `-A F0` and `A F2 + e p`.
* `KhovanovRozansky.Bigon.hasDegree_f0` and its companions: homogeneity.
* `KhovanovRozansky.Bigon.f0_eq_monicOutside`, `F0_eq_monicOutside`, `monicOutside_F0Coeff`,
  `f2_eq`: the monic forms; `hasDegree_f0Coeff`, `hasDegree_F0Coeff`: their coefficients are
  homogeneous.
* `KhovanovRozansky.Bigon.sg_eq_mul_coeff_zero`: `sg = (k + 2) (x₀ - x₂) g₀`, with `g₀` the
  constant coefficient of the monic form of `f0`.
* `MatrixFactorization.hasDegree_coeff_of_eval₂`: the coefficients of a homogeneous polynomial
  with respect to the powers of one variable are homogeneous.
-/

open MatrixFactorization

namespace MatrixFactorization

variable {ι κ : Type}

/-- In the split form, a variable outside the image of `f` is a variable. -/
theorem splitVariables_X_of_notMem (f : κ → ι) (hf : Function.Injective f) {i : ι}
    (hi : i ∉ Set.range f) :
    splitVariables f hf (MvPolynomial.X i) = MvPolynomial.X ⟨i, hi⟩ := by
  have hk : (complSumEquiv f hf).symm i = Sum.inl ⟨i, hi⟩ :=
    (complSumEquiv f hf).symm_apply_eq.mpr rfl
  simp [splitVariables, hk]

/-- The coefficients, with respect to the powers of a variable `x_{i₀}` outside the image of `f`,
of a homogeneous polynomial are homogeneous: if the value at `x_{i₀}` of a polynomial `P` in one
variable over the polynomial ring in the variables `κ` is homogeneous of degree `m`, then the
coefficient of the `j`-th power in `P` is homogeneous of degree `m - 2 j`. -/
theorem hasDegree_coeff_of_eval₂ {f : κ → ι} (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : i₀ ∉ Set.range f) (P : Polynomial (MvPolynomial κ ℚ)) {m : ℤ}
    (h : HasDegree (P.eval₂
      (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
      (MvPolynomial.X i₀)) m) (j : ℕ) :
    HasDegree (P.coeff j) (m - 2 * (j : ℤ)) := by
  classical
  have hsplit : splitVariables f hf (P.eval₂
      (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
      (MvPolynomial.X i₀)) = P.eval₂ MvPolynomial.C (MvPolynomial.X ⟨i₀, hi₀⟩) := by
    have h1 := Polynomial.hom_eval₂ P
      (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
      (splitVariables f hf).toAlgHom.toRingHom (MvPolynomial.X i₀)
    have h2 : ((splitVariables f hf).toAlgHom.toRingHom.comp
        (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom)
        = MvPolynomial.C :=
      RingHom.ext fun p => splitVariables_rename f hf p
    rw [h2] at h1
    rw [← splitVariables_X_of_notMem f hf hi₀]
    exact h1
  have hcoeff : MvPolynomial.coeff (Finsupp.single ⟨i₀, hi₀⟩ j)
      (P.eval₂ MvPolynomial.C (MvPolynomial.X (⟨i₀, hi₀⟩ : {i // i ∉ Set.range f})))
        = P.coeff j := by
    rw [Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro hs
      exact hb (Finsupp.single_injective _ hs)
    · intro hj
      have : P.coeff j = 0 := by
        by_contra hne
        exact hj (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hne)))
      simp [this]
  have key := HasDegree.coeff_splitVariables f hf h (Finsupp.single ⟨i₀, hi₀⟩ j)
  rw [hsplit, hcoeff, Finsupp.degree_single] at key
  exact key

/-- A monic polynomial of degree `d` in one variable is the polynomial `tᵈ + ∑ⱼ cⱼ tʲ` of its
coefficients `cⱼ`, `j < d`. -/
theorem companionPolynomial_coeff {P : Polynomial (MvPolynomial κ ℚ)} (hP : P.Monic) {d : ℕ}
    (hd : P.natDegree = d) : companionPolynomial (fun j : Fin d => P.coeff j) = P := by
  subst hd
  conv_rhs => rw [hP.as_sum]
  rw [companionPolynomial, Fin.sum_univ_eq_sum_range
    (fun j => Polynomial.C (P.coeff j) * Polynomial.X ^ j) P.natDegree]

end MatrixFactorization

namespace KhovanovRozansky

namespace BigonPoly

section Generic

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The polynomial `G(u) = π(u + a, u)`, the quotient of `(u + a)ⁿ⁺¹ - uⁿ⁺¹` by `a`. -/
def shiftArc (n : ℕ) (a u : R) : R :=
  arcPoly n (u + a) u

/-- The quotient of `G(u) - G(v)` by `u - v`, for `G(u) = π(u + a, u)`: the sum of the monomials
of degree `n - 1` in `u + a`, `u`, `v` and of those in `u + a`, `v + a`, `v`. -/
def shiftArcQuot (n : ℕ) (a u v : R) : R :=
  tripleGeomSum n (u + a) u v + tripleGeomSum n (u + a) (v + a) v

/-- `a G(u) = (u + a)ⁿ⁺¹ - uⁿ⁺¹`. -/
theorem mul_shiftArc (n : ℕ) (a u : R) :
    a * shiftArc n a u = (u + a) ^ (n + 1) - u ^ (n + 1) := by
  rw [shiftArc, ← arcPoly_mul_sub]
  ring

/-- `u - v` times the quotient is `G(u) - G(v)`. -/
theorem sub_mul_shiftArcQuot (n : ℕ) (a u v : R) :
    (u - v) * shiftArcQuot n a u v = shiftArc n a u - shiftArc n a v := by
  have h₁ := sub_mul_tripleGeomSum_right n (u + a) u v
  have h₂ := sub_mul_tripleGeomSum_left n (u + a) (v + a) v
  rw [shiftArcQuot, shiftArc, shiftArc, mul_add, h₁]
  linear_combination h₂

/-- A ring homomorphism carries the sum of the monomials of degree `n - 1` in three elements to
the sum for their images. -/
theorem map_tripleGeomSum (φ : R →+* R') (n : ℕ) (x y z : R) :
    φ (tripleGeomSum n x y z) = tripleGeomSum n (φ x) (φ y) (φ z) := by
  simp only [tripleGeomSum, map_sum, map_mul, map_pow]

/-- A ring homomorphism carries `G(u)` to `G` at the images. -/
theorem map_shiftArc (φ : R →+* R') (n : ℕ) (a u : R) :
    φ (shiftArc n a u) = shiftArc n (φ a) (φ u) := by
  rw [shiftArc, shiftArc, map_arcPoly, map_add]

/-- A ring homomorphism carries the quotient of `G(u) - G(v)` by `u - v` to the quotient at the
images. -/
theorem map_shiftArcQuot (φ : R →+* R') (n : ℕ) (a u v : R) :
    φ (shiftArcQuot n a u v) = shiftArcQuot n (φ a) (φ u) (φ v) := by
  simp only [shiftArcQuot, map_add, map_tripleGeomSum]

/-- The polynomial `F0 = G(y + x₂) - G(x₀)`, with `a = x₃ - x₀`. -/
def F0 (n : ℕ) (x₀ x₂ x₃ y : R) : R :=
  shiftArc n (x₃ - x₀) (y + x₂) - shiftArc n (x₃ - x₀) x₀

/-- The polynomial `F2 = G(y + x₂) - G(x₂)`, with `a = x₃ - x₀`. -/
def F2 (n : ℕ) (x₀ x₂ x₃ y : R) : R :=
  shiftArc n (x₃ - x₀) (y + x₂) - shiftArc n (x₃ - x₀) x₂

/-- The quotient `f0` of `F0` by `y - (x₀ - x₂)`. -/
def f0 (n : ℕ) (x₀ x₂ x₃ y : R) : R :=
  shiftArcQuot n (x₃ - x₀) (y + x₂) x₀

/-- The quotient `f2` of `F2` by `y`. -/
def f2 (n : ℕ) (x₀ x₂ x₃ y : R) : R :=
  shiftArcQuot n (x₃ - x₀) (y + x₂) x₂

/-- The polynomial `sg = G(x₀) - G(x₂)`, with `a = x₃ - x₀`. -/
def sg (n : ℕ) (x₀ x₂ x₃ : R) : R :=
  shiftArc n (x₃ - x₀) x₀ - shiftArc n (x₃ - x₀) x₂

/-- The polynomial `p = π(x₂ + x₃ - x₀, x₁)`, the quotient of `(x₂ + x₃ - x₀)ⁿ⁺¹ - x₁ⁿ⁺¹` by
`e = x₃ - x₀ + x₂ - x₁`. -/
def p (n : ℕ) (x₀ x₁ x₂ x₃ : R) : R :=
  arcPoly n (x₂ + (x₃ - x₀)) x₁

variable (n : ℕ) (x₀ x₁ x₂ x₃ y : R)

/-! ### Identities -/

/-- `(y - δ) f0 = F0`, with `δ = x₀ - x₂`. -/
theorem sub_mul_f0 : (y - (x₀ - x₂)) * f0 n x₀ x₂ x₃ y = F0 n x₀ x₂ x₃ y := by
  rw [f0, F0, ← sub_mul_shiftArcQuot]
  ring

/-- `y f2 = F2`. -/
theorem mul_f2 : y * f2 n x₀ x₂ x₃ y = F2 n x₀ x₂ x₃ y := by
  rw [f2, F2, ← sub_mul_shiftArcQuot]
  ring

/-- `F2 - F0 = sg`. -/
theorem F2_sub_F0 : F2 n x₀ x₂ x₃ y - F0 n x₀ x₂ x₃ y = sg n x₀ x₂ x₃ := by
  rw [F2, F0, sg]
  ring

/-- `e p = (x₂ + x₃ - x₀)ⁿ⁺¹ - x₁ⁿ⁺¹`, with `e = x₃ - x₀ + x₂ - x₁`. -/
theorem mul_p :
    (x₃ - x₀ + (x₂ - x₁)) * p n x₀ x₁ x₂ x₃ = (x₂ + (x₃ - x₀)) ^ (n + 1) - x₁ ^ (n + 1) := by
  rw [p, ← arcPoly_mul_sub]
  ring

/-- `a sg = x₃ⁿ⁺¹ - x₀ⁿ⁺¹ - (x₂ + x₃ - x₀)ⁿ⁺¹ + x₂ⁿ⁺¹`, with `a = x₃ - x₀`. -/
theorem mul_sg :
    (x₃ - x₀) * sg n x₀ x₂ x₃
      = x₃ ^ (n + 1) - x₀ ^ (n + 1) - (x₂ + (x₃ - x₀)) ^ (n + 1) + x₂ ^ (n + 1) := by
  rw [sg, mul_sub, mul_shiftArc, mul_shiftArc]
  ring

/-- `a sg + e p` is the potential `x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₀ⁿ⁺¹ - x₁ⁿ⁺¹` of the four ends. -/
theorem mul_sg_add_mul_p :
    (x₃ - x₀) * sg n x₀ x₂ x₃ + (x₃ - x₀ + (x₂ - x₁)) * p n x₀ x₁ x₂ x₃
      = x₂ ^ (n + 1) + x₃ ^ (n + 1) - x₀ ^ (n + 1) - x₁ ^ (n + 1) := by
  rw [mul_sg, mul_p]
  ring

/-- The potential of the first crossing, whose ends carry `x₄ = y + x₂`, `x₃`, `x₀` and
`x₅ = x₄ + a`, is `-a F0`. -/
theorem potential_crossing_one :
    (y + x₂) ^ (n + 1) + x₃ ^ (n + 1) - x₀ ^ (n + 1) - (y + x₂ + (x₃ - x₀)) ^ (n + 1)
      = -((x₃ - x₀) * F0 n x₀ x₂ x₃ y) := by
  rw [F0, mul_sub, mul_shiftArc, mul_shiftArc]
  ring

/-- The potential of the second crossing, whose ends carry `x₅ = x₄ + a`, `x₂`, `x₁` and
`x₄ = y + x₂`, is `a F2 + e p`. -/
theorem potential_crossing_two :
    (y + x₂ + (x₃ - x₀)) ^ (n + 1) + x₂ ^ (n + 1) - x₁ ^ (n + 1) - (y + x₂) ^ (n + 1)
      = (x₃ - x₀) * F2 n x₀ x₂ x₃ y + (x₃ - x₀ + (x₂ - x₁)) * p n x₀ x₁ x₂ x₃ := by
  rw [mul_p, F2, mul_sub, mul_shiftArc, mul_shiftArc]
  ring

/-! ### The exponents `n = 0` and `n = 1` -/

/-! ### Ring homomorphisms -/

variable (φ : R →+* R')

theorem map_F0 : φ (F0 n x₀ x₂ x₃ y) = F0 n (φ x₀) (φ x₂) (φ x₃) (φ y) := by
  simp only [F0, map_sub, map_add, map_shiftArc]

theorem map_f0 : φ (f0 n x₀ x₂ x₃ y) = f0 n (φ x₀) (φ x₂) (φ x₃) (φ y) := by
  simp only [f0, map_sub, map_add, map_shiftArcQuot]

theorem map_f2 : φ (f2 n x₀ x₂ x₃ y) = f2 n (φ x₀) (φ x₂) (φ x₃) (φ y) := by
  simp only [f2, map_sub, map_add, map_shiftArcQuot]

theorem map_sg : φ (sg n x₀ x₂ x₃) = sg n (φ x₀) (φ x₂) (φ x₃) := by
  simp only [sg, map_sub, map_shiftArc]

theorem map_p : φ (p n x₀ x₁ x₂ x₃) = p n (φ x₀) (φ x₁) (φ x₂) (φ x₃) := by
  simp only [p, map_arcPoly, map_sub, map_add]

end Generic

/-! ### Homogeneity -/

section Degree

variable {ι : Type} (n : ℕ) {a u v x₀ x₁ x₂ x₃ y : MvPolynomial ι ℚ}

/-- `G(u)` is homogeneous of degree `2 n` when `a` and `u` are homogeneous of degree `2`. -/
theorem hasDegree_shiftArc (ha : HasDegree a 2) (hu : HasDegree u 2) :
    HasDegree (shiftArc n a u) (2 * n) :=
  hasDegree_arcPoly n (hu.add ha) hu

/-- The quotient of `G(u) - G(v)` by `u - v` is homogeneous of degree `2 n - 2` when `a`, `u`,
`v` are homogeneous of degree `2`. -/
theorem hasDegree_shiftArcQuot (ha : HasDegree a 2) (hu : HasDegree u 2) (hv : HasDegree v 2) :
    HasDegree (shiftArcQuot n a u v) (2 * n - 2) :=
  (hasDegree_tripleGeomSum n (hu.add ha) hu hv).add
    (hasDegree_tripleGeomSum n (hu.add ha) (hv.add ha) hv)

variable (h₀ : HasDegree x₀ 2) (h₁ : HasDegree x₁ 2) (h₂ : HasDegree x₂ 2) (h₃ : HasDegree x₃ 2)
  (hy : HasDegree y 2)

include h₀ h₂ h₃ in
include h₀ h₁ h₂ h₃ in
/-- `p` is homogeneous of degree `2 n`. -/
theorem hasDegree_p : HasDegree (p n x₀ x₁ x₂ x₃) (2 * n) :=
  hasDegree_arcPoly n (h₂.add (h₃.sub h₀)) h₁

include h₀ h₂ h₃ hy

/-- `F0` is homogeneous of degree `2 n`. -/
theorem hasDegree_F0 : HasDegree (F0 n x₀ x₂ x₃ y) (2 * n) :=
  (hasDegree_shiftArc n (h₃.sub h₀) (hy.add h₂)).sub (hasDegree_shiftArc n (h₃.sub h₀) h₀)

/-- `f0` is homogeneous of degree `2 n - 2`. -/
theorem hasDegree_f0 : HasDegree (f0 n x₀ x₂ x₃ y) (2 * n - 2) :=
  hasDegree_shiftArcQuot n (h₃.sub h₀) (hy.add h₂) h₀

/-- `f2` is homogeneous of degree `2 n - 2`. -/
theorem hasDegree_f2 : HasDegree (f2 n x₀ x₂ x₃ y) (2 * n - 2) :=
  hasDegree_shiftArcQuot n (h₃.sub h₀) (hy.add h₂) h₂

end Degree

/-! ### The quotient `f0` as a polynomial in `y` -/

section PolyY

variable {S R' : Type*} [CommRing S] [CommRing R']

/-- A product of a power of `y + b` and a power of `y + c` is monic, as a polynomial in `y`. -/
theorem monic_X_add_C_pow_mul (b c : S) (k l : ℕ) :
    ((Polynomial.X + Polynomial.C b) ^ k * (Polynomial.X + Polynomial.C c) ^ l).Monic :=
  ((Polynomial.monic_X_add_C b).pow k).mul ((Polynomial.monic_X_add_C c).pow l)

/-- A product of a power of `y + b` and a power of `y + c` has, as a polynomial in `y`, the sum
of the exponents as its degree. -/
theorem natDegree_X_add_C_pow_mul [Nontrivial S] (b c : S) (k l : ℕ) :
    ((Polynomial.X + Polynomial.C b) ^ k * (Polynomial.X + Polynomial.C c) ^ l).natDegree
      = k + l := by
  rw [Polynomial.Monic.natDegree_mul ((Polynomial.monic_X_add_C b).pow k)
      ((Polynomial.monic_X_add_C c).pow l),
    Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C b),
    Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C c),
    Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C, mul_one, mul_one]

/-- `G(y + c)` is the sum of the products `(y + c + a)ᵏ (y + c)ⁿ⁻ᵏ`. -/
theorem shiftArc_X_add_C (n : ℕ) (a c : S) :
    shiftArc n (Polynomial.C a) (Polynomial.X + Polynomial.C c)
      = ∑ k ∈ Finset.range (n + 1),
          (Polynomial.X + Polynomial.C (c + a)) ^ k
            * (Polynomial.X + Polynomial.C c) ^ (n - k) := by
  rw [shiftArc, arcPoly, add_assoc, ← Polynomial.C_add]

/-- As a polynomial in `y`, the coefficient of `yⁿ` in `G(y + c)` is `n + 1`. -/
theorem coeff_shiftArc_X_add_C (n : ℕ) (a c : S) :
    (shiftArc n (Polynomial.C a) (Polynomial.X + Polynomial.C c)).coeff n = (n : S) + 1 := by
  nontriviality S
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((Polynomial.X + Polynomial.C (c + a)) ^ k
        * (Polynomial.X + Polynomial.C c) ^ (n - k) : Polynomial S).coeff n = 1 := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := (monic_X_add_C_pow_mul (c + a) c k (n - k)).coeff_natDegree
    rwa [natDegree_X_add_C_pow_mul, Nat.add_sub_cancel' hk'] at h
  rw [shiftArc_X_add_C, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm]
  simp

/-- As a polynomial in `y`, `G(y + c)` has degree at most `n`. -/
theorem natDegree_shiftArc_X_add_C_le (n : ℕ) (a c : S) :
    (shiftArc n (Polynomial.C a) (Polynomial.X + Polynomial.C c)).natDegree ≤ n := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Polynomial.natDegree_of_subsingleton]
    exact Nat.zero_le n
  rw [shiftArc_X_add_C]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [natDegree_X_add_C_pow_mul, Nat.add_sub_cancel' hk']

/-- The polynomial `F0` as a polynomial in `y` over a ring that contains `x₀`, `x₂`, `x₃`. -/
noncomputable def F0Poly (n : ℕ) (x₀ x₂ x₃ : S) : Polynomial S :=
  F0 n (Polynomial.C x₀) (Polynomial.C x₂) (Polynomial.C x₃) Polynomial.X

/-- The polynomial `f0` as a polynomial in `y` over a ring that contains `x₀`, `x₂`, `x₃`. -/
noncomputable def f0Poly (n : ℕ) (x₀ x₂ x₃ : S) : Polynomial S :=
  f0 n (Polynomial.C x₀) (Polynomial.C x₂) (Polynomial.C x₃) Polynomial.X

variable (n : ℕ) (x₀ x₂ x₃ : S)

/-- The value of `F0`, as a polynomial in `y`, at an element of a ring. -/
theorem eval₂_F0Poly (φ : S →+* R') (y : R') :
    (F0Poly n x₀ x₂ x₃).eval₂ φ y = F0 n (φ x₀) (φ x₂) (φ x₃) y := by
  have h := map_F0 n (Polynomial.C x₀) (Polynomial.C x₂) (Polynomial.C x₃) Polynomial.X
    (Polynomial.eval₂RingHom φ y)
  simpa [F0Poly] using h

/-- The value of `f0`, as a polynomial in `y`, at an element of a ring. -/
theorem eval₂_f0Poly (φ : S →+* R') (y : R') :
    (f0Poly n x₀ x₂ x₃).eval₂ φ y = f0 n (φ x₀) (φ x₂) (φ x₃) y := by
  have h := map_f0 n (Polynomial.C x₀) (Polynomial.C x₂) (Polynomial.C x₃) Polynomial.X
    (Polynomial.eval₂RingHom φ y)
  simpa [f0Poly] using h

/-- `(y - (x₀ - x₂)) f0 = F0`, as polynomials in `y`. -/
theorem sub_mul_f0Poly :
    (Polynomial.X - Polynomial.C (x₀ - x₂)) * f0Poly n x₀ x₂ x₃ = F0Poly n x₀ x₂ x₃ := by
  rw [f0Poly, F0Poly, ← sub_mul_f0, Polynomial.C_sub]

/-- The coefficient of `yⁿ` in `F0`, for `n ≠ 0`, is `n + 1`. -/
theorem coeff_F0Poly (hn : n ≠ 0) : (F0Poly n x₀ x₂ x₃).coeff n = (n : S) + 1 := by
  have h : shiftArc n (Polynomial.C x₃ - Polynomial.C x₀) (Polynomial.C x₀)
      = Polynomial.C (shiftArc n (x₃ - x₀) x₀) := by
    rw [← Polynomial.C_sub]
    exact (map_shiftArc Polynomial.C n (x₃ - x₀) x₀).symm
  rw [F0Poly, F0, h, ← Polynomial.C_sub, Polynomial.coeff_sub, coeff_shiftArc_X_add_C,
    Polynomial.coeff_C, if_neg hn, sub_zero]

/-- As a polynomial in `y`, `F0` has degree at most `n`. -/
theorem natDegree_F0Poly_le : (F0Poly n x₀ x₂ x₃).natDegree ≤ n := by
  have h : shiftArc n (Polynomial.C x₃ - Polynomial.C x₀) (Polynomial.C x₀)
      = Polynomial.C (shiftArc n (x₃ - x₀) x₀) := by
    rw [← Polynomial.C_sub]
    exact (map_shiftArc Polynomial.C n (x₃ - x₀) x₀).symm
  rw [F0Poly, F0, h, ← Polynomial.C_sub]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le
    (natDegree_shiftArc_X_add_C_le n (x₃ - x₀) x₂) ?_)
  rw [Polynomial.natDegree_C]
  exact Nat.zero_le n

/-- The polynomial `f2` as a polynomial in `y` over a ring that contains `x₀`, `x₂`, `x₃`. -/
noncomputable def f2Poly (n : ℕ) (x₀ x₂ x₃ : S) : Polynomial S :=
  f2 n (Polynomial.C x₀) (Polynomial.C x₂) (Polynomial.C x₃) Polynomial.X

/-- The value of `f2`, as a polynomial in `y`, at an element of a ring. -/
theorem eval₂_f2Poly {R' : Type*} [CommRing R'] (φ : S →+* R') (y : R') :
    (f2Poly n x₀ x₂ x₃).eval₂ φ y = f2 n (φ x₀) (φ x₂) (φ x₃) y := by
  have h := map_f2 n (Polynomial.C x₀) (Polynomial.C x₂) (Polynomial.C x₃) Polynomial.X
    (Polynomial.eval₂RingHom φ y)
  simpa [f2Poly] using h

/-- As polynomials in `y`, `F0 = y f2 - σ`. -/
theorem F0Poly_eq : F0Poly n x₀ x₂ x₃ = f2Poly n x₀ x₂ x₃ * Polynomial.X
    + Polynomial.C (-sg n x₀ x₂ x₃) := by
  have h1 := mul_f2 n (Polynomial.C x₀) (Polynomial.C x₂) (Polynomial.C x₃) Polynomial.X
  have h2 := F2_sub_F0 n (Polynomial.C x₀) (Polynomial.C x₂) (Polynomial.C x₃) Polynomial.X
  have h3 := map_sg n x₀ x₂ x₃ (Polynomial.C : S →+* Polynomial S)
  rw [F0Poly, f2Poly, Polynomial.C_neg, h3]
  linear_combination -h2 - h1

/-- As a polynomial in `y`, `f2` is `F0` with its constant term removed, divided by `y`. -/
theorem divX_F0Poly : (F0Poly n x₀ x₂ x₃).divX = f2Poly n x₀ x₂ x₃ := by
  ext m
  rw [Polynomial.coeff_divX, F0Poly_eq, Polynomial.coeff_add, Polynomial.coeff_mul_X,
    Polynomial.coeff_C_succ, add_zero]

/-- The constant term of `F0`, as a polynomial in `y`, is `-σ`. -/
theorem coeff_zero_F0Poly : (F0Poly n x₀ x₂ x₃).coeff 0 = -sg n x₀ x₂ x₃ := by
  rw [F0Poly_eq, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_zero,
    zero_add]

variable [CharZero S]

/-- As a polynomial in `y`, `F0` has degree `n`, for `n ≠ 0`. -/
theorem natDegree_F0Poly (hn : n ≠ 0) : (F0Poly n x₀ x₂ x₃).natDegree = n := by
  refine le_antisymm (natDegree_F0Poly_le n x₀ x₂ x₃) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_F0Poly n x₀ x₂ x₃ hn]
  exact Nat.cast_add_one_ne_zero n

/-- As a polynomial in `y`, `F0` has the leading coefficient `n + 1`, for `n ≠ 0`. -/
theorem leadingCoeff_F0Poly (hn : n ≠ 0) : (F0Poly n x₀ x₂ x₃).leadingCoeff = (n : S) + 1 := by
  rw [Polynomial.leadingCoeff, natDegree_F0Poly n x₀ x₂ x₃ hn, coeff_F0Poly n x₀ x₂ x₃ hn]

/-- As a polynomial in `y`, `f0` for the exponent `k + 1` is not zero. -/
theorem f0Poly_ne_zero (k : ℕ) : f0Poly (k + 1) x₀ x₂ x₃ ≠ 0 := by
  intro h
  have h1 := coeff_F0Poly (k + 1) x₀ x₂ x₃ (Nat.succ_ne_zero k)
  rw [← sub_mul_f0Poly, h, mul_zero, Polynomial.coeff_zero] at h1
  exact Nat.cast_add_one_ne_zero (k + 1) h1.symm

/-- As a polynomial in `y`, `f0` for the exponent `k + 1` has degree `k`. -/
theorem natDegree_f0Poly (k : ℕ) : (f0Poly (k + 1) x₀ x₂ x₃).natDegree = k := by
  have h := natDegree_F0Poly (k + 1) x₀ x₂ x₃ (Nat.succ_ne_zero k)
  rw [← sub_mul_f0Poly, Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_sub_C _)
    (f0Poly_ne_zero x₀ x₂ x₃ k), Polynomial.natDegree_X_sub_C] at h
  omega

/-- As a polynomial in `y`, `f0` for the exponent `k + 1` has the leading coefficient `k + 2`. -/
theorem leadingCoeff_f0Poly (k : ℕ) :
    (f0Poly (k + 1) x₀ x₂ x₃).leadingCoeff = (k : S) + 2 := by
  have h := leadingCoeff_F0Poly (k + 1) x₀ x₂ x₃ (Nat.succ_ne_zero k)
  rw [← sub_mul_f0Poly, Polynomial.leadingCoeff_monic_mul (Polynomial.monic_X_sub_C _)] at h
  rw [h]
  push_cast
  ring

end PolyY

end BigonPoly

/-! ### The polynomials of the wiring

The polynomials at the variables of the wiring after the exclusion of one inner variable: the
four ends `x₀, …, x₃` and `y = x₄`, in the polynomial ring in five variables. -/

namespace Bigon

open MvPolynomial

/-- The difference `A = x₃ - x₀` of the variables at the two right ends. -/
noncomputable def A : MvPolynomial (Fin 5) ℚ := X 3 - X 0

/-- The difference `d = x₀ - x₂` of the variables at the two left ends. -/
noncomputable def d : MvPolynomial (Fin 5) ℚ := X 0 - X 2

/-- The linear form `e = x₃ - x₀ + x₂ - x₁`. -/
noncomputable def e : MvPolynomial (Fin 5) ℚ := A + (X 2 - X 1)

/-- The polynomial `F0 = G(y + x₂) - G(x₀)`, where `G(u) = π(u + A, u)`. -/
noncomputable def F0 (n : ℕ) : MvPolynomial (Fin 5) ℚ := BigonPoly.F0 n (X 0) (X 2) (X 3) (X 4)

/-- The polynomial `F2 = G(y + x₂) - G(x₂)`, where `G(u) = π(u + A, u)`. -/
noncomputable def F2 (n : ℕ) : MvPolynomial (Fin 5) ℚ := BigonPoly.F2 n (X 0) (X 2) (X 3) (X 4)

/-- The quotient `f0` of `F0` by `y - d`. -/
noncomputable def f0 (n : ℕ) : MvPolynomial (Fin 5) ℚ := BigonPoly.f0 n (X 0) (X 2) (X 3) (X 4)

/-- The quotient `f2` of `F2` by `y`. -/
noncomputable def f2 (n : ℕ) : MvPolynomial (Fin 5) ℚ := BigonPoly.f2 n (X 0) (X 2) (X 3) (X 4)

/-- The polynomial `sg = G(x₀) - G(x₂)`, where `G(u) = π(u + A, u)`. -/
noncomputable def sg (n : ℕ) : MvPolynomial (Fin 5) ℚ := BigonPoly.sg n (X 0) (X 2) (X 3)

/-- The polynomial `p = π(x₂ + A, x₁)`, the quotient of `(x₂ + A)ⁿ⁺¹ - x₁ⁿ⁺¹` by `e`. -/
noncomputable def p (n : ℕ) : MvPolynomial (Fin 5) ℚ := BigonPoly.p n (X 0) (X 1) (X 2) (X 3)

/-- The potential `w = x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₀ⁿ⁺¹ - x₁ⁿ⁺¹` of the four ends. -/
noncomputable def w (n : ℕ) : MvPolynomial (Fin 5) ℚ :=
  X 2 ^ (n + 1) + X 3 ^ (n + 1) - X 0 ^ (n + 1) - X 1 ^ (n + 1)

variable (n : ℕ)

/-- `(y - d) f0 = F0`. -/
theorem sub_mul_f0 : (X 4 - d) * f0 n = F0 n :=
  BigonPoly.sub_mul_f0 n _ _ _ _

/-- `y f2 = F2`. -/
theorem mul_f2 : X 4 * f2 n = F2 n :=
  BigonPoly.mul_f2 n _ _ _ _

/-- `F2 - F0 = sg`. -/
theorem F2_sub_F0 : F2 n - F0 n = sg n :=
  BigonPoly.F2_sub_F0 n _ _ _ _

/-- The potential of the first crossing, whose ends carry `x₄ = y + x₂`, `x₃`, `x₀` and
`x₅ = x₄ + A`, is `-A F0`. -/
theorem potential_crossing_one :
    (X 4 + X 2) ^ (n + 1) + X 3 ^ (n + 1) - X 0 ^ (n + 1) - (X 4 + X 2 + A) ^ (n + 1)
      = -(A * F0 n) :=
  BigonPoly.potential_crossing_one n _ _ _ _

/-- The potential of the second crossing, whose ends carry `x₅ = x₄ + A`, `x₂`, `x₁` and
`x₄ = y + x₂`, is `A F2 + e p`. -/
theorem potential_crossing_two :
    (X 4 + X 2 + A) ^ (n + 1) + X 2 ^ (n + 1) - X 1 ^ (n + 1) - (X 4 + X 2) ^ (n + 1)
      = A * F2 n + e * p n :=
  BigonPoly.potential_crossing_two n _ _ _ _ _

/-- The potentials of the two crossings add up to the potential of the four ends:
`-A F0 + (A F2 + e p) = w`. -/
theorem potential_eq : -(A * F0 n) + (A * F2 n + e * p n) = w n := by
  rw [← potential_crossing_one, ← potential_crossing_two, w]
  ring

theorem hasDegree_A : HasDegree A 2 :=
  (HasDegree.X 3).sub (HasDegree.X 0)

theorem hasDegree_d : HasDegree d 2 :=
  (HasDegree.X 0).sub (HasDegree.X 2)

theorem hasDegree_e : HasDegree e 2 :=
  hasDegree_A.add ((HasDegree.X 2).sub (HasDegree.X 1))

theorem hasDegree_F0 : HasDegree (F0 n) (2 * n) :=
  BigonPoly.hasDegree_F0 n (HasDegree.X 0) (HasDegree.X 2) (HasDegree.X 3) (HasDegree.X 4)

theorem hasDegree_f0 : HasDegree (f0 n) (2 * n - 2) :=
  BigonPoly.hasDegree_f0 n (HasDegree.X 0) (HasDegree.X 2) (HasDegree.X 3) (HasDegree.X 4)

theorem hasDegree_f2 : HasDegree (f2 n) (2 * n - 2) :=
  BigonPoly.hasDegree_f2 n (HasDegree.X 0) (HasDegree.X 2) (HasDegree.X 3) (HasDegree.X 4)

theorem hasDegree_p : HasDegree (p n) (2 * n) :=
  BigonPoly.hasDegree_p n (HasDegree.X 0) (HasDegree.X 1) (HasDegree.X 2) (HasDegree.X 3)

/-! ### The monic forms of `f0` and `F0` as polynomials in `y` -/

/-- The monic form of `f0` for the exponent `n = k + 1`, as a polynomial in `y` over the
polynomial ring of the four ends: `f0` divided by its leading coefficient `k + 2`.  It has degree
`k`. -/
noncomputable def f0Monic (k : ℕ) : Polynomial (MvPolynomial (Fin 4) ℚ) :=
  Polynomial.C (C ((k : ℚ) + 2)⁻¹) * BigonPoly.f0Poly (k + 1) (X 0) (X 2) (X 3)

/-- The monic form of `F0` for the exponent `n = k + 1`, as a polynomial in `y` over the
polynomial ring of the four ends: the monic form of `f0` times `y - (x₀ - x₂)`.  It has degree
`k + 1`. -/
noncomputable def F0Monic (k : ℕ) : Polynomial (MvPolynomial (Fin 4) ℚ) :=
  (Polynomial.X - Polynomial.C (X 0 - X 2)) * f0Monic k

/-- The coefficients of the powers `yʲ`, `j < k`, in the monic form of `f0`. -/
noncomputable def f0Coeff (k : ℕ) : Fin k → MvPolynomial (Fin 4) ℚ :=
  fun j => (f0Monic k).coeff j

/-- The coefficients of the powers `yʲ`, `j ≤ k`, in the monic form of `F0`. -/
noncomputable def F0Coeff (k : ℕ) : Fin (k + 1) → MvPolynomial (Fin 4) ℚ :=
  fun j => (F0Monic k).coeff j

variable (k : ℕ)

theorem natCast_add_two_ne_zero : ((k : ℚ) + 2) ≠ 0 := by positivity

theorem natCast_add_two_eq_C :
    ((k : MvPolynomial (Fin 4) ℚ) + 2) = C ((k : ℚ) + 2) := by
  rw [C_add, map_natCast, map_ofNat]

/-- The monic form of `f0` is monic. -/
theorem monic_f0Monic : (f0Monic k).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [BigonPoly.leadingCoeff_f0Poly]
  rw [natCast_add_two_eq_C, ← C_mul, inv_mul_cancel₀ (natCast_add_two_ne_zero k), C_1]

/-- The monic form of `f0` for the exponent `k + 1` has degree `k`. -/
theorem natDegree_f0Monic : (f0Monic k).natDegree = k := by
  rw [f0Monic, Polynomial.natDegree_C_mul_of_mul_ne_zero, BigonPoly.natDegree_f0Poly]
  rw [BigonPoly.leadingCoeff_f0Poly]
  rw [natCast_add_two_eq_C, ← C_mul, inv_mul_cancel₀ (natCast_add_two_ne_zero k), C_1]
  exact one_ne_zero

/-- The monic form of `F0` is monic. -/
theorem monic_F0Monic : (F0Monic k).Monic :=
  (Polynomial.monic_X_sub_C _).mul (monic_f0Monic k)

/-- The monic form of `F0` for the exponent `k + 1` has degree `k + 1`. -/
theorem natDegree_F0Monic : (F0Monic k).natDegree = k + 1 := by
  rw [F0Monic, Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C _) (monic_f0Monic k),
    Polynomial.natDegree_X_sub_C, natDegree_f0Monic, add_comm]

/-- `f0` is `k + 2` times its monic form. -/
theorem C_mul_f0Monic :
    Polynomial.C (C ((k : ℚ) + 2)) * f0Monic k = BigonPoly.f0Poly (k + 1) (X 0) (X 2) (X 3) := by
  rw [f0Monic, ← mul_assoc, ← Polynomial.C_mul, ← C_mul,
    mul_inv_cancel₀ (natCast_add_two_ne_zero k), C_1, Polynomial.C_1, one_mul]

/-- `F0` is `k + 2` times its monic form. -/
theorem C_mul_F0Monic :
    Polynomial.C (C ((k : ℚ) + 2)) * F0Monic k = BigonPoly.F0Poly (k + 1) (X 0) (X 2) (X 3) := by
  rw [F0Monic, mul_left_comm, C_mul_f0Monic, BigonPoly.sub_mul_f0Poly]

/-- The monic form of `f0` is the polynomial `yᵏ + ∑ⱼ cⱼ yʲ` of its coefficients. -/
theorem companionPolynomial_f0Coeff : companionPolynomial (f0Coeff k) = f0Monic k :=
  companionPolynomial_coeff (monic_f0Monic k) (natDegree_f0Monic k)

/-- The monic form of `F0` is the polynomial `yᵏ⁺¹ + ∑ⱼ cⱼ yʲ` of its coefficients. -/
theorem companionPolynomial_F0Coeff : companionPolynomial (F0Coeff k) = F0Monic k :=
  companionPolynomial_coeff (monic_F0Monic k) (natDegree_F0Monic k)

/-- The monic form of `F0` is the monic form of `f0` times `y - (x₀ - x₂)`. -/
theorem companionPolynomial_F0Coeff_eq_mul :
    companionPolynomial (F0Coeff k)
      = (Polynomial.X - Polynomial.C (X 0 - X 2)) * companionPolynomial (f0Coeff k) := by
  rw [companionPolynomial_F0Coeff, companionPolynomial_f0Coeff, F0Monic]

/-- The variable `y = x₄` is the only one that is not an end. -/
theorem notMem_range_castSucc_iff (i : Fin 5) :
    i ∉ Set.range (Fin.castSucc : Fin 4 → Fin 5) ↔ i = 4 := by
  rw [Set.mem_range, Fin.exists_castSucc_eq, not_not]
  rfl

/-- The polynomials of the four ends, as polynomials in the five variables. -/
theorem ends_X (i : Fin 4) :
    (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom (X i)
      = X i.castSucc :=
  rename_X _ _

/-- `σ` of the four ends, as a polynomial in the five variables. -/
theorem rename_sg (n : ℕ) :
    rename Fin.castSucc (BigonPoly.sg n (X 0) (X 2) (X 3) : MvPolynomial (Fin 4) ℚ) = sg n := by
  have h := BigonPoly.map_sg n (X 0) (X 2) (X 3)
    (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
  rw [ends_X, ends_X, ends_X] at h
  exact h

/-- `p` of the four ends, as a polynomial in the five variables. -/
theorem rename_p (n : ℕ) :
    rename Fin.castSucc (BigonPoly.p n (X 0) (X 1) (X 2) (X 3) : MvPolynomial (Fin 4) ℚ)
      = p n := by
  have h := BigonPoly.map_p n (X 0) (X 1) (X 2) (X 3)
    (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
  rw [ends_X, ends_X, ends_X, ends_X] at h
  exact h

/-- The value at `y = x₄` of `f0`, as a polynomial in `y` over the ring of the four ends. -/
theorem eval₂_f0Poly (n : ℕ) :
    (BigonPoly.f0Poly n (X 0) (X 2) (X 3)).eval₂
        (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
        (X 4) = f0 n := by
  rw [BigonPoly.eval₂_f0Poly, ends_X, ends_X, ends_X]
  rfl

/-- The value at `y = x₄` of `F0`, as a polynomial in `y` over the ring of the four ends. -/
theorem eval₂_F0Poly (n : ℕ) :
    (BigonPoly.F0Poly n (X 0) (X 2) (X 3)).eval₂
        (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
        (X 4) = F0 n := by
  rw [BigonPoly.eval₂_F0Poly, ends_X, ends_X, ends_X]
  rfl

/-- The value at `y = x₄` of `f2`, as a polynomial in `y` over the ring of the four ends. -/
theorem eval₂_f2Poly (n : ℕ) :
    (BigonPoly.f2Poly n (X 0) (X 2) (X 3)).eval₂
        (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
        (X 4) = f2 n := by
  rw [BigonPoly.eval₂_f2Poly, ends_X, ends_X, ends_X]
  rfl

/-- `f0` is `k + 2` times the value of its monic form at `y = x₄`. -/
theorem f0_eq_C_mul_eval₂ :
    f0 (k + 1) = C ((k : ℚ) + 2) * (f0Monic k).eval₂
      (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
      (X 4) := by
  rw [← eval₂_f0Poly, ← C_mul_f0Monic, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  congr 1
  exact rename_C _ _

/-- `F0` is `k + 2` times the value of its monic form at `y = x₄`. -/
theorem F0_eq_C_mul_eval₂ :
    F0 (k + 1) = C ((k : ℚ) + 2) * (F0Monic k).eval₂
      (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
      (X 4) := by
  rw [← eval₂_F0Poly, ← C_mul_F0Monic, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  congr 1
  exact rename_C _ _

/-- `f0`, for the exponent `k + 1`, is `k + 2` times a polynomial that is monic of degree `k` in
`y = x₄`, with coefficients in the four ends. -/
theorem f0_eq_monicOutside :
    f0 (k + 1) = C ((k : ℚ) + 2) * monicOutside Fin.castSucc 4 (f0Coeff k) := by
  rw [f0_eq_C_mul_eval₂, ← companionPolynomial_f0Coeff, eval₂_companionPolynomial_rename]

/-- `F0`, for the exponent `k + 1`, is `k + 2` times a polynomial that is monic of degree `k + 1`
in `y = x₄`, with coefficients in the four ends. -/
theorem F0_eq_monicOutside :
    F0 (k + 1) = C ((k : ℚ) + 2) * monicOutside Fin.castSucc 4 (F0Coeff k) := by
  rw [F0_eq_C_mul_eval₂, ← companionPolynomial_F0Coeff, eval₂_companionPolynomial_rename]

/-- The monic form of `F0` is `y - d` times the monic form of `f0`. -/
theorem monicOutside_F0Coeff :
    monicOutside Fin.castSucc 4 (F0Coeff k)
      = (X 4 - d) * monicOutside Fin.castSucc 4 (f0Coeff k) := by
  rw [← eval₂_companionPolynomial_rename, ← eval₂_companionPolynomial_rename,
    companionPolynomial_F0Coeff_eq_mul, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_C, map_sub, ends_X, ends_X]
  rfl

/-- `σ = (k + 2) (x₀ - x₂) g₀`, with `g₀` the constant coefficient of the monic form of `f0`. -/
theorem sg_eq_mul_coeff_zero :
    BigonPoly.sg (k + 1) (X 0) (X 2) (X 3)
      = C ((k : ℚ) + 2) * ((X 0 - X 2) * (f0Monic k).coeff 0) := by
  have h := BigonPoly.coeff_zero_F0Poly (k + 1) (X 0 : MvPolynomial (Fin 4) ℚ) (X 2) (X 3)
  rw [← C_mul_F0Monic, Polynomial.coeff_C_mul, F0Monic, Polynomial.mul_coeff_zero,
    Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero] at h
  linear_combination h

/-- `f2`, for the exponent `k + 1`, is `k + 2` times the value at `y = x₄` of the monic form of
`F0` with its constant term removed and divided by `y`. -/
theorem f2_eq :
    f2 (k + 1) = C ((k : ℚ) + 2) * (companionPolynomial (F0Coeff k)).divX.eval₂
      (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
      (X 4) := by
  rw [← eval₂_f2Poly, ← BigonPoly.divX_F0Poly, ← C_mul_F0Monic, Polynomial.divX_C_mul,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, companionPolynomial_F0Coeff]
  congr 1
  exact rename_C _ _

/-- The coefficient of `yʲ` in the monic form of `f0` is homogeneous of degree `2 (k - j)`. -/
theorem hasDegree_coeff_f0Monic (j : ℕ) :
    HasDegree ((f0Monic k).coeff j) (2 * ((k : ℤ) - (j : ℤ))) := by
  have h : HasDegree ((f0Monic k).eval₂
      (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
      (X 4)) (2 * (k : ℤ)) := by
    have h1 := (HasDegree.C (ι := Fin 5) ((k : ℚ) + 2)⁻¹).mul (hasDegree_f0 (k + 1))
    rw [f0_eq_C_mul_eval₂, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (natCast_add_two_ne_zero k),
      C_1, one_mul] at h1
    exact h1.congr (by push_cast; ring)
  exact (hasDegree_coeff_of_eval₂ (Fin.castSucc_injective 4)
    ((notMem_range_castSucc_iff 4).2 rfl) (f0Monic k) h j).congr (by ring)

/-- The coefficient of `yʲ` in the monic form of `F0` is homogeneous of degree
`2 (k + 1 - j)`. -/
theorem hasDegree_coeff_F0Monic (j : ℕ) :
    HasDegree ((F0Monic k).coeff j) (2 * ((k : ℤ) + 1 - (j : ℤ))) := by
  have h : HasDegree ((F0Monic k).eval₂
      (rename Fin.castSucc : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ).toRingHom
      (X 4)) (2 * ((k : ℤ) + 1)) := by
    have h1 := (HasDegree.C (ι := Fin 5) ((k : ℚ) + 2)⁻¹).mul (hasDegree_F0 (k + 1))
    rw [F0_eq_C_mul_eval₂, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (natCast_add_two_ne_zero k),
      C_1, one_mul] at h1
    exact h1.congr (by push_cast; ring)
  exact (hasDegree_coeff_of_eval₂ (Fin.castSucc_injective 4)
    ((notMem_range_castSucc_iff 4).2 rfl) (F0Monic k) h j).congr (by ring)

/-- The monic form of `f0` is homogeneous of degree `2 k`, the variable `y` having degree `2`. -/
theorem isHomPoly_f0Monic : IsHomPoly (f0Monic k) (2 * ((f0Monic k).natDegree : ℤ)) := by
  rw [natDegree_f0Monic]
  exact fun j => (hasDegree_coeff_f0Monic k j).congr (by ring)

/-- The coefficients of the monic form of `f0` are homogeneous. -/
theorem hasDegree_f0Coeff (j : Fin k) :
    HasDegree (f0Coeff k j) (2 * ((k : ℤ) - ((j : ℕ) : ℤ))) :=
  hasDegree_coeff_f0Monic k j

/-- The coefficients of the monic form of `F0` are homogeneous. -/
theorem hasDegree_F0Coeff (j : Fin (k + 1)) :
    HasDegree (F0Coeff k j) (2 * (((k + 1 : ℕ) : ℤ) - ((j : ℕ) : ℤ))) :=
  (hasDegree_coeff_F0Monic k j).congr (by push_cast; ring)

end Bigon

end KhovanovRozansky
