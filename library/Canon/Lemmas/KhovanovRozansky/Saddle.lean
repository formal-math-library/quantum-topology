import Canon.Lemmas.KhovanovRozansky.Degree
import Canon.MatrixFactorization.OfMatrix

/-!
# Identities behind the homomorphism of a saddle cobordism

The homomorphism that Khovanov and Rozansky attach to a saddle is written with the sums of all
monomials of a fixed degree in three of the four variables at the ends of the arcs. This file
proves the two divisibility identities of these sums, their homogeneity, and, for a pair of
matrices of the shape of the saddle homomorphism with an arbitrary normalisation, the two matrix
identities that make it intertwine the factorizations of the two pairs of arcs and the degrees
of its entries. It also has the two facts about block antidiagonal matrices that turn such a pair
into a homomorphism towards a factorization shifted in parity.
-/

namespace KhovanovRozansky

open MatrixFactorization

section tripleGeomSum

variable {A : Type*} [CommRing A]

/-- The polynomial `π` is symmetric in its two arguments. -/
theorem arcPoly_comm (n : ℕ) (x y : A) : arcPoly n x y = arcPoly n y x := by
  unfold arcPoly
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, mul_comm]

/-- The sum of all monomials `xᵃ yᵇ zᶜ` with `a + b + c = n - 1`, over `a < n` and `b < n - a`;
it is empty for `n = 0`. -/
def tripleGeomSum (n : ℕ) (x y z : A) : A :=
  ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n - a), x ^ a * y ^ b * z ^ (n - 1 - a - b)

/-- The sum of the monomials of degree `n - 1` in `x`, `y`, `z`, multiplied by `y - z`, is the
difference of the sums of the monomials of degree `n` in `x`, `y` and in `x`, `z`. -/
theorem sub_mul_tripleGeomSum_right (n : ℕ) (x y z : A) :
    (y - z) * tripleGeomSum n x y z = arcPoly n x y - arcPoly n x z := by
  have e : ∀ a ∈ Finset.range n,
      (y - z) * ∑ b ∈ Finset.range (n - a), x ^ a * y ^ b * z ^ (n - 1 - a - b)
        = x ^ a * y ^ (n - a) - x ^ a * z ^ (n - a) := by
    intro a _
    have h := Commute.geom_sum₂_mul (Commute.all y z) (n - a)
    rw [← mul_sub, ← h, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show n - 1 - a - b = n - a - 1 - b by omega]
    ring
  unfold tripleGeomSum arcPoly
  rw [Finset.mul_sum, Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_range_succ,
    Finset.sum_range_succ, Nat.sub_self]
  ring

/-- The sum of the monomials of degree `n - 1` in three variables is symmetric in the first
two. -/
theorem tripleGeomSum_swap_left (n : ℕ) (x y z : A) :
    tripleGeomSum n x y z = tripleGeomSum n y x z := by
  unfold tripleGeomSum
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun b => Finset.range (n - b))
    (fun a b => by simp only [Finset.mem_range]; omega)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show n - 1 - a - b = n - 1 - b - a by omega, mul_comm (x ^ a)]

/-- The sum of the monomials of degree `n - 1` in three variables is symmetric in the last
two. -/
theorem tripleGeomSum_swap_right (n : ℕ) (x y z : A) :
    tripleGeomSum n x y z = tripleGeomSum n x z y := by
  unfold tripleGeomSum
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  rw [show n - 1 - a - (n - a - 1 - b) = b by omega, show n - a - 1 - b = n - 1 - a - b by omega]
  exact mul_right_comm _ _ _

/-- The sum of the monomials of degree `n - 1` in `x`, `y`, `z`, multiplied by `x - y`, is the
difference of the sums of the monomials of degree `n` in `x`, `z` and in `y`, `z`. -/
theorem sub_mul_tripleGeomSum_left (n : ℕ) (x y z : A) :
    (x - y) * tripleGeomSum n x y z = arcPoly n x z - arcPoly n y z := by
  rw [tripleGeomSum_swap_right, tripleGeomSum_swap_left, sub_mul_tripleGeomSum_right,
    arcPoly_comm n z x, arcPoly_comm n z y]

/-- The pair of matrices of the shape of the saddle homomorphism, for an arbitrary function `e`
of three arguments in the place of the halved sums of monomials and an arbitrary constant `κ` in
the place of `1`: the first matrix acts on the even part of the source and the second on its odd
part. -/
def saddleShape (e : A → A → A → A) (κ r x₁ x₂ x₃ x₄ : A) :
    Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A :=
  (!![e x₁ x₂ x₃ + e x₁ x₂ x₄ + (x₄ - x₃) * r, κ;
      -e x₁ x₃ x₄ - e x₂ x₃ x₄ + (x₁ - x₂) * r, κ],
    !![-κ, κ;
      -e x₁ x₂ x₃ - e x₂ x₃ x₄ + (x₁ - x₄) * r, -e x₁ x₃ x₄ - e x₁ x₂ x₄ + (x₃ - x₂) * r])

variable (n : ℕ) (e : A → A → A → A) (h κ : A) (hκ : 2 * h = κ)
  (he : ∀ x y z, e x y z = h * tripleGeomSum n x y z) (r x₁ x₂ x₃ x₄ : A)

include hκ he

/-- A pair of matrices of the shape of the saddle homomorphism, with `e` the `h`-fold of the sum
of the monomials of degree `n - 1` and `κ = 2 h`, anticommutes with the first matrices of the
factorizations of the arcs `4 → 1`, `2 → 3` and of the arcs `2 → 1`, `4 → 3`. -/
theorem saddleShape_snd_mul :
    (saddleShape e κ r x₁ x₂ x₃ x₄).2 * (resolutionZeroMatrices n x₁ x₃ x₂ x₄).1
      = -((resolutionZeroMatrices n x₁ x₃ x₄ x₂).2 * (saddleShape e κ r x₁ x₂ x₃ x₄).1) := by
  have s := arcPoly_comm n x₂ x₃
  have p₁₂ := arcPoly_mul_sub n x₁ x₂
  have p₁₄ := arcPoly_mul_sub n x₁ x₄
  have p₃₂ := arcPoly_mul_sub n x₃ x₂
  have p₃₄ := arcPoly_mul_sub n x₃ x₄
  have l₁₂₃ := sub_mul_tripleGeomSum_left n x₁ x₂ x₃
  have l₁₂₄ := sub_mul_tripleGeomSum_left n x₁ x₂ x₄
  have l₁₃₄ := sub_mul_tripleGeomSum_left n x₁ x₃ x₄
  have l₂₃₄ := sub_mul_tripleGeomSum_left n x₂ x₃ x₄
  have m₁₂₃ := sub_mul_tripleGeomSum_right n x₁ x₂ x₃
  have m₁₂₄ := sub_mul_tripleGeomSum_right n x₁ x₂ x₄
  have m₁₃₄ := sub_mul_tripleGeomSum_right n x₁ x₃ x₄
  have m₂₃₄ := sub_mul_tripleGeomSum_right n x₂ x₃ x₄
  subst hκ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [saddleShape, resolutionZeroMatrices, Matrix.mul_apply, Fin.sum_univ_two, he]
  · linear_combination h * l₁₂₃ + h * l₁₂₄ - h * m₁₃₄ - h * m₂₃₄ - 2 * h * s
  · ring
  · linear_combination h * tripleGeomSum n x₁ x₂ x₃ * l₁₃₄
      + h * tripleGeomSum n x₁ x₂ x₄ * l₂₃₄ + h * tripleGeomSum n x₁ x₂ x₄ * m₂₃₄
      - h * tripleGeomSum n x₁ x₃ x₄ * l₁₂₃ - h * tripleGeomSum n x₁ x₃ x₄ * m₁₂₃
      - h * tripleGeomSum n x₂ x₃ x₄ * m₁₂₄
      + h * (tripleGeomSum n x₁ x₂ x₄ + tripleGeomSum n x₁ x₃ x₄) * s
      + r * p₁₄ + r * p₃₂ - r * p₃₄ - r * p₁₂
  · linear_combination h * m₁₂₃ + h * l₂₃₄ + h * l₁₃₄ + h * m₁₃₄ + h * l₁₂₄ + h * m₁₂₄

/-- A pair of matrices of the shape of the saddle homomorphism, with `e` the `h`-fold of the sum
of the monomials of degree `n - 1` and `κ = 2 h`, anticommutes with the second matrices of the
factorizations of the arcs `4 → 1`, `2 → 3` and of the arcs `2 → 1`, `4 → 3`. -/
theorem saddleShape_fst_mul :
    (saddleShape e κ r x₁ x₂ x₃ x₄).1 * (resolutionZeroMatrices n x₁ x₃ x₂ x₄).2
      = -((resolutionZeroMatrices n x₁ x₃ x₄ x₂).1 * (saddleShape e κ r x₁ x₂ x₃ x₄).2) := by
  have s := arcPoly_comm n x₂ x₃
  have l₁₂₃ := sub_mul_tripleGeomSum_left n x₁ x₂ x₃
  have l₁₂₄ := sub_mul_tripleGeomSum_left n x₁ x₂ x₄
  have l₁₃₄ := sub_mul_tripleGeomSum_left n x₁ x₃ x₄
  have l₂₃₄ := sub_mul_tripleGeomSum_left n x₂ x₃ x₄
  have m₁₂₃ := sub_mul_tripleGeomSum_right n x₁ x₂ x₃
  have m₁₂₄ := sub_mul_tripleGeomSum_right n x₁ x₂ x₄
  have m₁₃₄ := sub_mul_tripleGeomSum_right n x₁ x₃ x₄
  have m₂₃₄ := sub_mul_tripleGeomSum_right n x₂ x₃ x₄
  subst hκ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [saddleShape, resolutionZeroMatrices, Matrix.mul_apply, Fin.sum_univ_two, he]
  · linear_combination h * l₁₂₃ + h * m₁₂₃ + h * l₁₂₄ + h * m₁₂₄ - h * m₂₃₄ - 2 * h * s
  · linear_combination (-h) * m₁₂₃ - h * m₁₂₄ - h * m₁₃₄
  · linear_combination (-h) * l₁₃₄ - h * m₁₃₄ - h * l₂₃₄ - h * m₂₃₄ + h * l₁₂₃ - 2 * h * s
  · linear_combination h * l₁₃₄ + h * l₂₃₄ + h * l₁₂₄

end tripleGeomSum

section degrees

variable {ι : Type}

/-- Twice the constant `1 / 2` is `1`. -/
theorem two_mul_C_half : (2 : MvPolynomial ι ℚ) * MvPolynomial.C (1 / 2) = 1 := by
  rw [show (2 : MvPolynomial ι ℚ) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm,
    ← MvPolynomial.C_mul]
  norm_num

/-- A polynomial that is homogeneous of a negative degree, every variable having degree `2`, is
zero. -/
theorem eq_zero_of_hasDegree_of_lt_zero {r : MvPolynomial ι ℚ} {k : ℤ} (hk : k < 0)
    (hr : HasDegree r k) : r = 0 := by
  by_contra h
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h
  have hw : Finsupp.weight (fun _ : ι => (2 : ℤ)) d = k := hr hd
  have h0 : 0 ≤ Finsupp.weight (fun _ : ι => (2 : ℤ)) d := by
    rw [Finsupp.weight_apply]
    exact Finset.sum_nonneg fun i _ => smul_nonneg (Nat.zero_le _) (by norm_num)
  omega

/-- The sum of the monomials of degree `n - 1` in three polynomials homogeneous of degree `2` is
homogeneous of degree `2 n - 2`. -/
theorem hasDegree_tripleGeomSum (n : ℕ) {x y z : MvPolynomial ι ℚ} (hx : HasDegree x 2)
    (hy : HasDegree y 2) (hz : HasDegree z 2) : HasDegree (tripleGeomSum n x y z) (2 * n - 2) := by
  unfold tripleGeomSum
  refine HasDegree.sum _ _ _ fun a ha => HasDegree.sum _ _ _ fun b hb => ?_
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  have hc : ((n - 1 - a - b : ℕ) : ℤ) = (n : ℤ) - 1 - a - b := by omega
  refine (((hx.pow a).mul (hy.pow b)).mul (hz.pow (n - 1 - a - b))).congr ?_
  rw [hc]
  ring

/-- A constant multiple of the sum of the monomials of degree `n - 1` in three polynomials
homogeneous of degree `2` is homogeneous of degree `2 n - 2`. -/
theorem hasDegree_C_mul_tripleGeomSum (n : ℕ) (c : ℚ) {x y z : MvPolynomial ι ℚ}
    (hx : HasDegree x 2) (hy : HasDegree y 2) (hz : HasDegree z 2) :
    HasDegree (MvPolynomial.C c * tripleGeomSum n x y z) (2 * n - 2) :=
  ((HasDegree.C c).mul (hasDegree_tripleGeomSum n hx hy hz)).congr (zero_add _)

variable (n : ℕ) {e : MvPolynomial ι ℚ → MvPolynomial ι ℚ → MvPolynomial ι ℚ → MvPolynomial ι ℚ}
  {κ r x₁ x₂ x₃ x₄ : MvPolynomial ι ℚ}
  (he : ∀ x y z, HasDegree x 2 → HasDegree y 2 → HasDegree z 2 → HasDegree (e x y z) (2 * n - 2))
  (hκ : HasDegree κ 0) (hr : HasDegree r (2 * n - 4)) (h₁ : HasDegree x₁ 2) (h₂ : HasDegree x₂ 2)
  (h₃ : HasDegree x₃ 2) (h₄ : HasDegree x₄ 2)

include he hκ hr h₁ h₂ h₃ h₄

/-- Degrees of the entries of the first matrix of a pair of the shape of the saddle
homomorphism: it has degree `0` from the even part of the factorization of two arcs to the odd
part of such a factorization with its degrees raised by `1 - n`. -/
theorem hasDegree_saddleShape_fst (i j : Fin 2) :
    HasDegree ((saddleShape e κ r x₁ x₂ x₃ x₄).1 i j)
      ((![0, 2 - 2 * (n : ℤ)] : Fin 2 → ℤ) j
        - ((![1 - (n : ℤ), 1 - n] : Fin 2 → ℤ) i + (1 - n))) := by
  have hd : ∀ {p q : MvPolynomial ι ℚ}, HasDegree p 2 → HasDegree q 2 →
      HasDegree ((p - q) * r) (2 * n - 2) := fun hp hq => ((hp.sub hq).mul hr).congr (by ring)
  fin_cases i <;> fin_cases j
  · exact (((he _ _ _ h₁ h₂ h₃).add (he _ _ _ h₁ h₂ h₄)).add (hd h₄ h₃)).congr (by simp; ring)
  · exact hκ.congr (by simp; ring)
  · exact (((he _ _ _ h₁ h₃ h₄).neg.sub (he _ _ _ h₂ h₃ h₄)).add (hd h₁ h₂)).congr
      (by simp; ring)
  · exact hκ.congr (by simp; ring)

/-- Degrees of the entries of the second matrix of a pair of the shape of the saddle
homomorphism: it has degree `0` from the odd part of the factorization of two arcs to the even
part of such a factorization with its degrees raised by `1 - n`. -/
theorem hasDegree_saddleShape_snd (i j : Fin 2) :
    HasDegree ((saddleShape e κ r x₁ x₂ x₃ x₄).2 i j)
      ((![1 - (n : ℤ), 1 - n] : Fin 2 → ℤ) j
        - ((![0, 2 - 2 * (n : ℤ)] : Fin 2 → ℤ) i + (1 - n))) := by
  have hd : ∀ {p q : MvPolynomial ι ℚ}, HasDegree p 2 → HasDegree q 2 →
      HasDegree ((p - q) * r) (2 * n - 2) := fun hp hq => ((hp.sub hq).mul hr).congr (by ring)
  fin_cases i <;> fin_cases j
  · exact hκ.neg.congr (by simp)
  · exact hκ.congr (by simp)
  · exact (((he _ _ _ h₁ h₂ h₃).neg.sub (he _ _ _ h₂ h₃ h₄)).add (hd h₁ h₄)).congr
      (by simp)
  · exact (((he _ _ _ h₁ h₃ h₄).neg.sub (he _ _ _ h₁ h₂ h₄)).add (hd h₃ h₂)).congr
      (by simp)

end degrees

section blocks

variable {ι : Type} {G₀ G₁ H₀ H₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁]
  [DecidableEq G₁] [Fintype H₀] [DecidableEq H₀] [Fintype H₁] [DecidableEq H₁]

/-- The linear map of a block antidiagonal matrix, from a free module whose first summand has
parity `0` and second summand parity `1` to one whose first summand has parity `1` and second
summand parity `0`, preserves parity and has degree `0` as soon as the entries of both blocks are
homogeneous of the degrees prescribed by the degrees of the basis elements. -/
theorem isGradedMap_toLin'_fromBlocks_shift (dG : G₀ ⊕ G₁ → ℤ) (dH : H₀ ⊕ H₁ → ℤ)
    (F₀ : Matrix H₁ G₀ (MvPolynomial ι ℚ)) (F₁ : Matrix H₀ G₁ (MvPolynomial ι ℚ))
    (hF₀ : ∀ i j, HasDegree (F₀ i j) (dG (Sum.inl j) - dH (Sum.inr i)))
    (hF₁ : ∀ i j, HasDegree (F₁ i j) (dG (Sum.inr j) - dH (Sum.inl i))) :
    IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (G₀ ⊕ G₁)) (Sum.elim (fun _ => 0) (fun _ => 1)) dG
      (Pi.basisFun (MvPolynomial ι ℚ) (H₀ ⊕ H₁))
      (fun h => Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) h + 1) dH
      (Matrix.toLin' (Matrix.fromBlocks 0 F₁ F₀ 0)) 0 0 := by
  rw [isGradedMap_matrix_iff]
  rintro (g | g) (h | h)
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  · exact ⟨fun hne => absurd (show (0 : ZMod 2) + 1 + 1 = 0 + 0 by decide) hne, by
      simpa using hF₀ h g⟩
  · exact ⟨fun hne => absurd (show (0 : ZMod 2) + 1 = 1 + 0 by decide) hne, by
      simpa using hF₁ h g⟩
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩

/-- The linear map of a block antidiagonal matrix intertwines the linear map of a block
antidiagonal matrix with the negative of that of another as soon as its blocks anticommute with
their blocks. -/
theorem toLin'_fromBlocks_comp_neg {R : Type} [CommRing R] {D₀ : Matrix G₁ G₀ R}
    {D₁ : Matrix G₀ G₁ R} {D₀' : Matrix H₁ H₀ R} {D₁' : Matrix H₀ H₁ R} {F₀ : Matrix H₁ G₀ R}
    {F₁ : Matrix H₀ G₁ R} (c₀ : F₁ * D₀ = -(D₁' * F₀)) (c₁ : F₀ * D₁ = -(D₀' * F₁)) :
    Matrix.toLin' (Matrix.fromBlocks 0 F₁ F₀ 0) ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
      = (-Matrix.toLin' (Matrix.fromBlocks 0 D₁' D₀' 0))
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 F₁ F₀ 0) := by
  rw [LinearMap.neg_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_neg,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, c₀, c₁, neg_zero]

end blocks

end KhovanovRozansky
