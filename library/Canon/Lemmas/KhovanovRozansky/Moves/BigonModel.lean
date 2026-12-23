import Canon.Lemmas.MatrixFactorization.QuotientMatrix
import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Operations

/-!
# The finite model of the antiparallel bigon

After the exclusion of the inner variables, the complex of two crossings between two antiparallel
strands (move IIb of Khovanov and Rozansky) is a square of four graded factorizations over
`S = ℚ[x₀, …, x₃]`: the base changes of two Koszul factorizations `{F₂, A}` and `{-f₂, -A y}` to
the two free `S`-algebras `S[y]/(G')` and `S[y]/(G'')`, where `G'' = (y - δ) G'`.  This file
defines that square in coordinates, for the bases `1, y, y², …` of the two algebras, from the data
`BigonData`: the four vertices `BigonData.L`, `BigonData.N`, the horizontal maps `BigonData.q` and
the vertical map `BigonData.pL`, all given by matrices of multiplication on the quotients
(`MatrixFactorization.quotMat`).

## Main definitions

* `KhovanovRozansky.BigonData`: a monic homogeneous polynomial `G'` of degree `d = n - 1`, two
  polynomials `δ`, `A` of degree `2`, a nonzero rational `l` and a shift of the grading.
* `KhovanovRozansky.BigonData.L`, `KhovanovRozansky.BigonData.N`: the vertices of the square.
* `KhovanovRozansky.BigonData.q`, `KhovanovRozansky.BigonData.pL`: the maps of the square that
  the reduction uses.
* `KhovanovRozansky.BigonData.survivor`: the Koszul factorization `{l δ, A G'(0)}` that is left.
-/

open Polynomial MatrixFactorization

namespace MatrixFactorization

variable {κ : Type}

/-- The quotient of a homogeneous polynomial by the variable is homogeneous. -/
theorem IsHomPoly.divX {p : (MvPolynomial κ ℚ)[X]} {D : ℤ} (hp : IsHomPoly p D) :
    IsHomPoly p.divX (D - 2) := fun j => by
  rw [coeff_divX]
  exact (hp (j + 1)).congr (by push_cast; ring)

/-- The matrix of `p ↦ q' q p mod G''` as a product, with the intermediate rank named. -/
theorem quotMat_mul_of_natDegree_eq {G' G'' : (MvPolynomial κ ℚ)[X]} (hG' : G'.Monic)
    (hG'' : G''.Monic) {m : ℕ} (hm : G'.natDegree = m) (r r'' : ℕ)
    {q q' : (MvPolynomial κ ℚ)[X]} (hdvd : G'' ∣ q' * G') :
    quotMat G'' m r'' q' * quotMat G' r m q = quotMat G'' r r'' (q' * q) := by
  subst hm
  exact quotMat_mul hG' hG'' r r'' hdvd

/-- The matrix of multiplication by a constant on `S[y]/(G)` is a scalar matrix. -/
theorem quotMat_C_of_natDegree_eq {G : (MvPolynomial κ ℚ)[X]} (hG : G.Monic) {r : ℕ}
    (hr : G.natDegree = r) (c : MvPolynomial κ ℚ) :
    quotMat G r r (Polynomial.C c) = c • (1 : Matrix (Fin r) (Fin r) (MvPolynomial κ ℚ)) := by
  subst hr
  exact quotMat_C hG c

/-- Congruent polynomials have the same matrix of multiplication on the quotient. -/
theorem quotMat_eq_of_dvd_sub {G : (MvPolynomial κ ℚ)[X]} (hG : G.Monic) (r r' : ℕ)
    {q q' : (MvPolynomial κ ℚ)[X]} (h : G ∣ q - q') : quotMat G r r' q = quotMat G r r' q' := by
  rw [← sub_eq_zero, ← quotMat_sub]
  exact quotMat_of_dvd hG r r' h

/-- An entry of a scalar matrix is homogeneous of a degree `m` when the scalar is homogeneous of
degree `m` on the diagonal. -/
theorem hasDegree_smul_one_apply {G : Type} [DecidableEq G] {p : MvPolynomial κ ℚ} {k : ℤ}
    (hp : HasDegree p k) (i j : G) {m : ℤ} (h : i = j → m = k) :
    HasDegree ((p • (1 : Matrix G G (MvPolynomial κ ℚ))) i j) m := by
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · rw [mul_one, h hij]
    exact hp
  · rw [mul_zero]
    exact HasDegree.zero _

end MatrixFactorization

namespace KhovanovRozansky

/-- The data of the finite model of the antiparallel bigon over the polynomial ring
`S = ℚ[x_i : i ∈ κ]`: a monic polynomial `G` of degree `d = n - 1` in one more variable `y`,
homogeneous of degree `2 d` (the variable `y` having degree `2`), two polynomials `δ` and `A`
homogeneous of degree `2`, a nonzero rational number `l`, and a shift `c` of the grading. -/
structure BigonData (κ : Type) (n : ℕ) where
  /-- the degree of the monic polynomial -/
  d : ℕ
  n_eq : n = d + 1
  /-- the monic polynomial `G'` -/
  G : (MvPolynomial κ ℚ)[X]
  monic : G.Monic
  natDegree_eq : G.natDegree = d
  isHomPoly : IsHomPoly G (2 * G.natDegree)
  /-- the root that is added: the second polynomial is `G'' = (y - δ) G'` -/
  δ : MvPolynomial κ ℚ
  /-- the common entry of the Koszul factorizations -/
  A : MvPolynomial κ ℚ
  hasDegree_δ : HasDegree δ 2
  hasDegree_A : HasDegree A 2
  /-- the leading coefficient -/
  l : ℚ
  l_ne : l ≠ 0
  /-- the shift of the grading -/
  c : ℤ

namespace BigonData

variable {κ : Type} {n : ℕ} (B : BigonData κ n)

/-- The two monic polynomials: `G'` for `false`, and `G'' = (y - δ) G'` for `true`. -/
noncomputable def poly : Bool → (MvPolynomial κ ℚ)[X]
  | false => B.G
  | true => (X - C B.δ) * B.G

/-- The degrees `d` and `d + 1` of the two monic polynomials. -/
def rank : Bool → ℕ
  | false => B.d
  | true => B.d + 1

/-- The coefficients `θ' = l δ` and `θ'' = -l`. -/
noncomputable def θ : Bool → MvPolynomial κ ℚ
  | false => MvPolynomial.C B.l * B.δ
  | true => -MvPolynomial.C B.l

/-- The shifts `c + 2` and `c` of the grading at the two quotients. -/
def shift : Bool → ℤ
  | false => B.c + 2
  | true => B.c

/-- The polynomial `σ = l δ G'(0)`. -/
noncomputable def σ : MvPolynomial κ ℚ := MvPolynomial.C B.l * B.δ * B.G.coeff 0

/-- The potential `A σ` of the model. -/
noncomputable def w : MvPolynomial κ ℚ := B.A * B.σ

theorem monic_poly (b : Bool) : (B.poly b).Monic := by
  cases b
  · exact B.monic
  · exact (monic_X_sub_C B.δ).mul B.monic

theorem natDegree_poly (b : Bool) : (B.poly b).natDegree = B.rank b := by
  cases b
  · exact B.natDegree_eq
  · show ((X - C B.δ) * B.G).natDegree = B.d + 1
    rw [(monic_X_sub_C B.δ).natDegree_mul B.monic, natDegree_X_sub_C, B.natDegree_eq, add_comm]

theorem isHomPoly_poly (b : Bool) : IsHomPoly (B.poly b) (2 * (B.poly b).natDegree) := by
  cases b
  · exact B.isHomPoly
  · have h := (IsHomPoly.X.sub (IsHomPoly.C B.hasDegree_δ)).mul B.isHomPoly
    refine h.congr ?_
    have e := B.natDegree_poly true
    have e' := B.natDegree_eq
    show (2 : ℤ) + 2 * (B.G.natDegree : ℤ) = 2 * (((B.poly true).natDegree : ℕ) : ℤ)
    rw [e, e']
    show (2 : ℤ) + 2 * (B.d : ℤ) = 2 * ((B.d + 1 : ℕ) : ℤ)
    push_cast
    ring

theorem θ_mul_coeff_zero (b : Bool) : B.θ b * (B.poly b).coeff 0 = B.σ := by
  cases b
  · rfl
  · show -MvPolynomial.C B.l * ((X - C B.δ) * B.G).coeff 0 = MvPolynomial.C B.l * B.δ * B.G.coeff 0
    rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero]
    ring

theorem hasDegree_θ (b : Bool) : HasDegree (B.θ b) (2 * n - 2 * B.rank b) := by
  cases b
  · refine ((HasDegree.C B.l).mul B.hasDegree_δ).congr ?_
    show (0 : ℤ) + 2 = 2 * (n : ℤ) - 2 * (B.d : ℤ)
    have := B.n_eq
    omega
  · refine (HasDegree.C B.l).neg.congr ?_
    show (0 : ℤ) = 2 * (n : ℤ) - 2 * ((B.d + 1 : ℕ) : ℤ)
    have := B.n_eq
    omega

theorem hasDegree_σ : HasDegree B.σ (2 * n) := by
  have h := (B.hasDegree_θ false).mul (B.isHomPoly 0)
  refine h.congr ?_
  show 2 * (n : ℤ) - 2 * (B.d : ℤ) + (2 * (B.G.natDegree : ℤ) - 2 * ((0 : ℕ) : ℤ)) = 2 * n
  have := B.natDegree_eq
  omega

/-- Modulo a monic polynomial `P`, the product of `y` and of the quotient of `P` by `y` is the
negative of the constant term of `P`. -/
theorem dvd_X_mul_divX_add (P : (MvPolynomial κ ℚ)[X]) : P ∣ X * P.divX + C (P.coeff 0) := by
  rw [mul_comm, divX_mul_X_add]

/-- The matrix of multiplication by `θ (P - P(0)) / y` followed by multiplication by `y`, on the
quotient by `P`. -/
theorem quotMat_mul_X_mul_divX (b : Bool) (a : MvPolynomial κ ℚ) (r r' : ℕ) :
    quotMat (B.poly b) r r' (C a * (X * (C (B.θ b) * (B.poly b).divX)))
      = quotMat (B.poly b) r r' (C (-(a * B.σ))) := by
  refine quotMat_eq_of_dvd_sub (B.monic_poly b) r r' ?_
  obtain ⟨u, hu⟩ := dvd_X_mul_divX_add (B.poly b)
  refine ⟨C (a * B.θ b) * u, ?_⟩
  rw [← B.θ_mul_coeff_zero b]
  simp only [map_mul, map_neg]
  linear_combination (C a * C (B.θ b)) * hu

/-- The vertex `{σ, A} ⊗ S[y]/(G)` of the model, for `G = G'` (`false`) or `G = G''` (`true`): the
direct sum of as many copies of the Koszul factorization `{σ, A}` as the degree of `G`, the copy
at `yⁱ` with its grading raised by `2 i` and by the shift of the quotient. -/
noncomputable def L (b : Bool) : GradedFactorization κ n B.w :=
  GradedFactorization.ofMatrix (G₀ := Fin (B.rank b)) (G₁ := Fin (B.rank b))
    (fun i => 2 * ((i : ℕ) : ℤ) + B.shift b) (fun i => 2 * ((i : ℕ) : ℤ) + B.shift b + 1 - n)
    (B.σ • (1 : Matrix (Fin (B.rank b)) (Fin (B.rank b)) (MvPolynomial κ ℚ)))
    (B.A • (1 : Matrix (Fin (B.rank b)) (Fin (B.rank b)) (MvPolynomial κ ℚ)))
    (fun i j => hasDegree_smul_one_apply B.hasDegree_σ i j (fun h => by subst h; ring))
    (fun i j => hasDegree_smul_one_apply B.hasDegree_A i j (fun h => by subst h; ring))
    (by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]; rfl)
    (by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]; rfl)

theorem isHomPoly_θ_mul_divX (b : Bool) :
    IsHomPoly (C (B.θ b) * (B.poly b).divX) (2 * n - 2) := by
  refine ((IsHomPoly.C (B.hasDegree_θ b)).mul (B.isHomPoly_poly b).divX).congr ?_
  rw [B.natDegree_poly b]
  exact sub_add_sub_cancel _ _ _

theorem isHomPoly_A_mul_X : IsHomPoly (-(C B.A * X) : (MvPolynomial κ ℚ)[X]) 4 :=
  ((IsHomPoly.C B.hasDegree_A).mul IsHomPoly.X).neg.congr (by norm_num)

/-- The vertex `{-f₂, -A y} ⊗ S[y]/(G)` of the model, for `G = G'` (`false`) or `G = G''`
(`true`), where `-f₂ = θ (G - G(0)) / y` modulo `G`: in the bases `1, y, …` of the quotient, the
two maps of the factorization are the multiplications by `θ (G - G(0)) / y` and by `-A y`. -/
noncomputable def N (b : Bool) : GradedFactorization κ n B.w :=
  GradedFactorization.ofMatrix (G₀ := Fin (B.rank b)) (G₁ := Fin (B.rank b))
    (fun i => 2 * ((i : ℕ) : ℤ) + B.shift b - 2) (fun i => 2 * ((i : ℕ) : ℤ) + B.shift b + 1 - n)
    (quotMat (B.poly b) (B.rank b) (B.rank b) (C (B.θ b) * (B.poly b).divX))
    (quotMat (B.poly b) (B.rank b) (B.rank b) (-(C B.A * X)))
    (fun i j => (hasDegree_quotMat (B.monic_poly b) (B.isHomPoly_poly b)
      (B.isHomPoly_θ_mul_divX b) _ _ i j).congr (by ring))
    (fun i j => (hasDegree_quotMat (B.monic_poly b) (B.isHomPoly_poly b)
      B.isHomPoly_A_mul_X _ _ i j).congr (by ring))
    (by
      rw [quotMat_mul_of_natDegree_eq (B.monic_poly b) (B.monic_poly b) (B.natDegree_poly b) _ _
        (dvd_mul_left _ _)]
      have e : -(C B.A * X) * (C (B.θ b) * (B.poly b).divX)
          = C (-B.A) * (X * (C (B.θ b) * (B.poly b).divX)) := by
        rw [map_neg]
        ring
      rw [e, B.quotMat_mul_X_mul_divX b, quotMat_C_of_natDegree_eq (B.monic_poly b)
        (B.natDegree_poly b), neg_mul, neg_neg]
      rfl)
    (by
      rw [quotMat_mul_of_natDegree_eq (B.monic_poly b) (B.monic_poly b) (B.natDegree_poly b) _ _
        (dvd_mul_left _ _)]
      have e : C (B.θ b) * (B.poly b).divX * -(C B.A * X)
          = C (-B.A) * (X * (C (B.θ b) * (B.poly b).divX)) := by
        rw [map_neg]
        ring
      rw [e, B.quotMat_mul_X_mul_divX b, quotMat_C_of_natDegree_eq (B.monic_poly b)
        (B.natDegree_poly b), neg_mul, neg_neg]
      rfl)

/-- The four vertices of the model: `L` in the first column and `N` in the second, the quotient
by `G'` in the first row and the quotient by `G''` in the second. -/
noncomputable def vertex : Bool × Bool → GradedFactorization κ n B.w
  | (b, false) => B.L b
  | (b, true) => B.N b

/-- The horizontal map `μ (y, -1) : L → N` of the model: the multiplication by `μ y` on the basis
elements of parity `0` and by `-μ` on those of parity `1`, for a rational number `μ`. -/
noncomputable def q (b : Bool) (μ : ℚ) : B.L b ⟶ B.N b :=
  GradedFactorization.homOfMatrix
    (quotMat (B.poly b) (B.rank b) (B.rank b) (C (MvPolynomial.C μ) * X))
    ((-MvPolynomial.C μ) • (1 : Matrix (Fin (B.rank b)) (Fin (B.rank b)) (MvPolynomial κ ℚ)))
    (fun i j => (hasDegree_quotMat (B.monic_poly b) (B.isHomPoly_poly b)
      ((IsHomPoly.C (HasDegree.C μ)).mul IsHomPoly.X) _ _ i j).congr (by ring))
    (fun i j => hasDegree_smul_one_apply (HasDegree.C μ).neg i j (fun h => by subst h; ring))
    (by
      rw [quotMat_mul_of_natDegree_eq (B.monic_poly b) (B.monic_poly b) (B.natDegree_poly b) _ _
        (dvd_mul_left _ _)]
      have e : C (B.θ b) * (B.poly b).divX * (C (MvPolynomial.C μ) * X)
          = C (MvPolynomial.C μ) * (X * (C (B.θ b) * (B.poly b).divX)) := by ring
      rw [e, B.quotMat_mul_X_mul_divX b, quotMat_C_of_natDegree_eq (B.monic_poly b)
        (B.natDegree_poly b), Matrix.smul_mul, Matrix.one_mul, smul_smul, neg_mul])
    (by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, ← quotMat_C_mul,
        ← quotMat_C_mul]
      congr 1
      rw [map_neg]
      ring)

theorem isHomPoly_X_sub_C (μ : ℚ) :
    IsHomPoly (C (MvPolynomial.C μ) * (X - C B.δ) : (MvPolynomial κ ℚ)[X]) 2 :=
  ((IsHomPoly.C (HasDegree.C μ)).mul (IsHomPoly.X.sub (IsHomPoly.C B.hasDegree_δ))).congr
    (by norm_num)

/-- The vertical map `L ⊗ S[y]/(G') → L ⊗ S[y]/(G'')` of the model: the multiplication by
`μ (y - δ)`, for a rational number `μ`. -/
noncomputable def pL (μ : ℚ) : B.L false ⟶ B.L true :=
  GradedFactorization.homOfMatrix
    (quotMat (B.poly true) (B.rank false) (B.rank true) (C (MvPolynomial.C μ) * (X - C B.δ)))
    (quotMat (B.poly true) (B.rank false) (B.rank true) (C (MvPolynomial.C μ) * (X - C B.δ)))
    (fun i j => (hasDegree_quotMat (B.monic_poly true) (B.isHomPoly_poly true)
      (B.isHomPoly_X_sub_C μ) _ _ i j).congr (by
        show (2 : ℤ) + 2 * ((j : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ)
          = 2 * ((j : ℕ) : ℤ) + (B.c + 2) - (2 * ((i : ℕ) : ℤ) + B.c)
        ring))
    (fun i j => (hasDegree_quotMat (B.monic_poly true) (B.isHomPoly_poly true)
      (B.isHomPoly_X_sub_C μ) _ _ i j).congr (by
        show (2 : ℤ) + 2 * ((j : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ)
          = 2 * ((j : ℕ) : ℤ) + (B.c + 2) + 1 - n - (2 * ((i : ℕ) : ℤ) + B.c + 1 - n)
        ring))
    (by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul])
    (by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul])

theorem hasDegree_A_mul_coeff_zero : HasDegree (B.A * B.G.coeff 0) (2 * (n + 1) - 2) := by
  refine (B.hasDegree_A.mul (B.isHomPoly 0)).congr ?_
  have := B.natDegree_eq
  have := B.n_eq
  push_cast
  omega

/-- The Koszul factorization `{l δ, A G'(0)}`, with the grading shifted by `c`: what is left of
the model. -/
noncomputable def survivor : GradedFactorization κ n B.w :=
  ((koszul n (MvPolynomial.C B.l * B.δ) (B.A * B.G.coeff 0) 2
    ((HasDegree.C B.l).mul B.hasDegree_δ |>.congr (by norm_num))
    B.hasDegree_A_mul_coeff_zero).gradingShift B.c).ofEq
      (show MvPolynomial.C B.l * B.δ * (B.A * B.G.coeff 0) = B.w by unfold w σ; ring)

end BigonData

end KhovanovRozansky
