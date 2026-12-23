/-
The normal form of the complex of a crossing: both resolutions as tensor products of two Koszul
factorizations of rank one with a common factor, and the maps χ₀, χ₁ as diagonal maps.
-/
import Canon.KhovanovRozansky.Crossing
import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.Homology.DoubleIso
import Canon.Lemmas.MatrixFactorization.MatrixForm
import Canon.Lemmas.MatrixFactorization.ExclusionComplex

/-!
# The normal form of a crossing

For a crossing with the variables `x₁`, `x₂` on the outgoing and `x₃`, `x₄` on the incoming
strands write `s = x₁ + x₂ - x₃ - x₄`, `γ = x₄ - x₁`, `β = x₁ - x₃`, `α = u₂` and
`a = u₁ + x₁ u₂`.  Then `x₁ x₂ - x₃ x₄ = β γ + x₁ s`, and row operations on the Koszul
factorizations of the two resolutions give isomorphisms

* `C(Γ⁰) ≅ {α β, γ} ⊗ {a, s}` and `C(Γ¹) ≅ {α, β γ} ⊗ {a, s}`, up to the grading shift of `Γ¹`,

under which the map `χ₀` with the parameter `μ = 1` becomes `(β, 1) ⊗ 1` and the map `χ₁` with
the parameter `λ = 0` becomes `(1, β) ⊗ 1`: multiplication by `β` on one of the two basis elements
of the first factor and the identity on the other, tensored with the identity of the second
factor.  So the complex of a crossing is the tensor product of a complex of two
Koszul factorizations of rank one with the fixed factorization `{a, s}`, whose second entry is
linear in each of the four variables.  To exclude any one of them, the second factor may be
taken as `{ε a, ε s}` for a sign `ε`; the second entries `γ` and `β γ` of the first factor are
monic in `x₄`, the latter after the substitution `x₃ = x₁ + x₂ - x₄`.

## Main definitions and results

* `KhovanovRozansky.crossingRowComplex`: the complex `{α β, γ} → {α, β γ}` or
  `{α, β γ} → {α β, γ}` of a positive or negative crossing.
* `KhovanovRozansky.resolutionZeroNormalIso`, `KhovanovRozansky.resolutionOneNormalIso`: the
  isomorphisms of the two resolutions with the normal forms.
* `KhovanovRozansky.chiZeroB_comp_resolutionOneNormalIso_hom`,
  `KhovanovRozansky.chiOneB_comp_resolutionZeroNormalIso_hom`: the maps `χ₀`, `χ₁` in the normal
  forms.
* `KhovanovRozansky.crossingNormalIsoPos`, `KhovanovRozansky.crossingNormalIsoNeg`: the
  resulting isomorphisms of complexes.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

section Matrices

variable {A : Type*} [CommRing A]

/-- The matrix of the isomorphism of `C(Γ⁰)` with its normal form `{α β, γ} ⊗ {ε a, ε s}`, for a
sign `ε`: the basis elements `1`, `ab`, `a`, `b` go to `e₀ ⊗ f₀ + c ε e₁ ⊗ f₁`, `ε e₁ ⊗ f₁`,
`-e₁ ⊗ f₀` and `ε e₀ ⊗ f₁ + e₁ ⊗ f₀`. -/
def normalZeroMatrix (c ε : A) : Matrix (Fin 2 × Fin 2) (Fin 2 ⊕ Fin 2) A :=
  fun h g => Sum.elim
    (fun g' => (![!![1, 0; 0, c * ε], !![0, 0; 0, ε]] : Fin 2 → Matrix (Fin 2) (Fin 2) A)
      g' h.1 h.2)
    (fun g' => (![!![0, 0; -1, 0], !![0, ε; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) A) g' h.1 h.2)
    g

/-- The inverse of `KhovanovRozansky.normalZeroMatrix`. -/
def normalZeroMatrixInv (c ε : A) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 × Fin 2) A :=
  fun g h => Sum.elim
    (fun g' => (![!![1, 0; 0, 0], !![-c, 0; 0, ε]] : Fin 2 → Matrix (Fin 2) (Fin 2) A) g' h.1 h.2)
    (fun g' => (![!![0, ε; -1, 0], !![0, ε; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) A) g' h.1 h.2)
    g

/-- The two matrices of the normal form of `C(Γ⁰)` are inverse to each other. -/
theorem normalZeroMatrix_mul_inv (c : A) {ε : A} (hε : ε * ε = 1) :
    normalZeroMatrix c ε * normalZeroMatrixInv c ε = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [normalZeroMatrix, normalZeroMatrixInv, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two] <;> grind

/-- The two matrices of the normal form of `C(Γ⁰)` are inverse to each other, in the other
order. -/
theorem normalZeroMatrixInv_mul (c : A) {ε : A} (hε : ε * ε = 1) :
    normalZeroMatrixInv c ε * normalZeroMatrix c ε = 1 := by
  ext (g | g) (g' | g') <;> fin_cases g <;> fin_cases g' <;>
    simp [normalZeroMatrix, normalZeroMatrixInv, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> grind

/-- The matrix of the isomorphism of `C(Γ⁰)` with its normal form intertwines the matrices of
the differentials. -/
theorem normalZeroMatrix_mul (x₁ x₂ x₃ x₄ u₁ u₂ c p₁₄ p₂₃ : A) {ε : A} (hε : ε * ε = 1)
    (h₂₃ : p₂₃ = u₁ + x₁ * u₂ - c * (x₁ - x₄)) (h₁₄ : p₁₄ = u₁ + x₃ * u₂ + c * (x₂ - x₃)) :
    normalZeroMatrix c ε * Matrix.fromBlocks 0 !![x₁ - x₄, x₂ - x₃; p₂₃, -p₁₄]
        !![p₁₄, x₂ - x₃; p₂₃, x₄ - x₁] 0
      = (Matrix.kroneckerMap (· * ·) !![0, x₄ - x₁; u₂ * (x₁ - x₃), 0]
            (1 : Matrix (Fin 2) (Fin 2) A)
          + Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1]
            !![0, ε * (x₁ + x₂ - x₃ - x₄); ε * (u₁ + x₁ * u₂), 0]) * normalZeroMatrix c ε := by
  subst h₂₃ h₁₄
  ext ⟨i, j⟩ (g | g) <;> fin_cases i <;> fin_cases j <;> fin_cases g <;>
    simp [normalZeroMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] <;> grind

/-- The matrix of the isomorphism of `C(Γ¹)` with its normal form `{α, β γ} ⊗ {ε a, ε s}`, for a
sign `ε`: the basis elements `1`, `ab`, `a`, `b` go to `e₀ ⊗ f₀`, `ε e₁ ⊗ f₁`, `ε e₀ ⊗ f₁` and
`e₁ ⊗ f₀ + x ε e₀ ⊗ f₁`. -/
def normalOneMatrix (x ε : A) : Matrix (Fin 2 × Fin 2) (Fin 2 ⊕ Fin 2) A :=
  fun h g => Sum.elim
    (fun g' => (![!![1, 0; 0, 0], !![0, 0; 0, ε]] : Fin 2 → Matrix (Fin 2) (Fin 2) A) g' h.1 h.2)
    (fun g' => (![!![0, ε; 0, 0], !![0, x * ε; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) A)
      g' h.1 h.2)
    g

/-- The inverse of `KhovanovRozansky.normalOneMatrix`. -/
def normalOneMatrixInv (x ε : A) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 × Fin 2) A :=
  fun g h => Sum.elim
    (fun g' => (![!![1, 0; 0, 0], !![0, 0; 0, ε]] : Fin 2 → Matrix (Fin 2) (Fin 2) A) g' h.1 h.2)
    (fun g' => (![!![0, ε; -x, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) A) g' h.1 h.2)
    g

/-- The two matrices of the normal form of `C(Γ¹)` are inverse to each other. -/
theorem normalOneMatrix_mul_inv (x : A) {ε : A} (hε : ε * ε = 1) :
    normalOneMatrix x ε * normalOneMatrixInv x ε = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [normalOneMatrix, normalOneMatrixInv, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two] <;> grind

/-- The two matrices of the normal form of `C(Γ¹)` are inverse to each other, in the other
order. -/
theorem normalOneMatrixInv_mul (x : A) {ε : A} (hε : ε * ε = 1) :
    normalOneMatrixInv x ε * normalOneMatrix x ε = 1 := by
  ext (g | g) (g' | g') <;> fin_cases g <;> fin_cases g' <;>
    simp [normalOneMatrix, normalOneMatrixInv, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> grind

/-- The matrix of the isomorphism of `C(Γ¹)` with its normal form intertwines the matrices of
the differentials. -/
theorem normalOneMatrix_mul (x₁ x₂ x₃ x₄ u₁ u₂ : A) {ε : A} (hε : ε * ε = 1) :
    normalOneMatrix x₁ ε * Matrix.fromBlocks 0
        !![x₁ + x₂ - x₃ - x₄, x₁ * x₂ - x₃ * x₄; u₂, -u₁]
        !![u₁, x₁ * x₂ - x₃ * x₄; u₂, x₃ + x₄ - x₁ - x₂] 0
      = (Matrix.kroneckerMap (· * ·) !![0, (x₁ - x₃) * (x₄ - x₁); u₂, 0]
            (1 : Matrix (Fin 2) (Fin 2) A)
          + Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1]
            !![0, ε * (x₁ + x₂ - x₃ - x₄); ε * (u₁ + x₁ * u₂), 0]) * normalOneMatrix x₁ ε := by
  ext ⟨i, j⟩ (g | g) <;> fin_cases i <;> fin_cases j <;> fin_cases g <;>
    simp [normalOneMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] <;> grind

/-- The matrices of `χ₀` with the parameter `μ = 1`, between the normal forms: multiplication by
`x₁ - x₃` on the basis element of parity `0` of the first factor. -/
theorem normalOneMatrix_mul_chiZero (x₁ x₃ c ε : A) :
    normalOneMatrix x₁ ε * Matrix.fromBlocks !![x₁ - x₃, 0; c, 1] 0 0 !![x₁, -x₃; -1, 1]
      = Matrix.kroneckerMap (· * ·) !![x₁ - x₃, 0; 0, 1] (1 : Matrix (Fin 2) (Fin 2) A)
        * normalZeroMatrix c ε := by
  ext ⟨i, j⟩ (g | g) <;> fin_cases i <;> fin_cases j <;> fin_cases g <;>
    simp [normalOneMatrix, normalZeroMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;> grind

/-- The matrices of `χ₁` with the parameter `λ = 0`, between the normal forms: multiplication by
`x₁ - x₃` on the basis element of parity `1` of the first factor. -/
theorem normalZeroMatrix_mul_chiOne (x₁ x₃ c ε : A) :
    normalZeroMatrix c ε * Matrix.fromBlocks !![1, 0; -c, x₁ - x₃] 0 0 !![1, x₃; 1, x₁]
      = Matrix.kroneckerMap (· * ·) !![1, 0; 0, x₁ - x₃] (1 : Matrix (Fin 2) (Fin 2) A)
        * normalOneMatrix x₁ ε := by
  ext ⟨i, j⟩ (g | g) <;> fin_cases i <;> fin_cases j <;> fin_cases g <;>
    simp [normalOneMatrix, normalZeroMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;> grind

end Matrices

section Graded

variable {ι : Type}

/-- The entries of the matrix of the normal form of `C(Γ⁰)` vanish outside the blocks allowed by
the parities and are homogeneous of the degrees prescribed by the degrees of the basis
elements. -/
theorem normalZeroMatrix_graded (n : ℕ) {c ε : MvPolynomial ι ℚ} (hc : HasDegree c (2 * n - 2))
    (hε : HasDegree ε 0) (j : ℤ) (g : Fin 2 ⊕ Fin 2) (h : Fin 2 × Fin 2) :
    ((if h.1 = 0 then (0 : ZMod 2) else 1) + (if h.2 = 0 then 0 else 1)
        ≠ Sum.elim (fun _ => 0) (fun _ => 1) g → normalZeroMatrix c ε h g = 0) ∧
      HasDegree (normalZeroMatrix c ε h g)
        (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + j
          - (((if h.1 = 0 then 0 else (n : ℤ) + 1 - 2 * n) + j)
            + (if h.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n))) := by
  obtain ⟨i, i'⟩ := h
  rcases g with g | g <;> fin_cases g <;> fin_cases i <;> fin_cases i' <;> refine ⟨?_, ?_⟩
  all_goals simp [normalZeroMatrix]
  all_goals first
    | exact HasDegree.zero _
    | exact HasDegree.one.congr (by ring)
    | exact HasDegree.one.neg.congr (by ring)
    | exact hε.congr (by ring)
    | exact hε.neg.congr (by ring)
    | exact (hc.mul hε).congr (by ring)
    | exact fun h => absurd (by decide) h

/-- The entries of the inverse matrix of the normal form of `C(Γ⁰)` vanish outside the blocks
allowed by the parities and are homogeneous of the degrees prescribed by the degrees of the basis
elements. -/
theorem normalZeroMatrixInv_graded (n : ℕ) {c ε : MvPolynomial ι ℚ}
    (hc : HasDegree c (2 * n - 2)) (hε : HasDegree ε 0) (j : ℤ) (h : Fin 2 × Fin 2)
    (g : Fin 2 ⊕ Fin 2) :
    (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g
        ≠ (if h.1 = 0 then 0 else 1) + (if h.2 = 0 then 0 else 1) →
        normalZeroMatrixInv c ε g h = 0) ∧
      HasDegree (normalZeroMatrixInv c ε g h)
        ((((if h.1 = 0 then 0 else (n : ℤ) + 1 - 2 * n) + j)
            + (if h.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n))
          - (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + j)) := by
  obtain ⟨i, i'⟩ := h
  rcases g with g | g <;> fin_cases g <;> fin_cases i <;> fin_cases i' <;> refine ⟨?_, ?_⟩
  all_goals simp [normalZeroMatrixInv]
  all_goals first
    | exact HasDegree.zero _
    | exact HasDegree.one.congr (by ring)
    | exact HasDegree.one.neg.congr (by ring)
    | exact hε.congr (by ring)
    | exact hε.neg.congr (by ring)
    | exact hc.neg.congr (by ring)
    | exact fun h => absurd (by decide) h

/-- The entries of the matrix of the normal form of `C(Γ¹)` vanish outside the blocks allowed by
the parities and are homogeneous of the degrees prescribed by the degrees of the basis
elements. -/
theorem normalOneMatrix_graded (n : ℕ) {x ε : MvPolynomial ι ℚ} (hx : HasDegree x 2)
    (hε : HasDegree ε 0) (j : ℤ) (g : Fin 2 ⊕ Fin 2) (h : Fin 2 × Fin 2) :
    ((if h.1 = 0 then (0 : ZMod 2) else 1) + (if h.2 = 0 then 0 else 1)
        ≠ Sum.elim (fun _ => 0) (fun _ => 1) g → normalOneMatrix x ε h g = 0) ∧
      HasDegree (normalOneMatrix x ε h g)
        (Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + -1 + j
          - (((if h.1 = 0 then 0 else (n : ℤ) + 1 - (2 * n - 2)) + (-1 + j))
            + (if h.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n))) := by
  obtain ⟨i, i'⟩ := h
  rcases g with g | g <;> fin_cases g <;> fin_cases i <;> fin_cases i' <;> refine ⟨?_, ?_⟩
  all_goals simp [normalOneMatrix]
  all_goals first
    | exact HasDegree.zero _
    | exact HasDegree.one.congr (by ring)
    | exact hε.congr (by ring)
    | exact (hx.mul hε).congr (by ring)
    | exact fun h => absurd (by decide) h

/-- The entries of the inverse matrix of the normal form of `C(Γ¹)` vanish outside the blocks
allowed by the parities and are homogeneous of the degrees prescribed by the degrees of the basis
elements. -/
theorem normalOneMatrixInv_graded (n : ℕ) {x ε : MvPolynomial ι ℚ} (hx : HasDegree x 2)
    (hε : HasDegree ε 0) (j : ℤ) (h : Fin 2 × Fin 2) (g : Fin 2 ⊕ Fin 2) :
    (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g
        ≠ (if h.1 = 0 then 0 else 1) + (if h.2 = 0 then 0 else 1) →
        normalOneMatrixInv x ε g h = 0) ∧
      HasDegree (normalOneMatrixInv x ε g h)
        ((((if h.1 = 0 then 0 else (n : ℤ) + 1 - (2 * n - 2)) + (-1 + j))
            + (if h.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n))
          - (Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + -1 + j)) := by
  obtain ⟨i, i'⟩ := h
  rcases g with g | g <;> fin_cases g <;> fin_cases i <;> fin_cases i' <;> refine ⟨?_, ?_⟩
  all_goals simp [normalOneMatrixInv]
  all_goals first
    | exact HasDegree.zero _
    | exact HasDegree.one.congr (by ring)
    | exact hε.congr (by ring)
    | exact hx.neg.congr (by ring)
    | exact fun h => absurd (by decide) h

end Graded

section NormalForm

open MvPolynomial

variable {ι : Type} (n : ℕ) (i₁ i₂ i₃ i₄ : ι)

/-- The potential `α β γ = u₂ (x₁ - x₃) (x₄ - x₁)` of the two Koszul factorizations of rank one
in the normal forms of the resolutions of a crossing. -/
noncomputable def crossingRowPotential : MvPolynomial ι ℚ :=
  wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄) * ((X i₁ - X i₃) * (X i₄ - X i₁))

/-- The Koszul factorization `{α β, γ} = {u₂ (x₁ - x₃), x₄ - x₁}`, the first factor of the normal
form of the oriented resolution of a crossing. -/
noncomputable def crossingRowZero :
    GradedFactorization ι n (crossingRowPotential n i₁ i₂ i₃ i₄) :=
  (koszul n (wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄) * (X i₁ - X i₃)) (X i₄ - X i₁) (2 * n)
    (((hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄).mul ((HasDegree.X i₁).sub (HasDegree.X i₃))).congr
      (by ring))
    (((HasDegree.X i₄).sub (HasDegree.X i₁)).congr (by ring))).ofEq (mul_assoc _ _ _)

/-- The Koszul factorization `{α, β γ} = {u₂, (x₁ - x₃) (x₄ - x₁)}`, the first factor of the
normal form of the resolution of a crossing with a wide edge. -/
noncomputable def crossingRowOne :
    GradedFactorization ι n (crossingRowPotential n i₁ i₂ i₃ i₄) :=
  (koszul n (wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)) ((X i₁ - X i₃) * (X i₄ - X i₁))
    (2 * n - 2) (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)
    ((((HasDegree.X i₁).sub (HasDegree.X i₃)).mul ((HasDegree.X i₄).sub (HasDegree.X i₁))).congr
      (by ring))).ofEq rfl

/-- The map `(β, 1) : {α β, γ} → {α, β γ}`: multiplication by `β = x₁ - x₃` on the basis element
of parity `0`, the identity on the other.  With the grading shifts of the complex of a positive
crossing it has degree `0`. -/
noncomputable def crossingRowChiZero :
    (crossingRowZero n i₁ i₂ i₃ i₄).gradingShift (1 - n)
      ⟶ (crossingRowOne n i₁ i₂ i₃ i₄).gradingShift (-1 + -n) :=
  koszulHom n _ _ _ _ _ _ (1 - n) (-1 + -n) (X i₁ - X i₃) 1
    (((HasDegree.X i₁).sub (HasDegree.X i₃)).congr (by ring)) (HasDegree.one.congr (by ring))
    (by ring) (by ring)

/-- The map `(1, β) : {α, β γ} → {α β, γ}`: the identity on the basis element of parity `0`,
multiplication by `β = x₁ - x₃` on the other.  With the grading shifts of the complex of a
negative crossing it has degree `0`. -/
noncomputable def crossingRowChiOne :
    (crossingRowOne n i₁ i₂ i₃ i₄).gradingShift (-1 + n)
      ⟶ (crossingRowZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) :=
  koszulHom n _ _ _ _ _ _ (-1 + n) (n - 1) 1 (X i₁ - X i₃)
    (HasDegree.one.congr (by ring)) (((HasDegree.X i₁).sub (HasDegree.X i₃)).congr (by ring))
    (by ring) (by ring)

/-- The complex of two Koszul factorizations of rank one of a crossing: `{α β, γ} → {α, β γ}`
with the map `(β, 1)` for a positive crossing, in cohomological degrees `0` and `1`, and
`{α, β γ} → {α β, γ}` with the map `(1, β)` for a negative crossing, in cohomological degrees
`-1` and `0`, with the grading shifts of the complex of the crossing.  The complex of the
crossing is its tensor product with the Koszul factorization `{a, s}`. -/
noncomputable def crossingRowComplex (positive : Bool) :
    CochainComplex (GradedFactorization ι n (crossingRowPotential n i₁ i₂ i₃ i₄)) ℤ :=
  if positive then
    HomologicalComplex.double (crossingRowChiZero n i₁ i₂ i₃ i₄)
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  else
    HomologicalComplex.double (crossingRowChiOne n i₁ i₂ i₃ i₄)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

variable {n i₁ i₂ i₃ i₄} {a' b' ε : MvPolynomial ι ℚ}

/-- The potential of a crossing is the sum of the potentials of the two factors of the normal
form. -/
theorem crossingRowPotential_add (hε : ε = 1 ∨ ε = -1)
    (ha : a' = ε * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)))
    (hb : b' = ε * (X i₁ + X i₂ - X i₃ - X i₄)) :
    crossingRowPotential n i₁ i₂ i₃ i₄ + a' * b' = crossingPotential n i₁ i₂ i₃ i₄ := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  subst ha hb
  unfold crossingRowPotential crossingPotential
  linear_combination wideEdge_potential n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)
    + (wideEdgeU₁ n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄))
      * (X i₁ + X i₂ - X i₃ - X i₄) * hε2

/-- The isomorphism of the factorization of the oriented resolution of a crossing, with the
grading shifted by `j`, with its normal form `{α β, γ} ⊗ {a', b'}`, where `a' = ε a` and
`b' = ε s` for a sign `ε`. -/
noncomputable def resolutionZeroNormalIso (ha' : HasDegree a' (2 * n))
    (hb' : HasDegree b' (2 * (n + 1) - 2 * n)) (hε : ε = 1 ∨ ε = -1)
    (ha : a' = ε * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)))
    (hb : b' = ε * (X i₁ + X i₂ - X i₃ - X i₄)) (j : ℤ) :
    (resolutionZero n i₁ i₂ i₃ i₄).gradingShift j ≅
      (((crossingRowZero n i₁ i₂ i₃ i₄).gradingShift j).tensor
        (koszul n a' b' (2 * n) ha' hb')).ofEq (crossingRowPotential_add hε ha hb) :=
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have hεd : HasDegree ε 0 := by
    rcases hε with rfl | rfl
    · exact HasDegree.one
    · exact HasDegree.one.neg
  @GradedFactorization.isoOfBasisMatrix ι n _ ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift j)
    ((((crossingRowZero n i₁ i₂ i₃ i₄).gradingShift j).tensor
      (koszul n a' b' (2 * n) ha' hb')).ofEq (crossingRowPotential_add hε ha hb))
    (inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 2)))
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    (normalZeroMatrix (crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄)) ε)
    (normalZeroMatrixInv (crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄)) ε)
    (normalZeroMatrix_mul_inv _ hε2) (normalZeroMatrixInv_mul _ hε2)
    (fun g h => normalZeroMatrix_graded n (hasDegree_crossingQuot n i₁ i₂ i₃ i₄) hεd j g h)
    (fun h g => normalZeroMatrixInv_graded n (hasDegree_crossingQuot n i₁ i₂ i₃ i₄) hεd j h g)
    (by
      subst ha hb
      have e₁ : LinearMap.toMatrix (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
          ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift j).d
          = Matrix.fromBlocks 0
            (resolutionZeroMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2
            (resolutionZeroMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0 := by
        rw [LinearMap.toMatrix_eq_toMatrix']
        exact LinearMap.toMatrix'_toLin' _
      calc _ = normalZeroMatrix (crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄)) ε
              * Matrix.fromBlocks 0
                (resolutionZeroMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2
                (resolutionZeroMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0 :=
            congrArg (normalZeroMatrix (crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄)) ε * ·) e₁
        _ = _ := normalZeroMatrix_mul _ _ _ _ _ _ _ _ _ hε2
            (arcPoly_eq_sub_crossingQuot n _ _ _ _) (arcPoly_eq_add_crossingQuot n _ _ _ _)
        _ = _ := congrArg (· * normalZeroMatrix (crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄)) ε)
            (toMatrix_koszul_tensor_koszul_d n _ _ _ _ _ j).symm)

/-- The isomorphism of the factorization of the resolution of a crossing with a wide edge, with
the grading shifted by `j`, with its normal form `{α, β γ} ⊗ {a', b'}`, where `a' = ε a` and
`b' = ε s` for a sign `ε`. -/
noncomputable def resolutionOneNormalIso (ha' : HasDegree a' (2 * n))
    (hb' : HasDegree b' (2 * (n + 1) - 2 * n)) (hε : ε = 1 ∨ ε = -1)
    (ha : a' = ε * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)))
    (hb : b' = ε * (X i₁ + X i₂ - X i₃ - X i₄)) (j : ℤ) :
    (resolutionOne n i₁ i₂ i₃ i₄).gradingShift j ≅
      (((crossingRowOne n i₁ i₂ i₃ i₄).gradingShift (-1 + j)).tensor
        (koszul n a' b' (2 * n) ha' hb')).ofEq (crossingRowPotential_add hε ha hb) :=
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have hεd : HasDegree ε 0 := by
    rcases hε with rfl | rfl
    · exact HasDegree.one
    · exact HasDegree.one.neg
  @GradedFactorization.isoOfBasisMatrix ι n _ ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift j)
    ((((crossingRowOne n i₁ i₂ i₃ i₄).gradingShift (-1 + j)).tensor
      (koszul n a' b' (2 * n) ha' hb')).ofEq (crossingRowPotential_add hε ha hb))
    (inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 2)))
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    (normalOneMatrix (X i₁) ε) (normalOneMatrixInv (X i₁) ε)
    (normalOneMatrix_mul_inv _ hε2) (normalOneMatrixInv_mul _ hε2)
    (fun g h => normalOneMatrix_graded n (HasDegree.X i₁) hεd j g h)
    (fun h g => normalOneMatrixInv_graded n (HasDegree.X i₁) hεd j h g)
    (by
      subst ha hb
      have e₁ : LinearMap.toMatrix (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
          ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift j).d
          = Matrix.fromBlocks 0
            (resolutionOneMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2
            (resolutionOneMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0 := by
        rw [LinearMap.toMatrix_eq_toMatrix']
        exact LinearMap.toMatrix'_toLin' _
      calc _ = normalOneMatrix (X i₁) ε
              * Matrix.fromBlocks 0
                (resolutionOneMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2
                (resolutionOneMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0 :=
            congrArg (normalOneMatrix (X i₁) ε * ·) e₁
        _ = _ := normalOneMatrix_mul _ _ _ _ _ _ hε2
        _ = _ := congrArg (· * normalOneMatrix (X i₁) ε)
            (toMatrix_koszul_tensor_koszul_d n _ _ _ _ _ (-1 + j)).symm)

/-- In the normal forms the map `χ₀` with the parameter `μ = 1` is `(β, 1) ⊗ 1`. -/
theorem chiZeroB_comp_resolutionOneNormalIso_hom (ha' : HasDegree a' (2 * n))
    (hb' : HasDegree b' (2 * (n + 1) - 2 * n)) (hε : ε = 1 ∨ ε = -1)
    (ha : a' = ε * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)))
    (hb : b' = ε * (X i₁ + X i₂ - X i₃ - X i₄)) :
    chiZeroB n 1 i₁ i₂ i₃ i₄ ≫ (resolutionOneNormalIso ha' hb' hε ha hb (-n)).hom
      = (resolutionZeroNormalIso ha' hb' hε ha hb (1 - n)).hom ≫
        (ofEqFunctor (crossingRowPotential_add hε ha hb)).map
          (GradedFactorization.tensorMap (crossingRowChiZero n i₁ i₂ i₃ i₄)
            (𝟙 (koszul n a' b' (2 * n) ha' hb'))) := by
  apply Subtype.ext
  apply (LinearMap.toMatrix (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
    ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))).injective
  have hL : (chiZeroB n 1 i₁ i₂ i₃ i₄ ≫ (resolutionOneNormalIso ha' hb' hε ha hb (-n)).hom).1
      = Matrix.toLin (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
          ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
            (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))) (normalOneMatrix (X i₁) ε)
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks
          (chiZeroMatrices n 1 (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0 0
          (chiZeroMatrices n 1 (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2) := rfl
  have hR : ((resolutionZeroNormalIso ha' hb' hε ha hb (1 - n)).hom ≫
        (ofEqFunctor (crossingRowPotential_add hε ha hb)).map
          (GradedFactorization.tensorMap (crossingRowChiZero n i₁ i₂ i₃ i₄)
            (𝟙 (koszul n a' b' (2 * n) ha' hb')))).1
      = TensorProduct.map (Matrix.toLin' !![X i₁ - X i₃, 0; 0, (1 : MvPolynomial ι ℚ)])
          (LinearMap.id : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
        ∘ₗ Matrix.toLin (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
          ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
            (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
          (normalZeroMatrix (crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄)) ε) := rfl
  rw [hL, hR, LinearMap.toMatrix_comp _ (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2)),
    LinearMap.toMatrix_comp _ ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))), LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_toLin, TensorProduct.toMatrix_map, LinearMap.toMatrix_id,
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', ← normalOneMatrix_mul_chiZero]
  congr 2
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices]
    ring
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices]

/-- In the normal forms the map `χ₁` with the parameter `λ = 0` is `(1, β) ⊗ 1`. -/
theorem chiOneB_comp_resolutionZeroNormalIso_hom (ha' : HasDegree a' (2 * n))
    (hb' : HasDegree b' (2 * (n + 1) - 2 * n)) (hε : ε = 1 ∨ ε = -1)
    (ha : a' = ε * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)))
    (hb : b' = ε * (X i₁ + X i₂ - X i₃ - X i₄)) :
    chiOneB n 0 i₁ i₂ i₃ i₄ ≫ (resolutionZeroNormalIso ha' hb' hε ha hb (n - 1)).hom
      = (resolutionOneNormalIso ha' hb' hε ha hb n).hom ≫
        (ofEqFunctor (crossingRowPotential_add hε ha hb)).map
          (GradedFactorization.tensorMap (crossingRowChiOne n i₁ i₂ i₃ i₄)
            (𝟙 (koszul n a' b' (2 * n) ha' hb'))) := by
  apply Subtype.ext
  apply (LinearMap.toMatrix (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
    ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))).injective
  have hL : (chiOneB n 0 i₁ i₂ i₃ i₄ ≫ (resolutionZeroNormalIso ha' hb' hε ha hb (n - 1)).hom).1
      = Matrix.toLin (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
          ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
            (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
          (normalZeroMatrix (crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄)) ε)
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks
          (chiOneMatrices n 0 (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0 0
          (chiOneMatrices n 0 (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2) := rfl
  have hR : ((resolutionOneNormalIso ha' hb' hε ha hb n).hom ≫
        (ofEqFunctor (crossingRowPotential_add hε ha hb)).map
          (GradedFactorization.tensorMap (crossingRowChiOne n i₁ i₂ i₃ i₄)
            (𝟙 (koszul n a' b' (2 * n) ha' hb')))).1
      = TensorProduct.map (Matrix.toLin' !![(1 : MvPolynomial ι ℚ), 0; 0, X i₁ - X i₃])
          (LinearMap.id : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
        ∘ₗ Matrix.toLin (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
          ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
            (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))) (normalOneMatrix (X i₁) ε) := rfl
  rw [hL, hR, LinearMap.toMatrix_comp _ (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2)),
    LinearMap.toMatrix_comp _ ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))), LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_toLin, TensorProduct.toMatrix_map, LinearMap.toMatrix_id,
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', ← normalZeroMatrix_mul_chiOne]
  congr 2
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [chiOneMatrices]
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [chiOneMatrices]

/-- The complex of a positive crossing, with the map `χ₀` taken at the parameter `μ = 1`, is
isomorphic to the tensor product of the complex `{α β, γ} → {α, β γ}` of Koszul factorizations
of rank one with the Koszul factorization `{a', b'}`, where `a' = ε a` and `b' = ε s` for a
sign `ε`. -/
noncomputable def crossingNormalIsoPos (ha' : HasDegree a' (2 * n))
    (hb' : HasDegree b' (2 * (n + 1) - 2 * n)) (hε : ε = 1 ∨ ε = -1)
    (ha : a' = ε * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)))
    (hb : b' = ε * (X i₁ + X i₂ - X i₃ - X i₄)) :
    HomologicalComplex.double (chiZeroB n 1 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) ≅
      ((tensorRightFunctor (crossingRowPotential n i₁ i₂ i₃ i₄)
          (koszul n a' b' (2 * n) ha' hb') ⋙
        ofEqFunctor (crossingRowPotential_add hε ha hb)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (crossingRowComplex n i₁ i₂ i₃ i₄ true) :=
  HomologicalComplex.doubleIsoMap _ (crossingRowChiZero n i₁ i₂ i₃ i₄) _ (by decide) _
    (resolutionZeroNormalIso ha' hb' hε ha hb (1 - n))
    (resolutionOneNormalIso ha' hb' hε ha hb (-n))
    (chiZeroB_comp_resolutionOneNormalIso_hom ha' hb' hε ha hb).symm

/-- The complex of a negative crossing is isomorphic to the tensor product of the complex
`{α, β γ} → {α β, γ}` of Koszul factorizations of rank one with the Koszul factorization
`{a', b'}`, where `a' = ε a` and `b' = ε s` for a sign `ε`. -/
noncomputable def crossingNormalIsoNeg (ha' : HasDegree a' (2 * n))
    (hb' : HasDegree b' (2 * (n + 1) - 2 * n)) (hε : ε = 1 ∨ ε = -1)
    (ha : a' = ε * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)))
    (hb : b' = ε * (X i₁ + X i₂ - X i₃ - X i₄)) :
    HomologicalComplex.double (chiOneB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≅
      ((tensorRightFunctor (crossingRowPotential n i₁ i₂ i₃ i₄)
          (koszul n a' b' (2 * n) ha' hb') ⋙
        ofEqFunctor (crossingRowPotential_add hε ha hb)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (crossingRowComplex n i₁ i₂ i₃ i₄ false) :=
  HomologicalComplex.doubleIsoMap _ (crossingRowChiOne n i₁ i₂ i₃ i₄) _ (by decide) _
    (resolutionOneNormalIso ha' hb' hε ha hb n)
    (resolutionZeroNormalIso ha' hb' hε ha hb (n - 1))
    (chiOneB_comp_resolutionZeroNormalIso_hom ha' hb' hε ha hb).symm

end NormalForm

end KhovanovRozansky
