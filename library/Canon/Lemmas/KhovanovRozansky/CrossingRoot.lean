import Canon.KhovanovRozansky.Crossing
import Canon.Lemmas.MatrixFactorization.Root
import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# The composites of the maps `χ₀` and `χ₁` of a crossing
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

variable {ι : Type}

/-- A graded map stays graded, with another degree, when the degrees of the basis elements are
changed so that the degrees prescribed for its coefficients stay the same. -/
theorem isGradedMap_of_deg_eq {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G H : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db db' : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc dc' : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k k' : ℤ}
    (hf : IsGradedMap b pb db c pc dc f ε k)
    (h : ∀ g h, db g + k - dc h = db' g + k' - dc' h) :
    IsGradedMap b pb db' c pc dc' f ε k' :=
  fun g h' => ⟨(hf g h').1, (hf g h').2.congr (h g h')⟩

/-- A composite of block diagonal maps minus a multiple of the identity is `h d + d h` for a
block antidiagonal map `h` as soon as this holds for the blocks. -/
theorem toLin'_fromBlocks_comp_sub_smul {R : Type} [CommRing R] (c : R)
    (F₀ F₁ G₀ G₁ H₀ H₁ D₀ D₁ : Matrix (Fin 2) (Fin 2) R)
    (h₀ : G₀ * F₀ - c • 1 = H₁ * D₀ + D₁ * H₀) (h₁ : G₁ * F₁ - c • 1 = H₀ * D₁ + D₀ * H₁) :
    Matrix.toLin' (Matrix.fromBlocks G₀ 0 0 G₁) ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁)
        - c • LinearMap.id
      = Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
        + Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
          ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) := by
  have e : c • (LinearMap.id : (Fin 2 ⊕ Fin 2 → R) →ₗ[R] (Fin 2 ⊕ Fin 2 → R))
      = Matrix.toLin' (Matrix.fromBlocks (c • 1) 0 0 (c • 1)) := by
    rw [← Matrix.toLin'_one, ← map_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      smul_zero]
  have e' : Matrix.fromBlocks (G₀ * F₀) 0 0 (G₁ * F₁) - Matrix.fromBlocks (c • 1) 0 0 (c • 1)
      = Matrix.fromBlocks (G₀ * F₀ - c • 1) 0 0 (G₁ * F₁ - c • (1 : Matrix (Fin 2) (Fin 2) R)) := by
    ext (i | i) (j | j) <;> simp
  rw [e, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, ← map_sub,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [e', h₀, h₁]

/-- The linear map of a block antidiagonal matrix reverses parity and has degree `k` as soon as
the entries of both blocks are homogeneous of the degrees prescribed by the degrees of the basis
elements. -/
theorem isGradedMap_toLin'_fromBlocks_antidiag (dG dH : Fin 2 ⊕ Fin 2 → ℤ) (k : ℤ)
    (H₀ H₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
    (h₀ : ∀ i j, HasDegree (H₀ i j) (dG (Sum.inl j) + k - dH (Sum.inr i)))
    (h₁ : ∀ i j, HasDegree (H₁ i j) (dG (Sum.inr j) + k - dH (Sum.inl i))) :
    IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) dG (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) dH (Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0)) 1
      k := by
  rw [isGradedMap_matrix_iff]
  rintro (g | g) (h | h)
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  · exact ⟨fun hne => absurd (zero_add 1).symm hne, h₀ h g⟩
  · exact ⟨fun hne => absurd (show (0 : ZMod 2) = 1 + 1 by decide) hne, h₁ h g⟩
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩

/-- The homotopy between `χ₁ χ₀` and the multiplication by `x₁ - x₃` on `C(Γ⁰)`. -/
noncomputable def chiHomotopyZero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionZero n i₁ i₂ i₃ i₄).carrier →ₗ[MvPolynomial ι ℚ]
      (resolutionZero n i₁ i₂ i₃ i₄).carrier :=
  (Matrix.toLin' (Matrix.fromBlocks 0 0 !![-1, 0; -1, 0] 0) :
    (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))

/-- The homotopy between `χ₀ χ₁` and the multiplication by `x₁ - x₃` on `C(Γ¹)`. -/
noncomputable def chiHomotopyOne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionOne n i₁ i₂ i₃ i₄).carrier →ₗ[MvPolynomial ι ℚ]
      (resolutionOne n i₁ i₂ i₃ i₄).carrier :=
  (Matrix.toLin' (Matrix.fromBlocks 0 0 !![-1, 0; 0, 0] 0) :
    (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))

/-- The composite `χ₁ χ₀` is homotopic to the multiplication by `x₁ - x₃` on `C(Γ⁰)`. -/
theorem chiOne_comp_chiZero_sub_smul (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (chiOneB n 0 i₁ i₂ i₃ i₄).1 ∘ₗ (chiZeroB n 0 i₁ i₂ i₃ i₄).1
        - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id
      = chiHomotopyZero n i₁ i₂ i₃ i₄ ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d
        + (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ chiHomotopyZero n i₁ i₂ i₃ i₄ := by
  have h1 := arcPoly_eq_add_crossingQuot n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)
  have h2 := arcPoly_eq_sub_crossingQuot n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)
  refine toLin'_fromBlocks_comp_sub_smul _ _ _ _ _ _ 0 _ _ ?_ ?_
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices, chiZeroMatrices, chiOneMatrices]
    all_goals first | ring1 | (rw [h1, h2]; ring1)
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices, chiZeroMatrices, chiOneMatrices]
    all_goals ring

/-- The composite `χ₀ χ₁` is homotopic to the multiplication by `x₁ - x₃` on `C(Γ¹)`. -/
theorem chiZero_comp_chiOne_sub_smul (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (chiZeroB n 0 i₁ i₂ i₃ i₄).1 ∘ₗ (chiOneB n 0 i₁ i₂ i₃ i₄).1
        - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id
      = chiHomotopyOne n i₁ i₂ i₃ i₄ ∘ₗ (resolutionOne n i₁ i₂ i₃ i₄).d
        + (resolutionOne n i₁ i₂ i₃ i₄).d ∘ₗ chiHomotopyOne n i₁ i₂ i₃ i₄ := by
  refine toLin'_fromBlocks_comp_sub_smul _ _ _ _ _ _ 0 _ _ ?_ ?_
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [resolutionOneMatrices, chiZeroMatrices, chiOneMatrices]
    all_goals ring
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [resolutionOneMatrices, chiZeroMatrices, chiOneMatrices]
    all_goals ring

/-- The homotopy between `χ₁ χ₀` and the multiplication by `x₁ - x₃` reverses parity and has
degree `1 - n`, for every shift of the grading of `C(Γ⁰)`. -/
theorem isGradedMap_chiHomotopyZero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (s : ℤ) :
    IsGradedMap ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift s).basis
      ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift s).parity
      ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift s).deg
      ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift s).basis
      ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift s).parity
      ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift s).deg
      (chiHomotopyZero n i₁ i₂ i₃ i₄) 1 (1 - n) := by
  refine isGradedMap_toLin'_fromBlocks_antidiag _ _ _ _ _ (fun i j => ?_)
    (fun i j => HasDegree.zero _)
  fin_cases i <;> fin_cases j
  · refine (HasDegree.one (ι := ι)).neg.congr ?_
    show (0 : ℤ) = 0 + s + (1 - n) - (1 - n + s)
    ring
  · exact HasDegree.zero _
  · refine (HasDegree.one (ι := ι)).neg.congr ?_
    show (0 : ℤ) = 0 + s + (1 - n) - (1 - n + s)
    ring
  · exact HasDegree.zero _

/-- The homotopy between `χ₀ χ₁` and the multiplication by `x₁ - x₃` reverses parity and has
degree `1 - n`, for every shift of the grading of `C(Γ¹)`. -/
theorem isGradedMap_chiHomotopyOne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (s : ℤ) :
    IsGradedMap ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift s).basis
      ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift s).parity
      ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift s).deg
      ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift s).basis
      ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift s).parity
      ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift s).deg
      (chiHomotopyOne n i₁ i₂ i₃ i₄) 1 (1 - n) := by
  refine isGradedMap_toLin'_fromBlocks_antidiag _ _ _ _ _ (fun i j => ?_)
    (fun i j => HasDegree.zero _)
  fin_cases i <;> fin_cases j
  · refine (HasDegree.one (ι := ι)).neg.congr ?_
    show (0 : ℤ) = 0 + -1 + s + (1 - n) - (1 - n + -1 + s)
    ring
  · exact HasDegree.zero _
  · exact HasDegree.zero _
  · exact HasDegree.zero _

/-- The map `χ₀` of a crossing has the root `x₁ - x₃`: the map `χ₁` is its inverse up to the
multiplication by `x₁ - x₃` and homotopy. -/
theorem hasRoot_chiZero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization.HasRoot ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n))
      ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n)) (chiZeroB n 0 i₁ i₂ i₃ i₄).1
      (X i₁ - X i₃) :=
  ⟨(chiOneB n 0 i₁ i₂ i₃ i₄).1, chiHomotopyZero n i₁ i₂ i₃ i₄, chiHomotopyOne n i₁ i₂ i₃ i₄,
    isGradedMap_of_deg_eq (chiOneB n 0 i₁ i₂ i₃ i₄).2.1 (fun g h => by
      show (resolutionOne n i₁ i₂ i₃ i₄).deg g + (n : ℤ) + 0
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h + ((n : ℤ) - 1))
        = (resolutionOne n i₁ i₂ i₃ i₄).deg g + -(n : ℤ) + 2
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h + (1 - (n : ℤ)))
      ring),
    (chiOneB n 0 i₁ i₂ i₃ i₄).2.2, isGradedMap_chiHomotopyZero n i₁ i₂ i₃ i₄ _,
    isGradedMap_chiHomotopyOne n i₁ i₂ i₃ i₄ _, chiOne_comp_chiZero_sub_smul n i₁ i₂ i₃ i₄,
    chiZero_comp_chiOne_sub_smul n i₁ i₂ i₃ i₄⟩

/-- The map `χ₁` of a crossing has the root `x₁ - x₃`: the map `χ₀` is its inverse up to the
multiplication by `x₁ - x₃` and homotopy. -/
theorem hasRoot_chiOne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization.HasRoot ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift n)
      ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1)) (chiOneB n 0 i₁ i₂ i₃ i₄).1
      (X i₁ - X i₃) :=
  ⟨(chiZeroB n 0 i₁ i₂ i₃ i₄).1, chiHomotopyOne n i₁ i₂ i₃ i₄, chiHomotopyZero n i₁ i₂ i₃ i₄,
    isGradedMap_of_deg_eq (chiZeroB n 0 i₁ i₂ i₃ i₄).2.1 (fun g h => by
      show (resolutionZero n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ)) + 0
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h + -(n : ℤ))
        = (resolutionZero n i₁ i₂ i₃ i₄).deg g + ((n : ℤ) - 1) + 2
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h + (n : ℤ))
      ring),
    (chiZeroB n 0 i₁ i₂ i₃ i₄).2.2, isGradedMap_chiHomotopyOne n i₁ i₂ i₃ i₄ _,
    isGradedMap_chiHomotopyZero n i₁ i₂ i₃ i₄ _, chiZero_comp_chiOne_sub_smul n i₁ i₂ i₃ i₄,
    chiOne_comp_chiZero_sub_smul n i₁ i₂ i₃ i₄⟩

end KhovanovRozansky
