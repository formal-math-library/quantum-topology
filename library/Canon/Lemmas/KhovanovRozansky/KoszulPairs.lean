/-
The factorizations of the two resolutions of a crossing as tensor products.
-/
import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.MatrixFactorization.MatrixForm
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# The resolutions of a crossing as Koszul factorizations

A factorization given by the matrices of two pairs `(a, b)` and `(a', b')` is the tensor product
`{a, b} ⊗ {a', b'}`.  The factorizations of both resolutions of a crossing are of this kind.

## Main results

* `MatrixFactorization.koszulMatrixIso`: the isomorphism.
* `KhovanovRozansky.nonempty_resolutionZero_iso_arcs`: the oriented resolution.
* `KhovanovRozansky.nonempty_resolutionOne_iso_koszul`: the resolution with a wide edge.
-/

open CategoryTheory

namespace MatrixFactorization

section matrices

variable (A : Type*) [CommRing A]

/-- The basis elements of a matrix factorization for two pairs among the products of the basis
elements `e₀`, `e₁` and `f₀`, `f₁`: the even ones are `e₀ ⊗ f₀` and `-e₁ ⊗ f₁`, the odd ones are
`e₁ ⊗ f₀` and `e₀ ⊗ f₁`. -/
def pairMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 ⊕ Fin 2) A :=
  fun h => Sum.elim (![!![1, 0; 0, 0], !![0, 0; 0, -1]] · h.1 h.2)
    (![!![0, 0; 1, 0], !![0, 1; 0, 0]] · h.1 h.2)

theorem pairMatrix_mul_transpose : pairMatrix A * (pairMatrix A).transpose = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [pairMatrix, Matrix.mul_apply, Fintype.sum_sum_type]

theorem transpose_mul_pairMatrix : (pairMatrix A).transpose * pairMatrix A = 1 := by
  ext (g | g) (g' | g') <;> fin_cases g <;> fin_cases g' <;>
    simp [pairMatrix, Matrix.mul_apply, Fintype.sum_prod_type]

variable {A}

theorem pairMatrix_mul (a b a' b' : A) :
    pairMatrix A * Matrix.fromBlocks 0 !![b, b'; a', -a] !![a, b'; a', -b] 0 =
      (Matrix.kroneckerMap (· * ·) !![0, b; a, 0] (1 : Matrix (Fin 2) (Fin 2) A) +
        Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1] !![0, b'; a', 0]) * pairMatrix A := by
  ext ⟨i, j⟩ (g | g) <;> fin_cases i <;> fin_cases j <;> fin_cases g <;>
    simp [pairMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]

end matrices

variable {ι : Type} {n : ℕ} {a b a' b' w : MvPolynomial ι ℚ} {k k' : ℤ}

/-- An entry of the matrix is zero, or a sign that joins basis elements of one parity and degree. -/
theorem pairMatrix_graded (k k' : ℤ) (h : Fin 2 × Fin 2) (g : Fin 2 ⊕ Fin 2) :
    pairMatrix (MvPolynomial ι ℚ) h g = 0 ∨ HasDegree (pairMatrix (MvPolynomial ι ℚ) h g) 0 ∧
      (if h.1 = 0 then (0 : ZMod 2) else 1) + (if h.2 = 0 then 0 else 1) =
        Sum.elim (fun _ => 0) (fun _ => 1) g ∧
      (if h.1 = 0 then 0 else n + 1 - k) + (if h.2 = 0 then 0 else n + 1 - k') =
        Sum.elim ![0, 2 * (n + 1) - k - k'] ![n + 1 - k, n + 1 - k'] g := by
  obtain ⟨i, i'⟩ := h
  rcases g with g | g <;> fin_cases g <;> fin_cases i <;> fin_cases i' <;>
    simp [pairMatrix, HasDegree.one, HasDegree.one.neg]
  all_goals first | decide | exact ⟨by decide, by ring⟩

/-- **A factorization given by the matrices of two pairs** is the tensor product of the Koszul
factorizations of the pairs. -/
noncomputable def koszulMatrixIso {deg₀ deg₁ : Fin 2 → ℤ}
    {D₀ D₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)}
    (h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i))
    (h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i))
    (h₁₀ : D₁ * D₀ = w • 1) (h₀₁ : D₀ * D₁ = w • 1) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (ha' : HasDegree a' k')
    (hb' : HasDegree b' (2 * (n + 1) - k')) (hw : a * b + a' * b' = w)
    (hd₀ : deg₀ = ![0, 2 * (n + 1) - k - k']) (hd₁ : deg₁ = ![n + 1 - k, n + 1 - k'])
    (hD₀ : D₀ = !![a, b'; a', -b]) (hD₁ : D₁ = !![b, b'; a', -a]) :
    GradedFactorization.ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁ ≅
      ((koszul n a b k ha hb).tensor (koszul n a' b' k' ha' hb')).ofEq hw := by
  subst hd₀ hd₁ hD₀ hD₁
  refine @GradedFactorization.isoOfBasisMatrix ι n _ (GradedFactorization.ofMatrix _ _ _ _ _ _ _ _)
    (((koszul n a b k ha hb).tensor (koszul n a' b' k' ha' hb')).ofEq hw)
    (inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 2)))
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    (pairMatrix _) (pairMatrix _).transpose (pairMatrix_mul_transpose _)
    (transpose_mul_pairMatrix _) (fun g h => ?_) (fun h g => ?_) ?_
  · rcases pairMatrix_graded (n := n) k k' h g with h0 | ⟨hd, hp, he⟩
    · exact ⟨fun _ => h0, h0 ▸ HasDegree.zero _⟩
    · exact ⟨fun hne => absurd hp hne, hd.congr (sub_eq_zero.2 he.symm).symm⟩
  · rcases pairMatrix_graded (n := n) k k' h g with h0 | ⟨hd, hp, he⟩
    · exact ⟨fun _ => h0, (congrArg (HasDegree · _) h0).mpr (HasDegree.zero _)⟩
    · exact ⟨fun hne => absurd hp.symm hne, hd.congr (sub_eq_zero.2 he).symm⟩
  · have e : LinearMap.toMatrix (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
        (Matrix.toLin' (Matrix.fromBlocks 0 !![b, b'; a', -a] !![a, b'; a', -b] 0)) =
          Matrix.fromBlocks 0 !![b, b'; a', -a] !![a, b'; a', -b] 0 := by
      rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    exact (congrArg (pairMatrix _ * ·) e).trans ((pairMatrix_mul a b a' b').trans
      (congrArg (· * pairMatrix _) (toMatrix_koszul_tensor_koszul_d n ha hb ha' hb' rfl 0).symm))

end MatrixFactorization

namespace KhovanovRozansky

open MatrixFactorization MvPolynomial

variable {ι : Type} (n : ℕ)

/-- **The oriented resolution** of a crossing is the tensor product of the factorizations of its two
arcs. -/
theorem nonempty_resolutionZero_iso_arcs (i₁ i₂ i₃ i₄ : ι) :
    ∃ hw, Nonempty (resolutionZero n i₁ i₂ i₃ i₄ ≅
      ((arcFactorizationB n i₁ i₄).tensor (arcFactorizationB n i₂ i₃)).ofEq hw) := by
  have hw : arcPoly n (X i₁) (X i₄) * (X i₁ - X i₄) + arcPoly n (X i₂) (X i₃) * (X i₂ - X i₃) =
      crossingPotential n i₁ i₂ i₃ i₄ := by
    rw [arcPoly_mul_sub, arcPoly_mul_sub, crossingPotential]
    ring
  have e := koszulMatrixIso (n := n) (deg₀ := ![0, 2 - 2 * n]) (deg₁ := ![1 - n, 1 - n])
    (D₀ := (resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).1)
    (D₁ := (resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2)
    (hasDegree_resolutionZeroMatrices_fst n _ _ _ _)
    (hasDegree_resolutionZeroMatrices_snd n _ _ _ _)
    ((resolutionZeroMatrices_snd_mul_fst n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    ((resolutionZeroMatrices_fst_mul_snd n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    (hasDegree_arcPoly n (HasDegree.X i₁) (HasDegree.X i₄))
    (((HasDegree.X i₁).sub (HasDegree.X i₄)).congr (by ring))
    (hasDegree_arcPoly n (HasDegree.X i₂) (HasDegree.X i₃))
    (((HasDegree.X i₂).sub (HasDegree.X i₃)).congr (by ring)) hw (by congr 2; ring)
    (by rw [show (n : ℤ) + 1 - 2 * n = 1 - n by ring]) (by rw [neg_sub]; rfl) rfl
  exact ⟨by rw [← hw, arcPoly_mul_sub, arcPoly_mul_sub], ⟨e⟩⟩

/-- The polynomial `g` with `g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹` is the only one. -/
theorem aeval_eq_powerSumPoly {g : MvPolynomial (Fin 2) ℚ}
    (hg : aeval ![X 0 + X 1, X 0 * X 1] g =
      (X 0 ^ (n + 1) + X 1 ^ (n + 1) : MvPolynomial (Fin 2) ℚ))
    {A : Type*} [CommRing A] [Algebra ℚ A] (x y : A) : aeval ![x, y] g = powerSumPoly n x y := by
  have key : g = powerSumPoly n (X 0) (X 1) := by
    have hinj : Function.Injective (aeval ![X 0 + X 1, X 0 * X 1] :
        MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ) := fun p q h => by
      refine MvPolynomial.esymmAlgHom_fin_injective ℚ (le_refl 2) (Subtype.ext ?_)
      have he : (fun i : Fin 2 => esymm (Fin 2) ℚ (i + 1)) = ![X 0 + X 1, X 0 * X 1] := by
        funext i
        fin_cases i
        · simp [esymm_one]
        · simp [esymm, show Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ}
            from rfl]
      rw [esymmAlgHom_apply, esymmAlgHom_apply, he, h]
    refine hinj (hg.trans ?_)
    have e := map_powerSumPoly ((aeval ![X 0 + X 1, X 0 * X 1] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ) :
        MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ) n (X 0) (X 1)
    simpa [powerSumPoly_add_mul] using e.symm
  have e := map_powerSumPoly ((aeval ![x, y] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A) :
    MvPolynomial (Fin 2) ℚ →+* A) n
    (X 0) (X 1)
  rw [key]
  simpa using e

/-- **The resolution with a wide edge.**  Let `g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹`, and let `u` and `v` be
the quotients of `g(x₁ + x₂, x₁ x₂) - g(x₃ + x₄, x₁ x₂)` by `x₁ + x₂ - x₃ - x₄` and of
`g(x₃ + x₄, x₁ x₂) - g(x₃ + x₄, x₃ x₄)` by `x₁ x₂ - x₃ x₄`.  The factorization is the tensor product
of `{u, x₁ + x₂ - x₃ - x₄}` and `{v, x₁ x₂ - x₃ x₄}`, with the grading shifted by `-1`. -/
theorem nonempty_resolutionOne_iso_koszul (i : Fin 4 → ι) {g : MvPolynomial (Fin 2) ℚ}
    {u v : MvPolynomial (Fin 4) ℚ}
    (hg : aeval ![X 0 + X 1, X 0 * X 1] g =
      (X 0 ^ (n + 1) + X 1 ^ (n + 1) : MvPolynomial (Fin 2) ℚ))
    (hu : u * (X 0 + X 1 - X 2 - X 3) =
      aeval ![X 0 + X 1, X 0 * X 1] g - aeval ![X 2 + X 3, X 0 * X 1] g)
    (hv : v * (X 0 * X 1 - X 2 * X 3) =
      aeval ![X 2 + X 3, X 0 * X 1] g - aeval ![X 2 + X 3, X 2 * X 3] g) :
    ∃ h₁ h₂ h₃ h₄ hw, Nonempty (resolutionOne n (i 0) (i 1) (i 2) (i 3) ≅
      (((koszul n (rename i u) (X (i 0) + X (i 1) - X (i 2) - X (i 3)) (2 * n) h₁ h₂).tensor
        (koszul n (rename i v) (X (i 0) * X (i 1) - X (i 2) * X (i 3)) (2 * n - 2) h₃ h₄)).ofEq
          hw).gradingShift (-1)) := by
  have hs0 : (X 0 + X 1 - X 2 - X 3 : MvPolynomial (Fin 4) ℚ) ≠ 0 := fun h => by
    simpa using congrArg (aeval ![(1 : ℚ), 0, 0, 0]) h
  have hp0 : (X 0 * X 1 - X 2 * X 3 : MvPolynomial (Fin 4) ℚ) ≠ 0 := fun h => by
    simpa using congrArg (aeval ![(1 : ℚ), 1, 0, 0]) h
  simp only [aeval_eq_powerSumPoly n hg] at hu hv
  obtain rfl : u = wideEdgeU₁ n (X 0) (X 1) (X 2) (X 3) :=
    mul_right_cancel₀ hs0 (hu.trans (by rw [← wideEdgeU₁_mul, sub_sub]))
  obtain rfl : v = wideEdgeU₂ n (X 0) (X 1) (X 2) (X 3) :=
    mul_right_cancel₀ hp0 (hv.trans (wideEdgeU₂_mul n _ _ _ _).symm)
  have hu' : rename i (wideEdgeU₁ n (X 0) (X 1) (X 2) (X 3)) =
      wideEdgeU₁ n (X (i 0) : MvPolynomial ι ℚ) (X (i 1)) (X (i 2)) (X (i 3)) := by
    simpa using map_wideEdgeU₁ (rename i : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
      n (X 0) (X 1) (X 2) (X 3)
  have hv' : rename i (wideEdgeU₂ n (X 0) (X 1) (X 2) (X 3)) =
      wideEdgeU₂ n (X (i 0) : MvPolynomial ι ℚ) (X (i 1)) (X (i 2)) (X (i 3)) := by
    simpa using map_wideEdgeU₂ (rename i : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
      n (X 0) (X 1) (X 2) (X 3)
  rw [hu', hv']
  have hx : ∀ j, HasDegree (X (i j) : MvPolynomial ι ℚ) 2 := fun j => HasDegree.X _
  have hs := ((((hx 0).add (hx 1)).sub (hx 2)).sub (hx 3)).congr
    (show (2 : ℤ) = 2 * (n + 1) - 2 * n by ring)
  have hp := (((hx 0).mul (hx 1)).sub ((hx 2).mul (hx 3))).congr
    (show (2 : ℤ) + 2 = 2 * (n + 1) - (2 * n - 2) by ring)
  have e := koszulMatrixIso (n := n) (w := crossingPotential n (i 0) (i 1) (i 2) (i 3))
    (deg₀ := ![0, 4 - 2 * n]) (deg₁ := ![1 - n, 3 - n])
    (D₀ := (resolutionOneMatrices n (X (i 0)) (X (i 1)) (X (i 2)) (X (i 3))).1)
    (D₁ := (resolutionOneMatrices n (X (i 0)) (X (i 1)) (X (i 2)) (X (i 3))).2)
    (hasDegree_resolutionOneMatrices_fst n _ _ _ _)
    (hasDegree_resolutionOneMatrices_snd n _ _ _ _)
    ((resolutionOneMatrices_snd_mul_fst n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    ((resolutionOneMatrices_fst_mul_snd n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    (hasDegree_wideEdgeU₁ n _ _ _ _) hs (hasDegree_wideEdgeU₂ n _ _ _ _) hp
    (wideEdge_potential n _ _ _ _) (by congr 2; ring)
    (by rw [show (n : ℤ) + 1 - 2 * n = 1 - n by ring,
      show (n : ℤ) + 1 - (2 * n - 2) = 3 - n by ring])
    (by rw [show -(X (i 0) + X (i 1) - X (i 2) - X (i 3) : MvPolynomial ι ℚ) =
      X (i 2) + X (i 3) - X (i 0) - X (i 1) by ring]; rfl) rfl
  exact ⟨hasDegree_wideEdgeU₁ n _ _ _ _, hs, hasDegree_wideEdgeU₂ n _ _ _ _, hp,
    wideEdge_potential n _ _ _ _, ⟨(gradingShiftFunctor ι n _ (-1)).mapIso e⟩⟩

end KhovanovRozansky
