/-
Projective spaces are irreducible.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Variety
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Regular

/-!
# Projective spaces are irreducible

## Main results

* `FurtherNotions.WeightFiltration.exists_eval_homogeneousCoord`: a polynomial in the Plücker
  coordinates of a projective space is a polynomial in the homogeneous coordinates.
* `FurtherNotions.WeightFiltration.exists_notMem_of_isZariskiClosedPair`: two proper Zariski closed
  subsets do not cover a projective space.
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial

namespace FurtherNotions.WeightFiltration

variable {n : ℕ}

/-- A polynomial in the Plücker coordinates is a polynomial in the homogeneous coordinates. -/
theorem exists_eval_homogeneousCoord
    (R : MvPolynomial ((Fin 1 → Fin n → ℂ) ⊕ (Fin 0 → Fin n → ℂ)) ℂ) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ φ ψ, eval (homogeneousCoord φ) P = eval (pairCoord φ ψ) R := by
  let Φ (_ : Fin 1) (v : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ k, C (v k) * X k
  let Ψ (_ : Fin 0) (_ : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := 0
  refine ⟨_, fun φ ψ => eval_bind₁_det (Φ := Φ) (Ψ := Ψ) (χ := φ) (ξ := ψ) (fun i v => ?_)
    (fun i => i.elim0) R⟩
  obtain rfl := Subsingleton.elim i 0
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  simp only [Φ, map_sum, map_mul, eval_C, eval_X, homogeneousCoord]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- Two proper Zariski closed subsets do not cover a projective space. -/
theorem exists_notMem_of_isZariskiClosedPair
    {A B : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0)}
    (hA : IsZariskiClosedPair A) (hB : IsZariskiClosedPair B) (hA' : A ≠ Set.univ)
    (hB' : B ≠ Set.univ) : ∃ W, W ∉ A ∧ W ∉ B := by
  have key {A : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0)}
      (hA : IsZariskiClosedPair A) {W} (hW : W ∉ A) : ∃ P : MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
        ∀ W φ, W.1.IsCoframe φ → eval (homogeneousCoord φ) P ≠ 0 → W ∉ A := by
    obtain ⟨q, -, -, -, hq, hqA⟩ := exists_bihomogeneous_separating hA hW
    obtain ⟨P, hP⟩ := exists_eval_homogeneousCoord q
    obtain ⟨φ, hφ⟩ := exists_isCoframe W.1
    refine ⟨P, ?_, fun U χ hχ h hU => h ?_⟩
    · rintro rfl
      exact hq φ 0 hφ (isCoframe_fin_zero _ 0) ((hP φ 0).symm.trans (map_zero _))
    · rw [hP χ 0]
      exact hqA U hU χ 0 hχ (isCoframe_fin_zero _ 0)
  obtain ⟨W, hW⟩ := (Set.ne_univ_iff_exists_notMem A).1 hA'
  obtain ⟨W', hW'⟩ := (Set.ne_univ_iff_exists_notMem B).1 hB'
  obtain ⟨P, hP, hPA⟩ := key hA hW
  obtain ⟨Q, hQ, hQB⟩ := key hB hW'
  obtain ⟨φ, hφ⟩ := exists_isCoframe W.1
  obtain ⟨j, -⟩ := Function.ne_iff.1 (homogeneousCoord_ne_zero hφ)
  obtain ⟨v, hv⟩ : ∃ v, eval v (X j * P * Q) ≠ 0 := by
    by_contra! h0
    exact mul_ne_zero (mul_ne_zero (X_ne_zero j) hP) hQ (MvPolynomial.funext fun v => by
      rw [h0, map_zero])
  rw [map_mul, map_mul, eval_X] at hv
  obtain ⟨y, hy⟩ := exists_homogeneousCoord_eq (x := v) fun h0 => by simp [h0] at hv
  have hvy := homogeneousCoord_rowForm fun _ : Fin 1 => v
  refine ⟨y, hPA y _ hy ?_, hQB y _ hy ?_⟩ <;> rw [hvy]
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  · exact right_ne_zero_of_mul hv

end FurtherNotions.WeightFiltration
