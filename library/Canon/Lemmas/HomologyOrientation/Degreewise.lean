/-
Homology orientations and changes of bases degree by degree.
-/
import Canon.Lemmas.HomologyOrientation.Scaling
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Changes of graded bases degree by degree

The change of basis of the total homology given by two graded bases is block diagonal, so its
determinant is the product of the determinants in the single degrees.

## Main results

* `AlgebraicTopology.HomologyOrientation.det_dfinsuppBasis`: the determinant.
* `AlgebraicTopology.HomologyOrientation.IsPositive.of_det_four`,
  `AlgebraicTopology.HomologyOrientation.IsPositive.neg_of_det_four`: the orientation determined
  by a second graded basis when the homology vanishes from degree four on.
* `AlgebraicTopology.HomologyOrientation.IsPositive.of_neg_two_degrees`: the orientation when all
  the vectors of two degrees are negated.
-/

universe u

open CategoryTheory DirectSum Module

noncomputable section

namespace AlgebraicTopology

namespace HomologyOrientation

/-- The determinant of a graded basis in another is the product over the degrees of the
determinants, for a finite set of degrees outside which there is no vector. -/
theorem det_dfinsuppBasis {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {k : ℕ → ℕ} (h h' : ∀ i, Basis (Fin (k i)) ℝ (V i)) [Fintype (Σ i : ℕ, Fin (k i))]
    (s : Finset ℕ) (hs : ∀ i ∉ s, k i = 0) :
    (DFinsupp.basis h).det (DFinsupp.basis h') = ∏ i ∈ s, (h i).det (h' i) := by
  let e : (Σ i : s, Fin (k i)) ≃ Σ i : ℕ, Fin (k i) :=
    Equiv.ofBijective (fun x => ⟨x.1, x.2⟩) ⟨by
      rintro ⟨⟨i, hi⟩, j⟩ ⟨⟨i', hi'⟩, j'⟩ hij
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hij
      have h1' : i = i' := h1
      subst h1'
      exact Sigma.ext rfl h2, fun x => by
      have hx : x.1 ∈ s := by
        by_contra hx
        exact (Fin.cast (hs _ hx) x.2).elim0
      exact ⟨⟨⟨x.1, hx⟩, x.2⟩, rfl⟩⟩
  have hM : ((DFinsupp.basis h).toMatrix (DFinsupp.basis h')).submatrix e e =
      Matrix.blockDiagonal' fun i : s => (h i).toMatrix (h' i) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.submatrix_apply, Basis.toMatrix_apply, dfinsuppBasis_apply]
    change ((DFinsupp.basis h).repr (DFinsupp.single (j : ℕ) (h' j b))) ⟨(i : ℕ), a⟩ = _
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal'_apply_eq, Basis.toMatrix_apply]
      simp [DFinsupp.basis]
    · rw [Matrix.blockDiagonal'_apply_ne (fun i : s => (h i).toMatrix (h' i)) _ _ hij]
      have : (j : ℕ) ≠ (i : ℕ) := fun e' => hij (Subtype.ext e'.symm)
      simp [DFinsupp.basis, this]
  rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self e, hM,
    (Matrix.blockTriangular_blockDiagonal' _).det_fintype, ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1
  ext a b
  exact Matrix.blockDiagonal'_apply_eq (fun i : s => (h i).toMatrix (h' i)) i a b

variable {X : Type u} [TopologicalSpace X] {k : ℕ → ℕ}
  {h h' : ∀ i, Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
  {ω : HomologyOrientation X}

/-- When the homology vanishes from degree four on, a graded basis determines the same homology
orientation as another if the product of the four determinants is positive. -/
theorem IsPositive.of_det_four (hω : ω.IsPositive h) (hk : ∀ i, 4 ≤ i → k i = 0)
    (hpos : 0 < (h 0).det (h' 0) * (h 1).det (h' 1) * (h 2).det (h' 2) * (h 3).det (h' 3)) :
    ω.IsPositive h' := by
  have : Fintype (Σ i : ℕ, Fin (k i)) := @Fintype.ofFinite _ hω.finite_sigma
  rw [IsPositive.iff_det_pos hω, det_dfinsuppBasis h h' (Finset.range 4)
    (fun i hi => hk i (by simpa using hi))]
  simpa [Finset.prod_range_succ] using hpos

/-- When the homology vanishes from degree four on, a graded basis determines the opposite
homology orientation if the product of the four determinants is negative. -/
theorem IsPositive.neg_of_det_four (hω : ω.IsPositive h) (hk : ∀ i, 4 ≤ i → k i = 0)
    (hneg : (h 0).det (h' 0) * (h 1).det (h' 1) * (h 2).det (h' 2) * (h 3).det (h' 3) < 0) :
    (-ω).IsPositive h' := by
  rcases isPositive_or_isPositive_neg h' hω.finite ω with h1 | h1
  · have : Fintype (Σ i : ℕ, Fin (k i)) := @Fintype.ofFinite _ hω.finite_sigma
    rw [IsPositive.iff_det_pos hω, det_dfinsuppBasis h h' (Finset.range 4)
      (fun i hi => hk i (by simpa using hi))] at h1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h1
    exact absurd h1 (not_lt.2 hneg.le)
  · exact h1

/-- Negating all the vectors of the two different degrees `a` and `b` multiplies the homology
orientation determined by a graded basis by `(-1) ^ (k a + k b)`. -/
theorem IsPositive.of_neg_two_degrees (hω : ω.IsPositive h) {a b : ℕ} (hab : a ≠ b)
    (hneg : ∀ i, i = a ∨ i = b → ∀ j, h' i j = -h i j)
    (hkeep : ∀ i, i ≠ a → i ≠ b → ∀ j, h' i j = h i j) :
    (((-1 : ℝˣ) ^ (k a + k b)) • ω).IsPositive h' := by
  classical
  have : Fintype (Σ i : ℕ, Fin (k i)) := @Fintype.ofFinite _ hω.finite_sigma
  let w : (Σ i : ℕ, Fin (k i)) → ℝ := fun x => if x.1 = a ∨ x.1 = b then -1 else 1
  have hw : ∀ i j, h' i j = w ⟨i, j⟩ • h i j := by
    intro i j
    by_cases hi : i = a ∨ i = b
    · simp [w, hi, hneg i hi j]
    · simp only [not_or] at hi
      simp [w, hi.1, hi.2, hkeep i hi.1 hi.2 j]
  have hcard : (Finset.univ.filter fun x : Σ i : ℕ, Fin (k i) => x.1 = a ∨ x.1 = b).card =
      k a + k b := by
    rw [show (Finset.univ.filter fun x : Σ i : ℕ, Fin (k i) => x.1 = a ∨ x.1 = b) =
      ({a, b} : Finset ℕ).sigma fun _ => Finset.univ by ext ⟨i, j⟩; simp]
    rw [Finset.card_sigma, Finset.sum_pair hab]
    simp
  have hprod : ∏ x, w x = (-1 : ℝ) ^ (k a + k b) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
  rcases Nat.even_or_odd (k a + k b) with he | ho
  · rw [he.neg_one_pow, one_smul]
    exact hω.of_smul w hw (by rw [hprod, he.neg_one_pow]; exact one_pos)
  · rw [ho.neg_one_pow, Module.Ray.neg_units_smul, one_smul]
    exact hω.neg_of_smul w hw (by rw [hprod, ho.neg_one_pow]; norm_num)

end HomologyOrientation

end AlgebraicTopology
