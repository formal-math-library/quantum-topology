/-
An arc and a triangle that cross once in the infinite cyclic covering of the complement of a great
circle.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.Knot.GreatCircleCover

/-!
# A crossing in the covering of the complement of a great circle

The complement of the great circle `x₂ = x₃ = 0` of the 3-sphere has the infinite cyclic covering
`Knot.GreatCircleCover.coverMap`.  On it an arc along the other great circle crosses the triangle at
height `m` once and positively, in the translate of the triangle by `t⁻ᵐ`.
-/

open AlgebraicTopology CategoryTheory Knot Knot.GreatCircleCover LaurentPolynomial Opposite
open Simplicial
open scoped Real

namespace Published3.GreatCircleCrossing

/-- The pairs of a point and a value of its angle form the infinite cyclic covering of the
complement of the great circle. -/
theorem isInfiniteCyclicCovering : IsInfiniteCyclicCovering coverMap deck :=
  ⟨AddCircle.isCoveringMap_pullback_fst turnMap, AddCircle.pullback_fst_surjective turnMap,
    pathConnectedSpace_cover, AddCircle.pullback_fst_eq_iff turnMap,
    fun _ _ h => AddCircle.eq_zero_of_pullbackShift_zpow_apply_eq one_ne_zero turnMap h⟩

/-- The arc along the other great circle, as a singular simplex. -/
noncomputable def arc : (TopCat.toSSet.obj (TopCat.of Cover)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm crossingArc

/-- The triangle at height `m`, as a singular simplex. -/
noncomputable def triangle (m : ℤ) : (TopCat.toSSet.obj (TopCat.of Cover)) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋2⦌)).symm (crossingTriangle m)

/-- The arc meets only the translate by `t⁻ᵐ` of the triangle at height `m`, in the centres. -/
theorem translateMeetings_eq (m : ℤ) :
    translateMeetings deck arc (triangle m) = {(-m, edgeCentre, triangleCentre)} := by
  ext ⟨k, x, y⟩
  simp only [translateMeetings, arc, triangle, Set.mem_ofPred_eq, Equiv.apply_symm_apply,
    Set.mem_singleton_iff, Prod.mk.injEq]
  exact crossingArc_eq_translate_iff m k x y

/-- At the common point the arc and the triangle form a positive frame. -/
theorem crossingDet_pos (m : ℤ) :
    0 < crossingDet coverVec arc (triangle m) edgeCentre triangleCentre := by
  have hfderiv : ∀ {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), Cover))
      (g : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 4)), (∀ x, coverVec (σ x) = g (Fin.tail x.1)) →
      ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∑ i, x i < 1 → fderiv ℝ (simplexInCoordinates coverVec
        ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋n⦌)).symm σ)) x = fderiv ℝ g x :=
    fun σ g hg x hx hx' => fderiv_eq_of_eqOn_openSimplex (fun y hy hy' => by
      rw [simplexInCoordinates, dif_pos (cons_mem_stdSimplex hy hy'), Equiv.apply_symm_apply, hg]
      simp) hx hx'
  have hte : Fin.tail edgeCentre.1 = fun _ => 1 / 2 := rfl
  have htt : Fin.tail triangleCentre.1 = fun _ => 1 / 3 := rfl
  have h : crossingDet coverVec arc (triangle m) edgeCentre triangleCentre = π / 32 := by
    rw [crossingDet, arc, triangle,
      hfderiv _ _ coverVec_crossingArc _ (by simp [hte]) (by norm_num [hte]),
      hfderiv _ _ (coverVec_crossingTriangle m) _ (by simp [htt])
        (by norm_num [htt, Fin.sum_univ_two]),
      Equiv.apply_symm_apply, coverVec_crossingArc, hte, htt, fderiv_arcCoord,
      fderiv_triangleCoord.1, fderiv_triangleCoord.2, Matrix.det_succ_row_zero]
    simp [arcCoord, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
    ring
  rw [h]
  positivity

/-- The intersection polynomial of the arc and the triangle at height `m` is `T⁻ᵐ`. -/
theorem intersectionPolynomial_eq (m : ℤ) :
    intersectionPolynomial coverVec deck (Finsupp.single arc 1) (Finsupp.single (triangle m) 1) =
      T (-m) := by
  rw [intersectionPolynomial, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), translateMeetings_eq, finsum_mem_singleton,
    sign_pos (crossingDet_pos m)]
  simp

end Published3.GreatCircleCrossing
