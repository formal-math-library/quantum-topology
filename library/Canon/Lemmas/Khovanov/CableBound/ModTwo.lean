/-
The rational homology of an integral graded matrix is at most as large as the one modulo two.
-/
import Canon.Lemmas.Khovanov.CableBound.MatrixRank
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.LinearAlgebra.RankModPrime
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# From the rationals to two elements, degree by degree

In one degree the rank of the homology of a graded matrix is the number of generators less the
ranks of the rows that lead from this degree and into it.  The rank of an integral matrix can only
drop on reduction modulo two, so the homology can only grow.

## Main results

* `KhovanovB.MatrixRank.rank_add_rank_rows`: the count in one degree.
* `KhovanovB.MatrixRank.rank_rat_le_zmod_two`: reduction modulo two.
* `KhovanovB.finrank_bracketHomology_eq_rank`: the bracket of a diagram.
* `KhovanovB.finrank_bracketHomology_rat_le`: reduction modulo two for the bracket.
-/

namespace KhovanovB

namespace MatrixRank

open Matrix LinearMap Submodule Module

variable {K : Type*} [Field K] {G : Type*} [Fintype G] [DecidableEq G]

/-- The functions of one degree are spanned by the basis functions of this degree. -/
theorem piece_eq_span (deg : G → ℤ × ℤ) (γ : ℤ × ℤ) :
    piece K deg γ = span K (Set.range fun g : {g // deg g = γ} => Pi.single g.1 (1 : K)) := by
  refine le_antisymm (fun f hf => ?_) (span_le.2 ?_)
  · rw [← Finset.univ_sum_single f]
    refine Submodule.sum_mem _ fun g _ => ?_
    by_cases h : f g = 0
    · rw [h, Pi.single_zero]
      exact zero_mem _
    · rw [← mul_one (f g), ← smul_eq_mul, Pi.single_smul]
      exact smul_mem _ _ (subset_span ⟨⟨g, hf g h⟩, rfl⟩)
  · rintro _ ⟨g, rfl⟩ x hx
    simp only [Pi.single_apply] at hx
    split_ifs at hx with h
    · exact h ▸ g.2
    · exact absurd rfl hx

/-- The dimension of the functions of one degree is the number of generators of this degree. -/
theorem finrank_piece (deg : G → ℤ × ℤ) (γ : ℤ × ℤ) :
    finrank K (piece K deg γ) = Fintype.card {g // deg g = γ} := by
  rw [piece_eq_span, finrank_span_eq_card]
  have h := (Pi.basisFun K G).linearIndependent.comp
    (Subtype.val : {g // deg g = γ} → G) Subtype.val_injective
  simpa [Function.comp_def] using h

/-- The image of the functions of one degree has the rank of the rows of this degree. -/
theorem finrank_map_piece (A : Matrix G G K) (deg : G → ℤ × ℤ) (γ : ℤ × ℤ) :
    finrank K (Submodule.map A.vecMulLinear (piece K deg γ)) =
      (A.submatrix (Subtype.val : {g // deg g = γ} → G) _root_.id).rank := by
  have key : (A.vecMulLinear ∘ fun g : {g // deg g = γ} => Pi.single g.1 (1 : K)) =
      (A.submatrix (Subtype.val : {g // deg g = γ} → G) _root_.id).row := funext fun g => by
    show Matrix.vecMul (Pi.single g.1 1) A = _
    rw [Matrix.single_vecMul, one_smul]
    rfl
  rw [piece_eq_span, Submodule.map_span, ← Set.range_comp, rank_eq_finrank_span_row, key]

/-- **The count in one degree**: the rank of the homology and the ranks of the rows of this degree
and of the one below make up the number of generators. -/
theorem rank_add_rank_rows (A : Matrix G G K) (hA : A * A = 0) {deg : G → ℤ × ℤ}
    (hdeg : Raises A deg) (i j : ℤ) :
    rank A deg i j + (A.submatrix (Subtype.val : {g // deg g = (i - 2, j)} → G) _root_.id).rank +
      (A.submatrix (Subtype.val : {g // deg g = (i, j)} → G) _root_.id).rank =
        Fintype.card {g // deg g = (i, j)} := by
  set P := piece K deg (i, j)
  set D := A.vecMulLinear
  have hBZ : Submodule.map D (piece K deg (i - 2, j)) ≤ ker D ⊓ P := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨?_, fun g hg => ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      show Matrix.vecMul (Matrix.vecMul f A) A = 0
      rw [Matrix.vecMul_vecMul, hA, Matrix.vecMul_zero]
    · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
        (f := fun x => f x * A x g) hg
      rw [hdeg x g (right_ne_zero_of_mul hx), hf x (left_ne_zero_of_mul hx)]
      simp
  have h1 := Submodule.finrank_quotient_add_finrank
    ((Submodule.map D (piece K deg (i - 2, j))).comap (ker D ⊓ P).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hBZ).finrank_eq, finrank_map_piece] at h1
  have h2 := (D.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, finrank_map_piece, finrank_piece, LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq, Submodule.map_comap_subtype] at h2
  have h3 : finrank K ↥(P ⊓ ker D) = finrank K ↥(ker D ⊓ P) := by rw [inf_comm]
  rw [h3] at h2
  rw [← h2, ← h1]
  unfold rank
  ring

/-- **Reduction modulo two.**  For an integral matrix of square zero that raises the first degree
by two the rational homology of a degree is at most as large as the homology modulo two. -/
theorem rank_rat_le_zmod_two (A : Matrix G G ℤ) (hA : A * A = 0) {deg : G → ℤ × ℤ}
    (hdeg : ∀ x y, A x y ≠ 0 → deg y = ((deg x).1 + 2, (deg x).2)) (i j : ℤ) :
    rank (A.map fun z => (z : ℚ)) deg i j ≤ rank (A.map fun z => (z : ZMod 2)) deg i j := by
  have hsq : ∀ (F : Type) [Field F],
      (A.map fun z => (z : F)) * (A.map fun z => (z : F)) = 0 := fun F _ => by
    show A.map (Int.castRingHom F) * A.map (Int.castRingHom F) = 0
    rw [← Matrix.map_mul, hA, Matrix.map_zero _ (map_zero _)]
  have hraise : ∀ (F : Type) [Field F], Raises (A.map fun z => (z : F)) deg :=
    fun F _ x y h => hdeg x y fun h0 => h (by simp [h0])
  have h1 := rank_add_rank_rows _ (hsq ℚ) (hraise ℚ) i j
  have h2 := rank_add_rank_rows _ (hsq (ZMod 2)) (hraise (ZMod 2)) i j
  have h3 := Matrix.rank_intCast_zmod_le_rank_intCast_rat 2
    (A.submatrix (Subtype.val : {g // deg g = (i - 2, j)} → G) _root_.id)
  have h4 := Matrix.rank_intCast_zmod_le_rank_intCast_rat 2
    (A.submatrix (Subtype.val : {g // deg g = (i, j)} → G) _root_.id)
  rw [Matrix.submatrix_map, Matrix.submatrix_map] at *
  omega

end MatrixRank

open Diagram Module

/-- The homology of the bracket of a diagram over a field, as the rank of the matrix of incidence
numbers in the degree `(2 i - n, 2 j - n)`, `n` being the number of crossings. -/
theorem finrank_bracketHomology_eq_rank (F : Type*) [Field F] (D : PD) (i j : ℤ) :
    finrank F (bracketHomology F D i j) =
      MatrixRank.rank ((Matrix.of (incidence D)).map fun z => (z : F))
        (fun x => (2 * x.height - D.numCrossings, 2 * x.qDegree - D.numCrossings))
        (2 * i - D.numCrossings) (2 * j - D.numCrossings) := by
  have hpiece : ∀ a b : ℤ, bracketPiece F D a b = MatrixRank.piece F
      (fun x => (2 * x.height - D.numCrossings, 2 * x.qDegree - D.numCrossings))
      (2 * a - D.numCrossings, 2 * b - D.numCrossings) := fun a b => by
    ext f
    refine forall₂_congr fun x _ => ?_
    simp [Prod.ext_iff]
  rw [MatrixRank.rank, show (2 * i - D.numCrossings - 2 : ℤ) = 2 * (i - 1) - D.numCrossings
    by ring, ← hpiece, ← hpiece]
  rfl

/-- The incidence numbers of a diagram raise the height by one and keep the degree. -/
theorem incidence_raises (D : PD) (x y : EnhancedState D) (h : incidence D x y ≠ 0) :
    (2 * y.height - D.numCrossings, 2 * y.qDegree - D.numCrossings) =
      ((2 * x.height - D.numCrossings + 2, 2 * x.qDegree - D.numCrossings) : ℤ × ℤ) := by
  obtain ⟨h1, h2⟩ := incidence_ne_zero D.isPlanar h
  rw [h1, h2]
  ring_nf

/-- **The bracket of a diagram**: its rational homology in one height and degree is at most as
large as the rank modulo two of the matrix of incidence numbers in the degree
`(2 i - n, 2 j - n)`, `n` being the number of crossings. -/
theorem finrank_bracketHomology_rat_le (D : PD) (i j : ℤ) :
    finrank ℚ (bracketHomology ℚ D i j) ≤
      MatrixRank.rank ((Matrix.of (incidence D)).map fun z => (z : ZMod 2))
        (fun x => (2 * x.height - D.numCrossings, 2 * x.qDegree - D.numCrossings))
        (2 * i - D.numCrossings) (2 * j - D.numCrossings) := by
  classical
  rw [finrank_bracketHomology_eq_rank]
  exact MatrixRank.rank_rat_le_zmod_two _ (Matrix.ext fun x z => incidence_comp_self D.isPlanar x z)
    (incidence_raises D) _ _

end KhovanovB
