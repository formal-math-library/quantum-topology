import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LocalForm
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The ranks of square matrices at the points of charts

The rank of a matrix of functions at a point is the one over the residue field. The rank is constant
on an open part of every irreducible closed set. Maps from a quotient stack to the quotient stacks
of square matrices give matrices of functions on the charts, and their coranks at the points do not
depend on the charts.

## Main definitions

* `Matrix.rankAt M P`: the rank at a prime ideal.
* `WebsterWilliamson.corank φ T`: the corank at a point of a chart.

## Main results

* `Matrix.exists_isOpen_rankAt_eq`
* `WebsterWilliamson.corank_comap`
-/

open CategoryTheory Matrix WebsterWilliamson QuotientStack

noncomputable section

namespace Matrix

section Field

variable {K m r s : Type*} [Field K] [Fintype m] [Fintype r] [Fintype s] [DecidableEq r]
  {M U V : Matrix m m K} {E : Matrix s s K} {c : K} {e : m ≃ r ⊕ s}

theorem le_rank_of_mul_mul_eq (hc : c ≠ 0)
    (h : U * M * V = c • (fromBlocks 1 0 0 E).submatrix e e) : Fintype.card r ≤ M.rank := by
  classical
  have h₁ := (rank_mul_le_left (U * M) V).trans (rank_mul_le_right U M)
  rw [h, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
    rank_submatrix] at h₁
  refine (rank_one (R := K) (n := r)).symm.trans_le (le_trans ?_ h₁)
  have := rank_submatrix_le (fromBlocks 1 0 0 E : Matrix (r ⊕ s) (r ⊕ s) K) Sum.inl Sum.inl
  exact this

theorem rank_eq_of_mul_mul_eq [DecidableEq m] (hU : U.det ≠ 0) (hV : V.det ≠ 0) (hc : c ≠ 0)
    (h : U * M * V = c • (fromBlocks 1 0 0 0).submatrix e e) : M.rank = Fintype.card r := by
  refine le_antisymm ?_ (le_rank_of_mul_mul_eq hc h)
  rw [← rank_mul_eq_right_of_det_ne_zero U M hU, ← rank_mul_eq_left_of_det_ne_zero V _ hV, h,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc), rank_submatrix]
  refine le_of_eq_of_le (congrArg rank (?_ : _ =
    fromRows (1 : Matrix r r K) (0 : Matrix s r K) *
      fromCols (1 : Matrix r r K) (0 : Matrix r s K)))
      ((rank_mul_le_left _ _).trans (rank_le_card_width _))
  rw [fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

end Field

section Prime

variable {A m : Type*} [CommRing A] [Fintype m] (M : Matrix m m A)

/-- The rank of a matrix at a prime ideal. -/
def rankAt (P : PrimeSpectrum A) : ℕ :=
  (M.map (algebraMap A P.asIdeal.ResidueField)).rank

/-- A map to a field does not change the rank at its kernel. -/
theorem rank_map_of_ker_eq {K : Type*} [Field K] (f : A →+* K) {P : PrimeSpectrum A}
    (hP : RingHom.ker f = P.asIdeal) : (M.map f).rank = M.rankAt P := by
  classical
  have hf (x : A) : f x = 0 ↔ x ∈ P.asIdeal := by rw [← hP, RingHom.mem_ker]
  obtain ⟨e, U, V, c, E, hU, hV, hc, hE, h⟩ := M.exists_mul_mul_eq_smul_submatrix P.asIdeal
  have h₁ : U.map f * M.map f * V.map f = f c • (fromBlocks 1 0 0 0).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    refine ext fun i j ↦ (map_mul f _ _).trans (congrArg (f c * ·) ?_)
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    cases i <;> cases j <;> simp [one_apply, apply_ite f, (hf _).2 (hE _ _)]
  have hdet {W : Matrix m m A} (hW : W.det ∉ P.asIdeal) : (W.map f).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (hf _).not.2 hW
  rw [rank_eq_of_mul_mul_eq (hdet hU) (hdet hV) ((hf c).not.2 hc) h₁, Fintype.card_fin]
  rfl

theorem rankAt_map {B : Type*} [CommRing B] (f : A →+* B) (Q : PrimeSpectrum B) :
    (M.map f).rankAt Q = M.rankAt (Q.comap f) := by
  refine Eq.trans ?_ (M.rank_map_of_ker_eq ((algebraMap B Q.asIdeal.ResidueField).comp f)
    (P := Q.comap f) ?_)
  · rfl
  · rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
    rfl

theorem rankAt_mul_mul [DecidableEq m] (U V : (Matrix m m A)ˣ) (P : PrimeSpectrum A) :
    (U.1 * M * V.1).rankAt P = M.rankAt P := by
  have h (W : (Matrix m m A)ˣ) : IsUnit (W.1.map (algebraMap A P.asIdeal.ResidueField)).det :=
    (isUnit_iff_isUnit_det _).1 (W.isUnit.map (algebraMap A P.asIdeal.ResidueField).mapMatrix)
  rw [rankAt, Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ (h V),
    rank_mul_eq_right_of_isUnit_det _ _ (h U), rankAt]

/-- The rank of a block matrix at a point where one of the blocks vanishes. -/
theorem rankAt_eq_of_eq_mul_mul {r s : Type*} [DecidableEq m] [Fintype r] [DecidableEq r]
    [Fintype s] {M : Matrix m m A} {e : m ≃ r ⊕ s} {U V : (Matrix m m A)ˣ} {Y : Matrix s s A}
    (h : M = U.1 * (fromBlocks 1 0 0 Y).submatrix e e * V.1) {P : PrimeSpectrum A}
    (hP : ∀ i j, Y i j ∈ P.asIdeal) : M.rankAt P = Fintype.card r := by
  rw [h, rankAt_mul_mul]
  refine rank_eq_of_mul_mul_eq (U := 1) (V := 1) (e := e) (by simp) (by simp) one_ne_zero ?_
  rw [one_mul, mul_one, one_smul, ← submatrix_map, fromBlocks_map]
  congr 2
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact Matrix.map_zero _ (map_zero _)
  · exact Matrix.map_zero _ (map_zero _)
  · exact ext fun i j ↦ Ideal.algebraMap_residueField_eq_zero.2 (hP i j)

theorem isOpen_setOf_le_rankAt (n : ℕ) : IsOpen {P | n ≤ M.rankAt P} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun P hP ↦ ?_
  obtain ⟨e, U, V, c, E, -, -, hc, -, h⟩ := M.exists_mul_mul_eq_smul_submatrix P.asIdeal
  refine Filter.mem_of_superset ((PrimeSpectrum.isOpen_basicOpen (a := c)).mem_nhds hc)
    fun Q hQ ↦ le_trans (b := M.rankAt P) hP ?_
  let f := algebraMap A Q.asIdeal.ResidueField
  have h₁ : U.map f * M.map f * V.map f = f c • (fromBlocks 1 0 0 (E.map f)).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    refine ext fun i j ↦ (map_mul f _ _).trans (congrArg (f c * ·) ?_)
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    cases i <;> cases j <;> simp [one_apply, apply_ite f]
  have h₂ := le_rank_of_mul_mul_eq (Ideal.algebraMap_residueField_eq_zero.not.2 hQ) h₁
  rwa [Fintype.card_fin] at h₂

/-- On a closed irreducible set, the ranks of finitely many matrices are constant on an open
subset. -/
theorem exists_isOpen_rankAt_eq {ι : Type*} [Finite ι] {m : ι → Type*} [∀ t, Fintype (m t)]
    (M : ∀ t, Matrix (m t) (m t) A) {Z : Set (PrimeSpectrum A)} (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z) : ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧
      ∀ P ∈ Z ∩ U, ∀ Q ∈ Z ∩ U, ∀ t, (M t).rankAt P = (M t).rankAt Q := by
  have hη := hZ'.isGenericPoint_genericPoint hZ
  set η := hZ'.genericPoint
  let U (t : ι) := {P | (M t).rankAt η ≤ (M t).rankAt P}
  have key (P) (hP : P ∈ Z ∩ ⋂ t, U t) (t) : (M t).rankAt P = (M t).rankAt η :=
    le_antisymm ((hη.specializes hP.1).mem_open ((M t).isOpen_setOf_le_rankAt _)
      (Set.mem_ofPred.2 le_rfl)) (Set.mem_iInter.1 hP.2 t)
  exact ⟨⋂ t, U t, isOpen_iInter_of_finite fun t ↦ (M t).isOpen_setOf_le_rankAt _,
    ⟨η, hη.mem, Set.mem_iInter.2 fun t ↦ Set.mem_ofPred.2 le_rfl⟩,
    fun P hP Q hQ t ↦ (key P hP t).trans (key Q hQ t).symm⟩

end Prime

end Matrix

namespace WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] {m : ℕ}
  (φ : Map S (matrixStack m k))

/-- The corank, at a point of a chart, of the square matrix that a map to the quotient stack of the
square matrices gives. -/
def corank {p : Chart S F} (T : PrimeSpectrum p.ring) : ℕ :=
  m - (matrixStack.points _ (φ.onPoints p.point)).rankAt T

/-- The corank of a block matrix at a point where one of the blocks vanishes. -/
theorem corank_eq_of_eq_mul_mul {p : Chart S F} {T : PrimeSpectrum p.ring} {r s : ℕ}
    {e : Fin m ≃ Fin r ⊕ Fin s} {U V : GL (Fin m) p.ring} {Y : Matrix (Fin s) (Fin s) p.ring}
    (h : matrixStack.points _ (φ.onPoints p.point) =
      U.1 * (fromBlocks 1 0 0 Y).submatrix e e * V.1) (hT : ∀ i j, Y i j ∈ T.asIdeal) :
    corank φ T = s := by
  rw [corank, rankAt_eq_of_eq_mul_mul h hT, Fintype.card_fin, Nat.sub_eq_iff_eq_add'
    (by simpa using Fintype.card_le_of_injective _ (e.symm.injective.comp Sum.inl_injective))]
  simpa using Fintype.card_congr e

variable [Fintype k] [Algebra.IsAlgebraic k F]

theorem corank_comap {p q : Chart S F} (f : p ⟶ q) (T : PrimeSpectrum p.ring) :
    corank φ (T.comap f.algHom.toRingHom) = corank φ T := by
  let t := matrixStack.group _ (φ.onGroup _ f.translation)
  have h : (matrixStack.points _ (φ.onPoints q.point)).map f.algHom.toRingHom =
      t.1.1 * matrixStack.points _ (φ.onPoints p.point) * (t.2⁻¹).1 := by
    rw [← matrixStack.points_smul, ← Map.onPoints_smul, f.translation_smul, Map.onPoints_mapPoint]
    rfl
  rw [corank, corank, ← rankAt_map, h, rankAt_mul_mul]

end WebsterWilliamson
