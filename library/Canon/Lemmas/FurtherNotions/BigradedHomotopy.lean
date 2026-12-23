/-
Homotopy equivalences of bigraded complexes over a polynomial ring, by matrices.
-/
import Canon.BorderedKnot.Statements.HomotopyEquivalence
import Canon.Lemmas.StatementNotions.BorderedKnot.HomologyIso

/-!
# Homotopy equivalences of bigraded complexes by matrices

A linear map between the free modules of two bigraded complexes over `F[v]` is given by its matrix
in the homogeneous bases.  So homotopy equivalences are given by four matrices, and a homotopy
equivalence over `F[v ^ 2]` extends to one over `F[v]` when the coefficients are even in `v`.

## Main results

* `FurtherNotions.bigradedHomotopyEquivalent_iff`: homotopy equivalences by matrices.
* `FurtherNotions.homotopyEquivalent_of_restrictToSquare`: extension of scalars from `F[v ^ 2]`.
-/

namespace FurtherNotions

open BorderedKnot BigradedVComplex Polynomial

set_option maxSynthPendingDepth 3

attribute [local instance] Classical.propDecidable

variable {w : ℚ} {C C' C'' : BigradedVComplex w}

/-- The map of a matrix has as values on the basis the rows of the matrix. -/
theorem bigradedMap_single (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) (g : C.Gen) (h : C'.Gen) :
    linearMap P (Finsupp.single g 1) h = P g h := by
  rw [linearMap_apply, Finset.sum_eq_single g (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- Every linear map is the map of its matrix. -/
theorem exists_bigradedMap_eq (f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]) :
    ∃ P : Matrix C.Gen C'.Gen (ZMod 2)[X], linearMap P = f := by
  refine ⟨Matrix.of fun g h => f (Finsupp.single g 1) h, Finsupp.lhom_ext fun g r => ?_⟩
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg _ (Finsupp.ext fun h => bigradedMap_single _ g h)

/-- A matrix is determined by its map. -/
theorem bigradedMap_injective {P Q : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (h : linearMap P = linearMap Q) : P = Q :=
  Matrix.ext fun g k => by rw [← bigradedMap_single P, h, bigradedMap_single]

/-- A basis element has its own bidegree. -/
theorem isHomogeneous_bigradedBasis (C : BigradedVComplex w) (g : C.Gen) :
    C.IsHomogeneous (C.maslov g) (C.alexander g) (Finsupp.single g 1) := by
  intro h n hn
  rw [Finsupp.single_apply] at hn
  split_ifs at hn with e
  · subst e
    rw [coeff_one] at hn
    obtain rfl : n = 0 := by
      by_contra h0
      exact hn (if_neg h0)
    simp
  · exact absurd (coeff_zero n) hn

/-- The degree of a map is that of its matrix. -/
theorem hasMaslovDegree_matrix_iff {e : ℤ} {P : Matrix C.Gen C'.Gen (ZMod 2)[X]} :
    HasMaslovDegree C C' e (linearMap P) ↔ IsGradedMatrix C C' e P := by
  refine ⟨fun h g k n hn => ?_, fun h d s z hz => h.isHomogeneous hz⟩
  have := h _ _ _ (isHomogeneous_bigradedBasis C g) k n
  rw [bigradedMap_single] at this
  exact this hn

/-- A matrix commutes with the differentials exactly when its map does. -/
theorem comm_bigradedMap_iff {P : Matrix C.Gen C'.Gen (ZMod 2)[X]} :
    C'.differential ∘ₗ linearMap P = linearMap P ∘ₗ C.differential ↔
      C.matrix * P = P * C'.matrix := by
  have h1 : linearMap (C.matrix * P) = linearMap P ∘ₗ C.differential :=
    LinearMap.ext fun v => linearMap_mul _ _ v
  have h2 : linearMap (P * C'.matrix) = C'.differential ∘ₗ linearMap P :=
    LinearMap.ext fun v => linearMap_mul _ _ v
  rw [← h1, ← h2]
  exact ⟨fun h => bigradedMap_injective h.symm, fun h => by rw [h]⟩

/-- A matrix is a homotopy to the identity exactly when its map is. -/
theorem homotopy_bigradedMap_iff {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    {Q : Matrix C'.Gen C.Gen (ZMod 2)[X]} {A : Matrix C.Gen C.Gen (ZMod 2)[X]} :
    linearMap Q ∘ₗ linearMap P - LinearMap.id =
        C.differential ∘ₗ linearMap A + linearMap A ∘ₗ C.differential ↔
      P * Q + 1 = C.matrix * A + A * C.matrix := by
  have hneg : ∀ v : C.Gen →₀ (ZMod 2)[X], -v = v := fun v =>
    Finsupp.ext fun a => Polynomial.ext fun n => (show ∀ r : ZMod 2, -r = r by decide) _
  have h1 : linearMap (P * Q + 1) = linearMap Q ∘ₗ linearMap P - LinearMap.id :=
    LinearMap.ext fun v => by
      rw [linearMap_add, linearMap_mul, linearMap_one, LinearMap.sub_apply, sub_eq_add_neg,
        LinearMap.id_apply, hneg]
      rfl
  have h2 : linearMap (C.matrix * A + A * C.matrix) =
      C.differential ∘ₗ linearMap A + linearMap A ∘ₗ C.differential :=
    LinearMap.ext fun v => by
      rw [linearMap_add, linearMap_mul, linearMap_mul, add_comm]
      rfl
  rw [← h1, ← h2]
  exact ⟨bigradedMap_injective, fun h => by rw [h]⟩

/-- **Homotopy equivalences by matrices.** -/
theorem bigradedHomotopyEquivalent_iff :
    BigradedHomotopyEquivalent C C' ↔
      C.IsComplex ∧ C'.IsComplex ∧ HomotopyEquivalent C C' := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨f, g, h, h', ⟨hf, hf'⟩, ⟨hg, hg'⟩, ⟨hh, hh'⟩, hk, hk'⟩
    obtain ⟨P, rfl⟩ := exists_bigradedMap_eq f
    obtain ⟨Q, rfl⟩ := exists_bigradedMap_eq g
    obtain ⟨A, rfl⟩ := exists_bigradedMap_eq h
    obtain ⟨B, rfl⟩ := exists_bigradedMap_eq h'
    exact ⟨P, Q, A, B, ⟨comm_bigradedMap_iff.1 hf', comm_bigradedMap_iff.1 hg'⟩,
      ⟨homotopy_bigradedMap_iff.1 hh', homotopy_bigradedMap_iff.1 hk'⟩,
      ⟨hasMaslovDegree_matrix_iff.1 hf, hasMaslovDegree_matrix_iff.1 hg⟩,
      hasMaslovDegree_matrix_iff.1 hh, hasMaslovDegree_matrix_iff.1 hk⟩
  · rintro ⟨P, Q, A, B, ⟨hP, hQ⟩, ⟨hA, hB⟩, ⟨gP, gQ⟩, gA, gB⟩
    exact ⟨linearMap P, linearMap Q, linearMap A, linearMap B,
      ⟨hasMaslovDegree_matrix_iff.2 gP, comm_bigradedMap_iff.2 hP⟩,
      ⟨hasMaslovDegree_matrix_iff.2 gQ, comm_bigradedMap_iff.2 hQ⟩,
      ⟨hasMaslovDegree_matrix_iff.2 gA, homotopy_bigradedMap_iff.2 hA⟩,
      hasMaslovDegree_matrix_iff.2 gB, homotopy_bigradedMap_iff.2 hB⟩

/-- The coefficients of the expansion of a polynomial in `v ^ 2` stand at even powers of `v`. -/
theorem isGradedMatrix_map_expand {D D' : BigradedVComplex (1 / 2)} {e : ℤ}
    {P : Matrix D.Gen D'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix D.restrictToSquare D'.restrictToSquare e P) :
    IsGradedMatrix D D' e (P.map (Polynomial.expand (ZMod 2) 2)) := by
  intro g h n hn
  rw [Matrix.map_apply, coeff_expand two_pos] at hn
  split_ifs at hn with h2
  · obtain ⟨m, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left m two_pos] at hn
    obtain ⟨h3, h4⟩ := hP g h m hn
    refine ⟨h3, ?_⟩
    rw [← h4]
    push_cast
    ring
  · exact absurd rfl hn

/-- **Extension of scalars from `F[v ^ 2]` to `F[v]`** keeps homotopy equivalences, for complexes
over `F[v]` whose coefficients are even. -/
theorem homotopyEquivalent_of_restrictToSquare {D D' : BigradedVComplex (1 / 2)}
    (hD : ∀ g h, Polynomial.expand (ZMod 2) 2 (D.restrictToSquare.coefficient g h) =
      D.coefficient g h)
    (hD' : ∀ g h, Polynomial.expand (ZMod 2) 2 (D'.restrictToSquare.coefficient g h) =
      D'.coefficient g h)
    (h : HomotopyEquivalent D.restrictToSquare D'.restrictToSquare) : HomotopyEquivalent D D' := by
  obtain ⟨P, Q, A, B, ⟨hP, hQ⟩, ⟨hA, hB⟩, ⟨gP, gQ⟩, gA, gB⟩ := h
  let φ : (ZMod 2)[X] →+* (ZMod 2)[X] := (Polynomial.expand (ZMod 2) 2).toRingHom
  have h1 : D.restrictToSquare.matrix.map φ = D.matrix := Matrix.ext hD
  have h2 : D'.restrictToSquare.matrix.map φ = D'.matrix := Matrix.ext hD'
  have hone : ∀ E : BigradedVComplex (1 / 2),
      (1 : Matrix E.Gen E.Gen (ZMod 2)[X]).map φ = 1 := fun E =>
    Matrix.map_one φ (map_zero φ) (map_one φ)
  refine ⟨P.map φ, Q.map φ, A.map φ, B.map φ, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨isGradedMatrix_map_expand gP, isGradedMatrix_map_expand gQ⟩, isGradedMatrix_map_expand gA,
    isGradedMatrix_map_expand gB⟩
  · have := congrArg (fun M => M.map φ) hP
    simpa only [Matrix.map_mul, h1, h2] using this
  · have := congrArg (fun M => M.map φ) hQ
    simpa only [Matrix.map_mul, h1, h2] using this
  · have := congrArg (fun M => M.map φ) hA
    simpa only [Matrix.map_add φ (map_add φ), Matrix.map_mul, h1, hone] using this
  · have := congrArg (fun M => M.map φ) hB
    simpa only [Matrix.map_add φ (map_add φ), Matrix.map_mul, h2, hone] using this

end FurtherNotions
