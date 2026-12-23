/-
Changes of line systems that keep the collapsed configurations.
-/
import Canon.Lemmas.Jacobi.Strands.LineSystem
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Exchanges between line systems at a collapse

Let `Z` be equations and `V` directions of configurations collapsed on `Z`, of the largest
dimension.  A second system, read through a map that fixes `V`, may have on `Z` the equations of
the first up to signs and a permutation, and elsewhere equations that differ from them only off
`V`.  Then the two directions of the lines differ by a known factor on the functions that vanish
on `V`, and a collapsed crossing is a crossing of both.

## Main definitions

* `Jacobi.Strands.LineSystem.Exchange`: the data.

## Main results

* `Jacobi.Strands.LineSystem.det_rename`: equations renamed up to sign.
* `Jacobi.Strands.LineSystem.Exchange.det_mul`
* `Jacobi.Strands.LineSystem.Exchange.crossing_eq`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.Strands.LineSystem

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The permutation of all rows given by one of the equations. -/
def rowPerm (π : Equiv.Perm H) : Equiv.Perm (LineIndex H) := Equiv.sumCongr π (Equiv.refl _)

theorem sign_rowPerm (π : Equiv.Perm H) :
    Equiv.Perm.sign (rowPerm π) = Equiv.Perm.sign π := by
  simp [rowPerm, Equiv.Perm.sign_sumCongr]

/-- The signs of all rows given by those of the equations. -/
def rowSign (ε : H → ℝ) : LineIndex H → ℝ := Sum.elim ε 1

omit [DecidableEq H] in
theorem prod_rowSign (ε : H → ℝ) : ∏ i, rowSign ε i = ∏ h, ε h := by
  simp [rowSign, Fintype.prod_sum_type]

/-- Equations renamed up to sign multiply the determinant. -/
theorem det_rename (S S' : LineSystem H) (π : Equiv.Perm H) (ε : H → ℝ)
    (hnum : ∀ h, (S'.num h).linear = ε h • (S.num (π h)).linear)
    (hden : ∀ h, (S'.den h).linear = ε h • (S.den (π h)).linear)
    (hnorm : S'.norm.linear = S.norm.linear) (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) :
    (S'.borderedMatrix c (u ∘ π)).det =
      (∏ h, ε h) * ((Equiv.Perm.sign π : ℤ) : ℝ) * (S.borderedMatrix c u).det := by
  have e : S'.borderedMatrix c (u ∘ π) =
      Matrix.diagonal (rowSign ε) * (S.borderedMatrix c u).submatrix (rowPerm π) id := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.submatrix_apply]
    rcases i with h | i
    · simp [borderedMatrix_inl, rowSign, rowPerm, hnum, hden]
      ring
    · fin_cases i
      · simpa [rowSign, rowPerm, borderedMatrix_inr_zero] using
          LinearMap.congr_fun hnorm (Pi.single j 1)
      · simp [rowSign, rowPerm, borderedMatrix_inr_one]
  rw [e, Matrix.det_mul, Matrix.det_diagonal, prod_rowSign, Matrix.det_permute, sign_rowPerm,
    mul_assoc]

/-- A second system that has the equations of the first on `Z` through a map and elsewhere on the
directions `V`, up to signs and a permutation. -/
structure Exchange (S S' : LineSystem H) (Z : Finset H)
    (V : Submodule ℝ (LineIndex H → ℝ)) where
  /-- The map of the configurations. -/
  map : (LineIndex H → ℝ) →ₗ[ℝ] (LineIndex H → ℝ)
  /-- The permutation of the equations. -/
  perm : Equiv.Perm H
  /-- The signs. -/
  sign : H → ℝ
  perm_mem : ∀ h, perm h ∈ Z ↔ h ∈ Z
  num_map : ∀ h ∈ Z, ∀ x, (S'.num h).linear (map x) = sign h * (S.num (perm h)).linear x
  den_map : ∀ h ∈ Z, ∀ x, (S'.den h).linear (map x) = sign h * (S.den (perm h)).linear x
  fixed : ∀ v ∈ V, map v = v
  num_fixed : ∀ h ∉ Z, ∀ v ∈ V, (S'.num h).linear v = sign h * (S.num (perm h)).linear v
  den_fixed : ∀ h ∉ Z, ∀ v ∈ V, (S'.den h).linear v = sign h * (S.den (perm h)).linear v
  norm_fixed : ∀ v ∈ V, S'.norm.linear v = S.norm.linear v
  collapsed : ∀ v ∈ V, ∀ h ∈ Z, (S.num h).linear v = 0 ∧ (S.den h).linear v = 0

namespace Exchange

variable {S S' : LineSystem H} {Z : Finset H} {V : Submodule ℝ (LineIndex H → ℝ)}
  (E : Exchange S S' Z V)

/-- The equations of `Z` and the extra one. -/
def borderedRows (Z : Finset H) : Finset (LineIndex H) := Z.disjSum {1}

/-- **The determinants of the two systems.** -/
theorem det_mul {c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ} {η : ℝ} {u : H → ℝ}
    (hu : (S.borderedMatrix c u).det ≠ 0)
    (hcV : ∀ v ∈ V, c.linear v = 0) (hc : ∀ x, c.linear (E.map x) = η * c.linear x)
    (hdim : Module.finrank ℝ V + Z.card + 1 = Fintype.card (LineIndex H)) :
    (S'.borderedMatrix c (u ∘ E.perm)).det * LinearMap.det E.map =
      η * (∏ h, E.sign h) * ((Equiv.Perm.sign E.perm : ℤ) : ℝ) * (S.borderedMatrix c u).det := by
  classical
  set M := S.borderedMatrix c u with hM
  set M' := S'.borderedMatrix c (u ∘ E.perm) with hM'
  set R := LinearMap.toMatrix' E.map
  have hR : ∀ v, R.mulVec v = E.map v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  set L := M' * R * M⁻¹
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu)
  have hinv' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hu)
  set D : LineIndex H → ℝ := Sum.elim E.sign ![1, η] with hD
  set P : Matrix (LineIndex H) (LineIndex H) ℝ := (rowPerm E.perm).toPEquiv.toMatrix with hP'
  have hP : ∀ i j, P i j = if rowPerm E.perm i = j then (1 : ℝ) else 0 := fun i j => by
    simp [P, PEquiv.toMatrix_apply, eq_comm]
  have hmem : ∀ i, rowPerm E.perm i ∈ borderedRows Z ↔ i ∈ borderedRows Z := by
    rintro (h | i) <;> simp [rowPerm, borderedRows, E.perm_mem]
  -- the rows
  have hrow : ∀ i ∈ borderedRows Z, ∀ v,
      M'.mulVec (E.map v) i = D i * M.mulVec v (rowPerm E.perm i) := by
    rintro (h | i) hi v
    · have hh : h ∈ Z := by simpa [borderedRows] using hi
      simp only [hM, hM', borderedMatrix, SlopeSystem.matrix_mulVec, bordered, extendSlopes,
        rowPerm, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, hD, Function.comp_apply,
        E.num_map h hh, E.den_map h hh]
      ring
    · obtain rfl : i = 1 := by simpa [borderedRows] using hi
      simp [hM, hM', borderedMatrix, SlopeSystem.matrix_mulVec, bordered, extendSlopes, rowPerm, hD,
        hc v]
  have hrow' : ∀ i ∉ borderedRows Z, ∀ v ∈ V,
      M'.mulVec v i = D i * M.mulVec v (rowPerm E.perm i) := by
    rintro (h | i) hi v hv
    · have hh : h ∉ Z := by simpa [borderedRows] using hi
      simp only [hM, hM', borderedMatrix, SlopeSystem.matrix_mulVec, bordered, extendSlopes,
        rowPerm, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, hD, Function.comp_apply,
        E.num_fixed h hh v hv, E.den_fixed h hh v hv]
      ring
    · obtain rfl : i = 0 := by
        have : i ≠ 1 := by simpa [borderedRows] using hi
        omega
      simp [hM, hM', borderedMatrix, SlopeSystem.matrix_mulVec, bordered, extendSlopes, rowPerm, hD,
        E.norm_fixed v hv]
  have hker : ∀ j ∉ borderedRows Z, M⁻¹.mulVec (Pi.single j 1) ∈ V := fun j hj => by
    have hV' : ∀ v ∈ V, ∀ h ∈ borderedRows Z,
        ((S.bordered c).num h).linear v = 0 ∧ ((S.bordered c).den h).linear v = 0 := by
      rintro v hv (h | i) hi
      · exact E.collapsed v hv h (by simpa [borderedRows] using hi)
      · obtain rfl : i = 1 := by simpa [borderedRows] using hi
        simp [bordered, hcV v hv]
    refine (S.bordered c).mem_of_collapsed_rows (borderedRows Z) (u := extendSlopes u) hu V hV'
      (by rw [borderedRows, Finset.card_disjSum, Finset.card_singleton]; omega) fun h hh => ?_
    have := (S.bordered c).matrix_mulVec (extendSlopes u) (M⁻¹.mulVec (Pi.single j 1)) h
    rw [show (S.bordered c).matrix (extendSlopes u) = M from rfl, Matrix.mulVec_mulVec, hinv',
      Matrix.one_mulVec, Pi.single_eq_of_ne (fun e : h = j => hj (e ▸ hh))] at this
    linarith
  have hL : ∀ i j, L i j = (M'.mulVec (E.map (M⁻¹.mulVec (Pi.single j 1)))) i := fun i j => by
    rw [← hR, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp [L, Matrix.mulVec_single, Matrix.mul_assoc]
  have hN : ∀ i j, (Matrix.diagonal D * P) i j = D i * P i j := fun i j => by
    rw [Matrix.diagonal_mul]
  have hMinv : ∀ i j, M.mulVec (M⁻¹.mulVec (Pi.single j 1)) (rowPerm E.perm i) = P i j :=
    fun i j => by
      rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec, hP, Pi.single_apply]
  have hZ : ∀ i ∈ borderedRows Z, ∀ j, L i j = (Matrix.diagonal D * P) i j := fun i hi j => by
    rw [hL, hrow i hi, hMinv, hN]
  have hrest : ∀ i ∉ borderedRows Z, ∀ j ∉ borderedRows Z,
      L i j = (Matrix.diagonal D * P) i j := fun i hi j hj => by
    rw [hL, E.fixed _ (hker j hj), hrow' i hi _ (hker j hj), hMinv, hN]
  have h₁ : ∀ i ∈ borderedRows Z, ∀ j ∉ borderedRows Z, (Matrix.diagonal D * P) i j = 0 :=
    fun i hi j hj => by
      rw [hN, hP, if_neg, mul_zero]
      rintro rfl
      exact hj ((hmem i).2 hi)
  have key : L.det = (Matrix.diagonal D * P).det := by
    rw [Matrix.twoBlockTriangular_det' L (· ∈ borderedRows Z)
        (fun i hi j hj => by rw [hZ i hi j, h₁ i hi j hj]),
      Matrix.twoBlockTriangular_det' (Matrix.diagonal D * P) (· ∈ borderedRows Z) h₁]
    congr 2
    · ext i j
      exact hZ i i.2 j
    · ext i j
      exact hrest i i.2 j j.2
  have hdet : L.det * M.det = M'.det * R.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, Matrix.mul_assoc, hinv, Matrix.mul_one]
  rw [← LinearMap.det_toMatrix', ← hdet, key, Matrix.det_mul, Matrix.det_diagonal, hP',
    Matrix.det_permutation, sign_rowPerm,
    show ∏ i, D i = η * ∏ h, E.sign h by simp [hD, Fintype.prod_sum_type, mul_comm]]

/-- A crossing at which the equations agree is a crossing of both systems. -/
theorem crossing_eq {c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ} {u : H → ℝ}
    (hu : (S.borderedMatrix c u).det ≠ 0)
    (hu' : (S'.borderedMatrix c (u ∘ E.perm)).det ≠ 0)
    (hzero : ∀ h ∈ Z, S'.num h (S.crossing c u) = 0 ∧ S'.den h (S.crossing c u) = 0)
    (hout : ∀ h ∉ Z, S'.num h (S.crossing c u) = E.sign h * S.num (E.perm h) (S.crossing c u) ∧
      S'.den h (S.crossing c u) = E.sign h * S.den (E.perm h) (S.crossing c u))
    (hnorm : S'.norm (S.crossing c u) = S.norm (S.crossing c u)) :
    S'.crossing c (u ∘ E.perm) = S.crossing c u := by
  obtain ⟨⟨hline, hn⟩, hc⟩ := onLine_crossing hu
  refine (eq_crossing hu' ⟨fun h => ?_, by rw [hnorm, hn]⟩ hc).symm
  by_cases hh : h ∈ Z
  · rw [(hzero h hh).1, (hzero h hh).2, mul_zero]
  · rw [(hout h hh).1, (hout h hh).2, hline (E.perm h), Function.comp_apply]
    ring

end Exchange

end Jacobi.Strands.LineSystem

end
