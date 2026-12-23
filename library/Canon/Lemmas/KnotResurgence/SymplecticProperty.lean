/-
The symplectic property of Neumann–Zagier data.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.Lemmas.SpineCalculus.NeumannZagier.EdgeRowRank

/-!
# The symplectic property of Neumann–Zagier data

Matrices read off from a one-cusped ideal triangulation and a peripheral simple closed curve form
the upper half of a symplectic matrix, after Neumann and Zagier: `A Bᵀ` is symmetric and the rows
of `(A B)` are independent.  Both are here consequences for every `NeumannZagierDatum`.

## Main results

* `NeumannZagierDatum.mul_transpose_eq`: `A Bᵀ = B Aᵀ`.
* `NeumannZagierDatum.full_rank`: the rows of `(A B)` are independent.
-/

noncomputable section

open Finset Matrix

namespace TuraevViro

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The flux of a cusp loop is the flux defining its peripheral class. -/
theorem CuspLoop.flux_eq_loopFlux (L : T.CuspLoop) : L.flux = SpineCalculus.loopFlux L := by
  classical
  funext t a b
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [SpineCalculus.exitSide, SpineCalculus.entrySide]

/-- A peripheral simple closed curve has a nonzero class. -/
theorem CuspLoop.IsPeripheralCurve.loopClass_ne_zero {L : T.CuspLoop} (h : L.IsPeripheralCurve) :
    SpineCalculus.loopClass L ≠ 0 := fun h0 =>
  h.2 <| L.flux_eq_loopFlux ▸ AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h0)

/-- Numbered by the tetrahedra, rows read off from a triangulation are its Neumann–Zagier
matrices for the standard choice of quad types. -/
theorem HasNeumannZagierRows.exists_eq_neumannZagier {ι : Type*} {tet : ι ≃ T.Tet}
    {L : T.CuspLoop} {A B : Matrix ι ι ℤ} {ν : ι → ℤ}
    (h : T.HasNeumannZagierRows tet L A B ν) :
    ∃ (e : T.Tet ≃ T.Edge) (t₀ : T.Tet),
      A = (SpineCalculus.neumannZagierA T 0 e t₀ L).submatrix tet tet ∧
        B = (SpineCalculus.neumannZagierB T 0 e t₀ L).submatrix tet tet := by
  obtain ⟨e, i₀, h⟩ := h
  refine ⟨tet.symm.trans e, tet i₀, ?_⟩
  have hrow : ∀ i j k, T.gluingMatrix (tet.symm.trans e)
      ⟨fun _ : Unit => tet i₀, Function.injective_of_subsingleton _⟩ (fun _ => L) k (tet i)
        (tet j) =
          SpineCalculus.NeumannZagier.gluingRow (tet.symm.trans e) (tet i₀) L (tet i) (tet j) k :=
    fun _ _ _ => rfl
  constructor <;> ext i j <;>
    by_cases hi : i = i₀
  · obtain ⟨h, -⟩ := (h i).2 hi
    simp [SpineCalculus.neumannZagierA, SpineCalculus.shapeIncidence, hrow, hi,
      SpineCalculus.NeumannZagier.gluingRow_self, ← (h j).1]
  · obtain ⟨h, -⟩ := (h i).1 hi
    simp [SpineCalculus.neumannZagierA, SpineCalculus.shapeIncidence, hrow,
      SpineCalculus.NeumannZagier.gluingRow_of_ne _ L (tet.injective.ne hi), ← (h j).1]
  · obtain ⟨h, -⟩ := (h i).2 hi
    simp [SpineCalculus.neumannZagierB, SpineCalculus.shapeIncidence, hrow, hi,
      SpineCalculus.NeumannZagier.gluingRow_self, ← (h j).2]
  · obtain ⟨h, -⟩ := (h i).1 hi
    simp [SpineCalculus.neumannZagierB, SpineCalculus.shapeIncidence, hrow,
      SpineCalculus.NeumannZagier.gluingRow_of_ne _ L (tet.injective.ne hi), ← (h j).2]

end GluedTetrahedra

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℤ} {ν : ι → ℤ}

/-- Matrices read off from a one-cusped triangulation have `A Bᵀ` symmetric. -/
theorem IsAttachedToTriangulation.mul_transpose_eq (h : IsAttachedToTriangulation A B ν) :
    A * Bᵀ = B * Aᵀ := by
  obtain ⟨M, _, T, tet, L, hT, -, hR⟩ := h
  obtain ⟨e, t₀, hA, hB⟩ := hR.exists_eq_neumannZagier
  have hs := SpineCalculus.NeumannZagier.isSymm_neumannZagier hT.1 0 e t₀ L
  rw [hA, hB, transpose_submatrix, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    ← hs.eq, transpose_mul, transpose_transpose]

/-- Matrices read off from a one-cusped triangulation and an essential curve have independent
rows. -/
theorem IsAttachedToTriangulation.eq_zero_of_vecMul_eq_zero (h : IsAttachedToTriangulation A B ν)
    {v : ι → ℤ} (hA₀ : v ᵥ* A = 0) (hB₀ : v ᵥ* B = 0) : v = 0 := by
  obtain ⟨M, _, T, tet, L, hT, hL, hR⟩ := h
  obtain ⟨e, t₀, hA, hB⟩ := hR.exists_eq_neumannZagier
  rw [hA, submatrix_vecMul_equiv] at hA₀
  rw [hB, submatrix_vecMul_equiv] at hB₀
  have hz : v ∘ tet.symm = 0 := SpineCalculus.NeumannZagier.vecMul_neumannZagier_injective hT 0 e
    t₀ L hL.loopClass_ne_zero _ (by
      rw [vecMul_fromCols]
      funext s
      rcases s with t | t
      · simpa using congrFun hA₀ (tet.symm t)
      · simpa using congrFun hB₀ (tet.symm t))
  funext i
  simpa using congrFun hz (tet i)

end TuraevViro

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- **Neumann–Zagier**: `A Bᵀ` is symmetric. -/
theorem mul_transpose_eq : D.A * D.B.transpose = D.B * D.A.transpose :=
  D.attached.mul_transpose_eq

/-- **Neumann–Zagier**: the rows of `(A B)` are independent. -/
theorem full_rank (v : ι → ℤ) (hA : v ᵥ* D.A = 0) (hB : v ᵥ* D.B = 0) : v = 0 :=
  D.attached.eq_zero_of_vecMul_eq_zero hA hB

end NeumannZagierDatum

end
