/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FixedPointFibre
import Canon.OblomkovRozansky.KoszulMatrices

/-!
# The equations of the unit in one column

If the entries of `X̃` and of `u` below the diagonal all stand in the first column of a Koszul
matrix, the weights of its generators are determined.  On two strands the even eigenvalues at the
origin then differ from those of the unit, so no twist of such a factorization is the unit.

## Main results

* `FurtherTheory.card_transitionRoots`: the number of rows of `u`.
* `FurtherTheory.weight_eq_unitRowWeight`: the weights are determined.
* `FurtherTheory.isEmpty_iso_twist_unit`: on two strands no twist is the unit.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky

namespace FurtherTheory

open OblomkovRozansky.ClassesDistinct

variable {n : ℕ}

/-- The number of equations of the unit that are entries of `u`. -/
theorem card_transitionRoots (n : ℕ) :
    (Finset.univ.filter fun k : Root n 2 => k.copy = 1).card = n * (n - 1) / 2 := by
  rw [← lowerCount, ← card_framedRoots]
  exact Finset.card_bij' (fun k _ => ⟨0, k.row, k.col, k.row_lt_col⟩)
    (fun k _ => ⟨1, k.row, k.col, k.row_lt_col⟩) (fun _ _ => mem_framedRoots.2 rfl)
    (fun _ _ => by simp) (fun k hk => Root.ext (Finset.mem_filter.1 hk).2.symm rfl rfl)
    fun k hk => Root.ext (mem_framedRoots.1 hk).symm rfl rfl

/-- No equation of the unit vanishes everywhere. -/
theorem exists_unitRow_ne_zero (k : Root n 2) : ∃ z, unitRow k z ≠ 0 := by
  have hk : k.col ≠ k.row := k.row_lt_col.ne'
  by_cases h : k.copy = 0
  · refine ⟨(⟨Matrix.single k.col k.row 1, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩ :
      ConfigPoint n 2), ?_⟩
    simp [unitRow, h, framedX]
  · refine ⟨(⟨0, ![1, Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection k.col k.row 1)
      (by simp [Matrix.det_transvection_of_ne _ _ hk])], fun _ => 0, fun _ _ _ _ => rfl⟩ :
      ConfigPoint n 2), ?_⟩
    simp [unitRow, h, transition, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.transvection, hk]

/-- The weights of the generators of a Koszul matrix with the equations of the unit in the first
column. -/
theorem weight_eq_unitRowWeight {b : Root n 2 → (configurationSpace n 2).Point → ℂ}
    {χ : Root n 2 → StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ}
    {Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (P : KoszulPresentation unitRow b (weightAction χ) Y) (k : Root n 2) :
    χ k = unitRowWeight k := by
  obtain ⟨z, hz⟩ := exists_unitRow_ne_zero k
  funext s
  have h := (P.column_smul s k z).1
  rw [hasWeight_unitRow k s z] at h
  have h1 := mul_right_cancel₀ hz h
  rw [← congrFun (coe_unitRowCharacter k) s]
  refine Units.ext (inv_injective (mul_left_cancel₀ s.2.2.2.ne_zero (h1.symm.trans ?_)))
  simp

/-- The element `λ = 2`, `μ = 3` of `T_sc`. -/
def scalingElement : StrongGroup (GL (Fin 2) ℂ) 2 2 :=
  (1, 1, Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero)

theorem scalingElement_smul :
    strongIncl (GL (Fin 2) ℂ) 2 2 scalingElement • twoStrandOrigin = twoStrandOrigin := by
  show strongIncl (GL (Fin 2) ℂ) 2 2 scalingElement •
      (⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩ : ConfigPoint 2 2) = _
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · rw [smul_X]; simp [twoStrandOrigin]
  · rw [smul_g]; simp [scalingElement, twoStrandOrigin, strongIncl]
  · rw [smul_Y]; simp [twoStrandOrigin]

/-- On two strands, if the equations of the unit stand in the first column, no twist gives the
unit. -/
theorem isEmpty_iso_twist_unit {b : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
    {χ : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ}
    {Y : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (P : KoszulPresentation unitRow b (weightAction χ) Y)
    {ψ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}
    (hψ : (fun h => (ψ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2) :
    IsEmpty ((Quotient.functor (homotopic (S := configurationSpace 2 2) (F := potential 2))).obj
        ((characterTwist ψ hψ).obj Y) ≅
      (Quotient.functor homotopic).obj (unitMatrixFactorization 2)) := by
  refine ⟨fun i => ?_⟩
  obtain rfl : χ = unitRowWeight := funext fun k => weight_eq_unitRowWeight P k
  obtain ⟨β, Q, -⟩ := hasUnitMatrix_unitMatrixFactorization 2
  have hk : ∀ k : Root 2 2, k.copy = 0 ∨ k.copy = 1 := by decide
  have hu : transition twoStrandOrigin = 1 ∧ framedX twoStrandOrigin = 0 := by
    constructor <;> simp [transition, framedX, twoStrandOrigin]
  have hY : Y.diff ∅ twoStrandOrigin = 0 := P.diff_eq_zero
    (fun k => by simp [unitRow, hu, k.row_lt_col.ne'])
    fun k => (P.column_eq_zero scalingElement_smul k).2 fun h => by
      have h' := congrArg Units.val h
      rcases hk k with h | h <;> simp [unitRowWeight, h, scalingElement] at h' <;> norm_num at h'
  have hU : (unitMatrixFactorization 2).diff ∅ twoStrandOrigin = 0 := Q.diff_eq_zero
    (fun k => (Q.column_eq_zero scalingElement_smul k).1 fun h => by
      have h' := congrArg Units.val h
      rcases hk k with h | h <;> simp [unitWeight, h, scalingElement] at h' <;> norm_num at h')
    fun k => by
      rcases hk k with h | h
      · refine (Q.column_eq_zero scalingElement_smul k).2 fun h0 => ?_
        have h' := congrArg Units.val h0
        simp [unitWeight, h, scalingElement] at h'
        norm_num at h'
      · simp [h, hu, k.row_lt_col.ne']
  obtain ⟨φ, hφs, hφ⟩ := exists_equiv_of_iso i (z := twoStrandOrigin) hY hU
  obtain ⟨e, -, he, hsign, -⟩ := P.exists_basis ∅
  let g := strongIncl (GL (Fin 2) ℂ) 2 2 scalingElement
  have key : ∀ A : Finset (Root 2 2), Even A.card →
      (ψ g : ℂ) * (∏ k ∈ A, (unitRowWeight k scalingElement : ℂ))⁻¹ = 1 ∨
        (ψ g : ℂ) * (∏ k ∈ A, (unitRowWeight k scalingElement : ℂ))⁻¹ = 1 / 4 := fun A hA => by
    have hr : ((characterTwist ψ hψ).obj Y).rep g (e A) =
        ((ψ g : ℂ) * (∏ k ∈ A, (unitRowWeight k scalingElement : ℂ))⁻¹) • e A := by
      refine (congrArg ((ψ g : ℂ) • ·) (he g A)).trans ?_
      rw [mul_smul]
      congr 2
      simp [g, strongProj_strongIncl]
    obtain ⟨B, hB, h⟩ := Q.exists_even_prod (h := g) (v := φ (e A))
      (φ.map_ne_zero_iff.2 (e.ne_zero A))
      ((hφs (e A)).symm.trans (congrArg φ ((hsign A).trans (by simp [hA.neg_one_pow]))))
      ((hφ scalingElement scalingElement_smul (e A)).symm.trans
        ((congrArg φ hr).trans (map_smul φ _ _)))
    rw [← h, strongProj_strongIncl]
    rcases rootSets_two B with rfl | rfl | rfl | rfl
    · simp
    · simp at hB
    · simp at hB
    · right
      rw [Finset.prod_pair (by decide)]
      simp [unitWeight, scalingElement]
      norm_num
  have h0 := key ∅ (by simp)
  have h1 := key {⟨0, 0, 1, Fin.zero_lt_one⟩, ⟨1, 0, 1, Fin.zero_lt_one⟩} (by decide)
  rw [Finset.prod_pair (by decide)] at h1
  simp [unitRowWeight, scalingElement] at h0 h1
  rcases h0 with h0 | h0 <;> rw [h0] at h1 <;> norm_num at h1

end FurtherTheory

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
