/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.OblomkovRozansky.Shift
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Value
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.OddEigenvalues

/-!
# The matrix `[g₂₁ | β]` at the origin

The point `X = 0`, `g = 1`, `Y = 0` of the reduced space of two strands is fixed by the diagonal
matrices.  There the differential of a factorization with the matrix `[g₂₁ | β]` vanishes, and the
diagonal matrices fix the even vectors and multiply the odd ones by the weight of `g₂₁`.

## Main definitions

* `FurtherTheory.originPoint`: the point.

## Main results

* `FurtherTheory.diff_originPoint`: the differential vanishes.
* `FurtherTheory.eq_one_of_even`, `FurtherTheory.rep_odd_originPoint`: the weights of the vectors.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization EquivariantFactorization OblomkovRozansky

namespace FurtherTheory

/-- The point `X = 0`, `g = 1`, `Y = 0`. -/
def originPoint (n : ℕ) : (reducedSpace n).Point :=
  ReducedPoint.mk 0 1 0 (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- A diagonal matrix, the same in both copies, and the two scalings. -/
def diagonalElement {n : ℕ} (c : Fin n → ℂˣ) (t : ℂˣ × ℂˣ) : StrongGroup Unit n 2 :=
  ((), fun _ => c, t)

theorem diagonalElement_smul {n : ℕ} (c : Fin n → ℂˣ) (t : ℂˣ × ℂˣ) :
    strongIncl Unit n 2 (diagonalElement c t) • originPoint n = originPoint n := by
  refine ReducedPoint.ext ((ReducedPoint.smul_X _ _).trans ?_) ((ReducedPoint.smul_g _ _).trans ?_)
    ((ReducedPoint.smul_Y _ _).trans ?_)
  · show _ • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _) = 0
    simp
  · show ((borelDiag c : borelSubgroup n) : GL (Fin n) ℂ) * 1 * (borelDiag c : GL (Fin n) ℂ)⁻¹ = 1
    simp
  · show _ • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _) = 0
    simp

variable {A B : Root 2 1 → (reducedSpace 2).Point → ℂ} {w : Root 2 1 → StrongGroup Unit 2 2 → ℂˣ}
  {K : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z}
  (P : KoszulPresentation A B (weightAction w) K) (hA : ∀ k, A k = lowerG k)

include P hA

theorem weight_diagonalElement (k : Root 2 1) (c : Fin 2 → ℂˣ) (t : ℂˣ × ℂˣ) :
    (w k (diagonalElement c t) : ℂ)⁻¹ = c k.col / c k.row / t.2 := by
  obtain ⟨z, hz⟩ := exists_lowerG_ne_zero (A := ∅) (fun _ h => absurd h (Finset.notMem_empty _))
    (Finset.notMem_empty k)
  have h := (P.column_smul (diagonalElement c t) k z.1).1
  rw [hA, hasWeight_lowerG] at h
  have h1 := mul_right_cancel₀ hz h
  have ht : (t.2 : ℂ) ≠ 0 := t.2.ne_zero
  rw [eq_div_iff ht, mul_comm]
  refine h1.symm.trans ?_
  simp [lowerCharacter, diagonalElement, copyEntry, strongIncl, div_eq_mul_inv]

/-- The differential vanishes. -/
theorem diff_originPoint : K.diff ∅ (originPoint 2) = 0 := by
  refine P.diff_eq_zero (fun k => ?_) fun k => ?_
  · rw [hA]
    exact Matrix.one_apply_ne k.row_lt_col.ne'
  · refine (P.column_eq_zero (diagonalElement_smul 1 (1, Units.mk0 2 two_ne_zero)) k).2 fun h => ?_
    have h1 := weight_diagonalElement P hA k 1 (1, Units.mk0 2 two_ne_zero)
    have h2 := congrArg Units.val (eq_inv_of_mul_eq_one_right h)
    rw [h2] at h1
    norm_num [diagonalElement] at h1

omit hA in
/-- The diagonal matrices fix the even vectors. -/
theorem eq_one_of_even {v : K.carrier} (hv : v ≠ 0) (hs : K.sign v = v) {s : StrongGroup Unit 2 2}
    {d : ℂ} (hd : K.rep (strongIncl Unit 2 2 s) v = d • v) : d = 1 := by
  obtain ⟨T, hT, h⟩ := P.exists_even_prod hv hs hd
  obtain rfl := (by decide : ∀ T : Finset (Root 2 1), Even T.card → T = ∅) T hT
  exact h.symm

/-- They multiply the odd vectors by the weight of `g₂₁`. -/
theorem rep_odd_originPoint {v : K.carrier} (hv : K.sign v = -v) (c : Fin 2 → ℂˣ) (t : ℂˣ × ℂˣ) :
    K.rep (strongIncl Unit 2 2 (diagonalElement c t)) v = (c 1 / c 0 / t.2 : ℂ) • v := by
  refine P.rep_odd (fun T hT => ?_) hv
  obtain rfl := (by decide : ∀ T : Finset (Root 2 1), ¬Even T.card → T = {⟨0, 0, 1, zero_lt_one⟩})
    T hT
  rw [Finset.prod_singleton]
  exact weight_diagonalElement P hA _ c t

/-- A twist of such a factorization is determined by the values of the character at the diagonal
matrices. -/
theorem eq_of_twist_iso {χ ψ : EquivGroup Unit 2 2 →* ℂˣ} {hχ hψ}
    (f : (Quotient.functor homotopic).obj ((characterTwist χ hχ).obj K) ≅
      (Quotient.functor homotopic).obj ((characterTwist ψ hψ).obj K)) (c : Fin 2 → ℂˣ) :
    χ (strongIncl Unit 2 2 (diagonalElement c 1)) =
      ψ (strongIncl Unit 2 2 (diagonalElement c 1)) := by
  have hd := diff_originPoint P hA
  let s := strongIncl Unit 2 2 (diagonalElement c 1)
  obtain ⟨φ, hs, hr⟩ : ∃ φ : K.carrier ≃ₗ[ℂ] K.carrier, (∀ v, φ (K.sign v) = K.sign (φ v)) ∧
      ∀ v, φ ((χ s : ℂ) • K.rep s v) = (ψ s : ℂ) • K.rep s (φ v) := by
    obtain ⟨φ, hs, hr⟩ := exists_equiv_of_iso (X := (characterTwist χ hχ).obj K)
      (Y := (characterTwist ψ hψ).obj K) f hd hd
    exact ⟨φ, hs, hr _ (diagonalElement_smul c 1)⟩
  have h := hr (P.gens 1)
  rw [P.rep_gens, map_one, map_smul] at h
  have h1 := eq_one_of_even P (φ.map_ne_zero_iff.2 (P.gens.map_ne_zero_iff.2 one_ne_zero))
    (by rw [← hs, P.sign_gens, map_one]) (s := diagonalElement c 1) (d := (ψ s : ℂ)⁻¹ * χ s)
      (by rw [mul_smul, h, inv_smul_smul₀ (ψ s).ne_zero])
  exact Units.ext ((inv_mul_eq_one₀ (ψ s).ne_zero).1 h1).symm

/-- A twist with the other parity has another matrix. -/
theorem isEmpty_shift_iso {A' B' : Root 2 1 → (reducedSpace 2).Point → ℂ}
    {w' : Root 2 1 → StrongGroup Unit 2 2 → ℂˣ}
    {K' : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z}
    (P' : KoszulPresentation A' B' (weightAction w') K') (hA' : ∀ k, A' k = lowerG k)
    {χ : EquivGroup Unit 2 2 →* ℂˣ} (hχ) :
    IsEmpty ((Quotient.functor homotopic).obj ((shiftParity 1).obj ((characterTwist χ hχ).obj K')) ≅
      (Quotient.functor homotopic).obj K) := by
  refine ⟨fun f => ?_⟩
  have hd' := diff_originPoint P' hA'
  let c : Fin 2 → ℂˣ := ![1, Units.mk0 2 two_ne_zero]
  let s := strongIncl Unit 2 2 (diagonalElement c 1)
  obtain ⟨φ, hs, hr⟩ : ∃ φ : K'.carrier ≃ₗ[ℂ] K.carrier,
      (∀ v, φ ((-1 : ℂ) ^ 1 • K'.sign v) = K.sign (φ v)) ∧
      ∀ v, φ ((χ s : ℂ) • K'.rep s v) = K.rep s (φ v) := by
    obtain ⟨φ, hs, hr⟩ := exists_equiv_of_iso
      (X := (shiftParity 1).obj ((characterTwist χ hχ).obj K')) f hd' (diff_originPoint P hA)
    exact ⟨φ, hs, hr _ (diagonalElement_smul c 1)⟩
  -- the vector `1` is odd now, and the generator even
  have h1 : (χ s : ℂ) = 2 := by
    have h := hr (P'.gens 1)
    rw [P'.rep_gens, map_one, map_smul, rep_odd_originPoint P hA
      (by rw [← hs, P'.sign_gens, map_one, pow_one, neg_one_smul, map_neg]) c 1] at h
    simpa [c] using smul_left_injective ℂ
      (φ.map_ne_zero_iff.2 (P'.gens.map_ne_zero_iff.2 one_ne_zero)) h
  have h2 : (χ s : ℂ) * 2 = 1 := by
    have hθ : K'.sign (P'.gens (ExteriorAlgebra.ι ℂ 1)) = -P'.gens (ExteriorAlgebra.ι ℂ 1) := by
      rw [P'.sign_gens, CliffordAlgebra.involute_ι, map_neg]
    have h := hr (P'.gens (ExteriorAlgebra.ι ℂ 1))
    rw [rep_odd_originPoint P' hA' hθ c 1, smul_smul, map_smul] at h
    refine eq_one_of_even P (φ.map_ne_zero_iff.2 (P'.gens.map_ne_zero_iff.2 ?_)) ?_
      (s := diagonalElement c 1) (h.symm.trans (by simp [c]))
    · exact (ExteriorAlgebra.ι_eq_zero_iff _).not.2 fun h0 =>
        one_ne_zero (congrFun h0 ⟨0, 0, 1, zero_lt_one⟩)
    · rw [← hs, hθ, pow_one, neg_one_smul, neg_neg]
  norm_num [h1] at h2

end FurtherTheory
