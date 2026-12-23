/-
The projection of an intermediate algebra agrees with the one of the library.
-/
import Canon.Lemmas.Subfactor.Intermediate.Tower
import Canon.Lemmas.Subfactor.MarkovConstant

/-!
# The two descriptions of the projection of an intermediate algebra

For an algebra `Q` between two consecutive levels `T k` and `T (k + 1)` of a Jones tower, the
proofs describe the projection of `Q` by equations (`Subfactor.Intermediate.IsProjection`): it is
an element `g` of `T (k + 2)` with `g * z * e (k + 1) = E z * e (k + 1)` for all `z` in
`T (k + 1)`, where `E` is the expectation onto `Q`.  The library describes it as the orthogonal
projection onto `L²(Q)` in the representation on `L²(T (k + 1))`
(`Subfactor.IsIntermediateProjection`).

## Main results

* `Published.Links.IntermediateProjection.isProjection_iff`: the two descriptions are equivalent
  for every `Q` with a finite basis over `T k`.
* `Published.Links.IntermediateProjection.isProjection_iff_of_isIntermediateTower`: they are
  equivalent for every algebra of every intermediate tower.
-/

open scoped ENNReal

namespace Published.Links.IntermediateProjection

open Subfactor Subfactor.Intermediate VonNeumannAlgebra

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N P M : VonNeumannAlgebra H} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Q : ℕ → StarSubalgebra ℂ B}
  {f : ℕ → B}

/-- In a Jones tower, let `Q` be an algebra between `T k` and `T (k + 1)` with a finite basis over
`T k`. Then the element `g` satisfies the equations of `Subfactor.Intermediate.IsProjection`
exactly when it is the orthogonal projection onto `L²(Q)`, as in
`Subfactor.IsIntermediateProjection`. -/
theorem isProjection_iff (hJ : IsJonesTower N M T e tr) {k n : ℕ} {Q : StarSubalgebra ℂ B}
    {a b : Fin n → B} (hQ : IsBasis T tr k Q a b) (g : B) :
    IsProjection T e tr k Q g ↔
      IsIntermediateProjection (T k) Q (T (k + 1)) (e (k + 1)) g tr :=
  (isProjection_iff_isIntermediateProjection hJ.isAlgebraic (hJ.isJonesProjection k)
    (hJ.adjoin_level_eq k) hQ).symm

/-- The indices of the two halves of a finite-index inclusion of factors of type II₁ are finite
and positive. -/
theorem exists_jonesIndex_eq (hP : P.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M)
    (hJ : IsJonesTower N M T e tr) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ jonesIndex N P = ENNReal.ofReal (b ^ 2) ∧
      jonesIndex P M = ENNReal.ofReal (a ^ 2) := by
  obtain ⟨τ, hτ⟩ := hJ.isIIOneFactor_snd.2.2
  have hmul := jonesIndex_mul_of_basis
    (fun _ _ _ _ hM' hle hτ' hne => exists_isQuasiBasis_of_jonesIndex_ne_top hM' hle hτ' hne)
    hJ.isIIOneFactor_fst.1 hP.1 hJ.isIIOneFactor_snd.1 hNP hPM hτ
  have hpos := hJ.toReal_jonesIndex_pos
  have h0 : jonesIndex N M ≠ 0 := fun h => by simp [h] at hpos
  have htop := hJ.index_ne_top
  rw [hmul] at h0 htop
  have hP0 := left_ne_zero_of_mul h0
  have hN0 := right_ne_zero_of_mul h0
  have hPt : jonesIndex P M ≠ ⊤ := fun h => htop (by rw [h, ENNReal.top_mul hN0])
  have hNt : jonesIndex N P ≠ ⊤ := fun h => htop (by rw [h, ENNReal.mul_top hP0])
  refine ⟨√(jonesIndex P M).toReal, √(jonesIndex N P).toReal,
    Real.sqrt_pos.2 (ENNReal.toReal_pos hP0 hPt), Real.sqrt_pos.2 (ENNReal.toReal_pos hN0 hNt),
    ?_, ?_⟩
  · rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hNt]
  · rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hPt]

/-- For every intermediate tower `Q`, `f` of factors `N ⊆ P ⊆ M` of type II₁ and every level `k`,
the element `g` satisfies the equations of `Subfactor.Intermediate.IsProjection` for `Q k` exactly
when it is the orthogonal projection onto `L²(Q k)`, as in `Subfactor.IsIntermediateProjection`. -/
theorem isProjection_iff_of_isIntermediateTower (hI : IsIntermediateTower N P M T e tr Q f)
    (k : ℕ) (g : B) :
    IsProjection T e tr k (Q k) g ↔
      IsIntermediateProjection (T k) (Q k) (T (k + 1)) (e (k + 1)) g tr := by
  obtain ⟨hJ, hP, hNP, hPM, -⟩ := id hI
  obtain ⟨a, b, ha, hb, hPN, hMP⟩ := exists_jonesIndex_eq hP hNP hPM hJ
  obtain ⟨ρ, hs, -⟩ := exists_isSequence_of_isIntermediateTower hP ha hb hPN hMP hJ hI
  exact (isProjection_step hJ (hs.intermediate k) g).symm

end Published.Links.IntermediateProjection
