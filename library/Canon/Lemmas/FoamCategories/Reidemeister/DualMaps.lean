/-
Maps between state spaces that are dual to each other.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.StepDual
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiSquare
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCycle

/-!
# Dual maps of state spaces

Two maps between the state spaces of two webs, one each way, are dual if their matrices on the
colourings are transposed to each other up to factors of the coloured webs.  The maps of a step and
of the step back are dual.  So an equation between chains of steps holds as well for the chains read
backwards.

* `FoamCat.IsDual`: dual maps.
* `FoamCat.IsDual.comp`, `FoamCat.IsDual.unique`: they compose, and one determines the other.
* `FoamCat.isDual_step`, `FoamCat.isDual_riseMap`: steps and membranes at a crossing.
-/

open GlFoam GlFoam.DrawnDiagram LinkPoly.FoamEvaluation

namespace FoamCat

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

/-- The matrices of the two maps on the colourings are transposed to each other up to the factors
of the coloured webs. -/
def IsDual (φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ')
    (ψ : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ) : Prop :=
  ∃ B B', HasColourBlock φ B ∧ HasColourBlock ψ B' ∧
    ∀ γ γ', B' γ' γ * dualFactor N Γ' γ'.1 = B γ γ' * dualFactor N Γ γ.1

namespace IsDual

/-- Duality is mutual. -/
theorem symm {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    {ψ : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ} (h : IsDual φ ψ) : IsDual ψ φ :=
  let ⟨B, B', hB, hB', e⟩ := h
  ⟨B', B, hB', hB, fun γ' γ => (e γ γ').symm⟩

/-- Chains read backwards are dual. -/
theorem comp {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    {ψ : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ}
    {φ' : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ''}
    {ψ' : StateSpace N ℤ Γ'' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'} (h' : IsDual φ' ψ')
    (h : IsDual φ ψ) : IsDual (φ'.comp φ) (ψ.comp ψ') := by
  obtain ⟨B, C, hB, hC, e⟩ := h
  obtain ⟨B', C', hB', hC', e'⟩ := h'
  refine ⟨B * B', C' * C, hB.comp hB', hC'.comp hC, fun γ γ'' => ?_⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  linear_combination C μ γ * e' μ γ'' + B' μ γ'' * e γ μ

/-- **One map determines its dual.** -/
theorem unique {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    {ψ ψ' : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ} (h : IsDual φ ψ)
    (h' : IsDual φ ψ') (hΓ : HasIntegralSplitting N Γ) (hΓ' : IsDualWeb N Γ') : ψ = ψ' := by
  obtain ⟨B, C, hB, hC, e⟩ := h
  obtain ⟨B', C', hB', hC', e'⟩ := h'
  obtain rfl := hB.eq_matrix hB' hΓ hΓ'
  obtain rfl : C = C' := Matrix.ext fun γ' γ =>
    mul_right_cancel₀ (dualFactor_ne_zero γ'.1) ((e γ γ').trans (e' γ γ').symm)
  exact hC.unique hC'

end IsDual

/-- **A step and the step back are dual.** -/
theorem isDual_step {n : ℕ} [NeZero n] {m : ℕ} {P : Fin n → ℝ × ℝ} {left : Bool}
    (hs : IsCycleStep Γ Γ' m P left) (e : HasExits Γ Γ' P) (hΓ : IsDualWeb N Γ)
    (hΓ' : IsDualWeb N Γ') (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) :
    IsDual ((hs.slab D).map hΓ hΓ') ((hs.symm.slab D).map hΓ' hΓ) :=
  ⟨_, _, SlabFoam.hasColourBlock_map _ _ _, SlabFoam.hasColourBlock_map _ _ _, fun γ γ' =>
    colourMatrix_symm_mul_dualFactor hs e hΓ.isFillable hΓ'.isFillable D γ.1 γ'.1⟩

/-- **The membranes at a crossing, up and down, are dual.** -/
theorem isDual_riseMap {D : DrawnDiagram} {r r' : D.State} {c : Fin D.numCrossings}
    (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = r c + 1) :
    IsDual (riseMap N hne hc) (fallMap N hne hc) := by
  have hsq := D.isSquareStep_resolution hne hc
  obtain ⟨left, k⟩ := hsq.exists_isCycleStep
  have hv : ∀ l, D.IsValidPiece (.inr (c, l)) := fun l e h => nomatch h
  have ex : HasExits (D.resolution r) (D.resolution r')
      ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] :=
    hasExits_pieceWeb (D.isThinning_pieceThickness r) (D.isThinning_pieceThickness r') (i := 0)
      (j := 3) (hv 4) (hv 3) (by simp [pieceTail, pieceHead, ladderSource, ladderTarget])
      (by simp [pieceTail, pieceHead, ladderSource, ladderTarget])
  have e₁ := k.colourMatrix_membrane (N := N) hsq (fun _ _ => rfl) ex
  have hrev : ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∘ Fin.rev =
      ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] := by
    funext j
    fin_cases j <;> rfl
  have e₂ := k.symm.colourMatrix_membrane (N := N) (D.isSquareStep_resolution_symm hne hc)
    (fun _ _ => by rw [hrev]) (hasExits_symm ex)
  have b₁ := SlabFoam.hasColourBlock_map (N := N) (FoamBetween.membrane hsq).toSlab
    (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r')
  have b₂ := SlabFoam.hasColourBlock_map (N := N)
    (FoamBetween.membrane (D.isSquareStep_resolution_symm hne hc)).toSlab
    (D.isDualWeb_resolution N r') (D.isDualWeb_resolution N r)
  rw [SlabFoam.map_toSlab, e₁] at b₁
  rw [SlabFoam.map_toSlab, e₂] at b₂
  exact ⟨_, _, b₁, b₂, fun γ γ' => colourMatrix_symm_mul_dualFactor k ex
    (D.isDualWeb_resolution N r).isFillable (D.isDualWeb_resolution N r').isFillable 1 γ.1 γ'.1⟩

end FoamCat
