/-
The operators of the torus are diagonal along the images of a circle.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.InnerPair
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.OffCut
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Operator
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.QuarterDisc
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.TurnedShift

/-!
# The operators of the torus along a turned circle

The disc and the half translation from which the operators of the torus are made keep the images of
the circle `x₀ = 0` under the quarter turns.  So the operators are diagonal on the lines of these
circles.

## Main results

* `LevelVacua.exists_shiftOperator_eq_smul`: the vectors of one line are eigenvectors.
-/

noncomputable section

open BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)
  {κ : CapModel} {φ : CapChart (circleTorus ∅)} {m : (circleTorus {1 / 2}).points} {c : _}
  {G : ((circleTorus {1 / 2}).union (κ.sphere innerPair)).Glueing (sumInl _ _ m)
    (sumInr _ _ (κ.point innerPair)) c (circleTorus {1 / 4, 3 / 4})}

/-- **The operator is diagonal** on the components along the images of the seam under the
quarter turns. -/
theorem exists_shiftOperator_eq_smul {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : A = quarterTurn ∨ A = quarterTurn⁻¹)
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 1 x)) (hG : G.collapse = φ.collapse κ)
    {l l' : (κ.sphere innerPair).points → Λ} {f g : ℝ → Λ}
    (h : IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ l) (Z := circleLabeled _ f) G)
    (h' : IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ l') (Z := circleLabeled _ g) G)
    (h₁ : g (1 / 4) = f (3 / 4)) (h₂ : g (3 / 4) = f (1 / 4)) (t : V.obj (Labeled.mk _ l))
    (τ : Module.Dual ℂ (V.obj (Labeled.mk _ l'))) (hM) {μ : Λ}
    {y : V.obj (circleLabeled {1 / 2} fun _ => LabelSet.one)}
    (hy : ∀ ν, ν ≠ μ → cutComponent V (turnedCut A {1 / 2} hM) (fun _ => LabelSet.one) ν y = 0) :
    ∃ c : ℂ, shiftOperator V h h' h₁ h₂ t τ y = c • y := by
  by_cases h0 : y = 0
  · exact ⟨0, by rw [h0, map_zero, smul_zero]⟩
  by_cases ht : t = 0
  · refine ⟨0, ?_⟩
    subst ht
    simp [shiftOperator]
  have hd : ∀ x, FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x) ∉ Set.range seam := fun x => hφ x ▸
    matrixDiffeo_squareChart_notMem (hA.symm.imp (fun h => by rw [h, inv_inv])
      fun h => by rw [h]) 1 x
  have hp := mem_points_circleTorus_iff_innerPair hφ
  have hM' : ∀ t ∈ ({1 / 4, 3 / 4} : Finset ℝ),
      FlatTorus.matrixDiffeo A⁻¹ (FlatTorus.proj !₂[t, 1 / 2]) ∉ Set.range seam := fun t ht => by
    obtain ⟨x, -, hx⟩ := (hp _).1 (mem_points_circleTorus.2 ⟨t, ht, rfl⟩)
    exact hx ▸ hd x
  refine exists_eq_smul_of_cutComponent (finrank_source_turnedCut V A hM μ) hy (fun ν hν => ?_) h0
  have hz := cutComponent_rTensor_pairComponent V one_pos hφ hd hG
    (fun x hx => (norm_lt_of_mem_innerPair hx).1) hp h' hM hM'
    (cutComponent_halfShiftHom V hA hM' h₁ h₂
      ((cutComponent_pairEmbedding_eq_zero_iff V one_pos hφ hd hG
        (fun x hx => (norm_lt_of_mem_innerPair hx).1) hp h hM hM' ν y ht).2 (hy ν hν)))
  have hr (w) : cutComponent V (turnedCut A {1 / 2} hM) (fun _ => LabelSet.one) ν
      (TensorProduct.rid ℂ _ (τ.lTensor _ w)) = TensorProduct.rid ℂ _ (τ.lTensor _
        ((cutComponent V (turnedCut A {1 / 2} hM) (fun _ => LabelSet.one) ν).rTensor _ w)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp
    | add v w hv hw => simp only [map_add, hv, hw]
  exact (hr _).trans ((congrArg (fun w => TensorProduct.rid ℂ _ (τ.lTensor _ w)) hz).trans
    ((congrArg _ (map_zero _)).trans (map_zero _)))

end LevelVacua

end
