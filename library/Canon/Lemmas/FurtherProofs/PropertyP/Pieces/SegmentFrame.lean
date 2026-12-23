/-
Maps of framed manifolds which change the frame by matrices near one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Frames which are joined by segments

A map changes the frame by matrices.  If the segments from one to these matrices consist of
invertible matrices, then the map respects the spin structures.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.carriesField_of_segment`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Piece.IsPart

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}

/-- The frame in the frame of the target under an embedding. -/
theorem exists_matrixFun (hf : IsPart f) : ∃ A : X → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => A x i j) ∧ (∀ x, 0 < (A x).det) ∧
      (∀ (g : G) x, A (g • x) = A x) ∧
      ∀ x i, mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = ∑ j, A x i j • Y.frame j (f x) := by
  obtain ⟨A, hA, -, hA1⟩ := exists_frameMatrix hf.isLocalDiffeomorph X.isLocalFrameOn
    Y.isLocalFrameOn
  refine ⟨A, hA, fun x => ?_, fun g x => ?_, hA1⟩
  · obtain ⟨B, hB, hB1⟩ := hf.exists_matrix x
    rwa [matrix_eq_of_sum_smul_eq Y.isLocalFrameOn fun i => (hA1 x i).symm.trans (hB1 i)]
  · refine matrix_eq_of_sum_smul_eq (w := f (g • x)) Y.isLocalFrameOn fun i => ?_
    have h1 := (Y.isTwist.contMDiff_smul g (f x)).mdifferentiableAt (n := ∞) (by simp)
    have h2 := (X.isTwist.contMDiff_smul g x).mdifferentiableAt (n := ∞) (by simp)
    have h3 := mfderiv_comp_apply x ((hf.contMDiff (g • x)).mdifferentiableAt (by simp)) h2
      (X.frame i x)
    have h4 := mfderiv_comp_apply x h1 ((hf.contMDiff x).mdifferentiableAt (by simp))
      (X.frame i x)
    rw [X.isTwist.mfderiv_smul] at h3
    rw [hA1] at h4
    refine (hA1 (g • x) i).symm.trans (h3.symm.trans ?_)
    rw [show f ∘ (fun x => g • x) = (fun y => g • y) ∘ f from funext (hf.map_smul g)]
    refine h4.trans ((map_sum (mfderiv (𝓡 4) (𝓡 4) (fun y => g • y) (f x)) _ _).trans ?_)
    refine Finset.sum_congr rfl fun j _ => (_root_.map_smul _ _ _).trans (congrArg (A x i j • ·) ?_)
    exact (Y.isTwist.mfderiv_smul g j (f x)).trans (congrArg (fun y =>
      (Y.frame j y : EuclideanSpace ℝ (Fin 4))) (hf.map_smul g x).symm)

/-- **Frames which are joined by segments** belong to the same spin structure. -/
theorem carriesField_of_segment (hf : IsPart f) (h : ∀ x, ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • A).det ≠ 0) ∧
      ∀ i, mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = ∑ j, A i j • Y.frame j (f x))
    {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]} (hs : ∀ x, s' (f x) = s x) : CarriesField f s s' := by
  obtain ⟨B, hB, -, hBG, hB'⟩ := hf.exists_matrixFun
  have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨{
    left := fun _ => 1
    right := fun _ => 1
    path := fun p => (1 - Real.smoothTransition p.1) • 1 + Real.smoothTransition p.1 • B p.2
    contMDiff_left := contMDiff_const
    contMDiff_right := contMDiff_const
    contMDiff_path := fun i j => by
      have h2 := h1.comp_contMDiff (contMDiff_fst (I := 𝓘(ℝ)) (J := 𝓡 4) (M := ℝ) (N := X))
      exact ((contMDiff_const.sub h2).mul contMDiff_const).add
        (h2.mul ((hB i j).comp contMDiff_snd))
    norm_left := fun _ => norm_one
    norm_right := fun _ => norm_one
    det_ne_zero := fun p => by
      obtain ⟨A, hA, hA'⟩ := h p.2
      rw [matrix_eq_of_sum_smul_eq Y.isLocalFrameOn (A := B p.2) (B := A) fun i =>
        (hB' p.2 i).symm.trans (hA' i)]
      exact hA _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    left_smul := fun _ _ => rfl
    right_smul := fun _ _ => rfl
    path_smul := fun g t x => by rw [hBG]
    path_zero := fun x => by simp }, fun i x => ?_, fun x => ?_⟩
  · simp only [SpinTurn.matrix, pairTurn_one, mul_one, Real.smoothTransition.one, sub_self,
      zero_smul, zero_add, one_smul]
    exact hB' x i
  · simp [hs]

end FurtherProofs.PropertyP.Piece.IsPart
