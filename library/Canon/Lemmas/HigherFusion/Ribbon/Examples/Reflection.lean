import Canon.Lemmas.HigherFusion.Ribbon.Examples.LinearSheets
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Flux

/-!
# The reflected square

The square maps to itself by a linear map of negative determinant; framed, it is a strand that
crosses the square downwards, and its flux through the gap is `-1`.

## Main definitions and results

* `HigherFusion.Reflection.picture`: the framed picture.
* `HigherFusion.Reflection.flux_picture`: its flux.
-/

open Set CategoryTheory HigherBord
open scoped Matrix

noncomputable section

namespace HigherFusion.Reflection

/-- The rotation about the first axis. -/
def roll (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

/-- The path of frames from the reflection to the unit. -/
def path (t : unitInterval) : Matrix (Fin 3) (Fin 3) ℝ :=
  roll (Real.pi * t) * blockMatrix !![2 - (t : ℝ), 0; 0, (t : ℝ) - 2] (-(t : ℝ))

/-- The reflection with its path of frames. -/
def frame : LinearFrame where
  map := !![2, 0; 0, 2 * (-1)]
  path := path
  small := isSmall_diagonal (by norm_num)
  isFramePath := by
    refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
    · refine (continuous_matrix fun i j => ?_).mul
        (continuous_blockMatrix (continuous_matrix fun i j => ?_) (by fun_prop))
      · fin_cases i <;> fin_cases j <;> simp [roll] <;> fun_prop
      · fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [path, roll, blockMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [path, roll, blockMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · have h2 : (0 : ℝ) < 2 - s := by linarith [s.2.2]
      have hs' : (0 : ℝ) < s := hs
      rw [path, Matrix.det_mul, det_blockMatrix,
        show (roll (Real.pi * s)).det = 1 by
          simp [roll, Matrix.det_fin_three]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * s)],
        Matrix.det_fin_two_of]
      nlinarith [mul_pos (mul_pos h2 h2) hs']

/-- The framed picture of the reflection. -/
def picture : FramedPictureCell.mk (square 0) ⟶ FramedPictureCell.mk (square 0) :=
  frame.sheets.picture

/-- The only gap of the square. -/
def gap : (square 0).GapIndex := fun i =>
  ⟨0, by fin_cases i <;> exact Nat.one_pos⟩

/-- The flux of the reflection through the gap is `-1`. -/
theorem flux_picture : TubeMap.flux picture.1.tube gap gap.lo gap.hi = -1 := by
  set f := picture.1.tube with hf
  set s : ExtSimplex (square 0).dim := ExtSimplex.vertex 0
  have hz : (square 0).slabHeight 0 s = -2 := by
    change ((4 * (((0 : Fin 1) : ℕ) : ℝ) - 3) + (4 * (((0 : Fin 1) : ℕ) : ℝ) - 1)) / 2 = -2
    norm_num
  have hc : ∀ t : ExtSimplex 0, (square 0).gapCentre gap t = 0 := fun t => funext fun i => by
    fin_cases i <;>
    · change ((4 * ((0 : ℕ) : ℝ) - 1) + (4 * ((1 : ℕ) : ℝ) - 3)) / 2 = 0
      norm_num
  set x : SpacePoint 0 := slicePoint ((0 : Fin 2 → ℝ), (-2 : ℝ), s.1) with hx
  have hxv : x = (Fin.snoc 0 (-2), s) := slicePoint_val _ _ _
  have hmem : ∀ (y : Fin 2 → ℝ) (z : ℝ) (σ : ExtSimplex 0),
      ((Fin.snoc y z, σ) : SpacePoint 0) ∈ f.U ↔
        frame.map *ᵥ y ∈ squareGap ∧ z ∈ Ioo (-3 : ℝ) (-1) := fun y z σ => by
    change (frame.map *ᵥ (Fin.init (Fin.snoc y z : Fin 3 → ℝ) - 0) ∈ squareGap ∧ True) ∧
      (Fin.snoc y z : Fin 3 → ℝ) (Fin.last 2) ∈ Ioo (-3 : ℝ) (-1) ↔ _
    rw [Fin.init_snoc, sub_zero, Fin.snoc_last, and_true]
  have hψ : ∀ (y : Fin 2 → ℝ) (z : ℝ) (σ : ExtSimplex 0),
      ((Fin.snoc y z, σ) : SpacePoint 0) ∈ f.U →
        f.ψ (Fin.snoc y z, σ) = Fin.snoc (frame.map *ᵥ y) (-2) := fun y z σ hy => by
    refine (frame.sheets.constFamily.picture_ψ (τ := fun _ => 0) (ExtSimplex.isSmooth_const 0)
      (fun _ => left_mem_Icc.2 zero_le_one) hy).trans ?_
    change (Fin.snoc (frame.map *ᵥ (Fin.init (Fin.snoc y z : Fin 3 → ℝ) - 0)) (-2) : Fin 3 → ℝ) = _
    rw [Fin.init_snoc, sub_zero]
  have hfib : fibreIn f.sliceMap f.sliceSet ((0 : Fin 2 → ℝ), (-2 : ℝ), s.1) =
      {((0 : Fin 2 → ℝ), (-2 : ℝ), s.1)} := by
    have h0 : ((Fin.snoc 0 (-2), s) : SpacePoint 0) ∈ f.U := (hmem _ _ _).2
      ⟨by simp [squareGap], by norm_num⟩
    refine Set.ext fun v => ⟨fun h => ?_, ?_⟩
    · obtain ⟨y, z, w⟩ := v
      obtain ⟨hy, hzw⟩ : z = -2 ∧ w = s.1 := Prod.ext_iff.1 (congrArg Prod.snd h.2)
      subst hy hzw
      have hU : ((Fin.snoc y (-2), s) : SpacePoint 0) ∈ f.U := slicePoint_val y (-2) s ▸ h.1
      have h1 : frame.map *ᵥ y = 0 := funext fun i => by
        have := congrFun (congrArg Prod.fst h.2) i
        simp only [TubeMap.sliceMap, slicePoint_val, hψ y (-2) s hU, Fin.snoc_castSucc] at this
        exact this
      have := congrArg (frame.map⁻¹ *ᵥ ·) h1
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.2 frame.small.det_ne_zero), Matrix.one_mulVec] at this
      rw [this]
      rfl
    · rintro rfl
      refine ⟨show slicePoint _ ∈ f.U by rwa [slicePoint_val], Prod.ext (funext fun i => ?_) rfl⟩
      simp only [TubeMap.sliceMap, slicePoint_val, hψ _ _ _ h0, Fin.snoc_castSucc,
        Matrix.mulVec_zero]
  have hsign : f.strandSign x = -1 := by
    have hxU : x ∈ f.U := hxv ▸ (hmem _ _ _).2 ⟨by simp [squareGap], by norm_num⟩
    have hJ : spaceJacobian f.ψ x = blockMatrix frame.map 0 :=
      (picture.1.frame_zero x hxU).symm.trans
        ((frame.sheets.constFamily.picture_frame (τ := fun _ => 0) (ExtSimplex.isSmooth_const 0)
        (fun _ => left_mem_Icc.2 zero_le_one) hxU 0).trans frame.isFramePath.2.1)
    rw [TubeMap.strandSign, TubeMap.horizontalJac, hJ, submatrix_blockMatrix]
    simp [frame, Matrix.det_fin_two]
  rw [TubeMap.flux, hz, hc, TubeMap.sliceCount, fibreSum, hfib, finsum_mem_singleton]
  rw [← hx, hsign, Cell.rectWeight, indicator_of_mem]
  · rfl
  · rw [mem_ofPred_eq, Cell.inRect_lo_hi, hxv]
    simp only [Fin.snoc_castSucc]
    exact (hc s) ▸ Cell.inGap_gapCentre gap s

end HigherFusion.Reflection

end
