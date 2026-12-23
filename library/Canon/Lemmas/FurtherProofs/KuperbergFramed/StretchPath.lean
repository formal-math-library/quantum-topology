/-
Framings whose vectors are stretched.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BlockPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TriangularFactors

/-!
# Framings whose vectors are stretched

The vectors of a framing may be stretched, the first two by one factor and the third by another one,
away from the ball in which a fan starts.

## Main results

* `isSideHomotopic_axisStretch`: the path of framings.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The matrix which stretches the first two vectors by `a` and the third one by `b`. -/
def axisStretch (a b : ℝ) : EndThree := endMatrix.symm (Matrix.diagonal ![a, a, b])

theorem axisStretch_apply (a b : ℝ) (v : VecThree) :
    axisStretch a b v = !₂[a * v 0, a * v 1, b * v 2] := by
  have h1 : ∀ i j, axisStretch a b (EuclideanSpace.single j 1) i = Matrix.diagonal ![a, a, b] i j :=
    fun i j => by rw [← endMatrix_apply, axisStretch, AlgEquiv.apply_symm_apply]
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  ext i
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, h1]
  fin_cases i <;> simp [mul_comm]

theorem axisStretch_one : axisStretch 1 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [axisStretch_apply]
  ext i
  fin_cases i <;> simp

theorem det_axisStretch (a b : ℝ) : (axisStretch a b).det = a * a * b := by
  rw [← det_endMatrix, axisStretch, AlgEquiv.apply_symm_apply, Matrix.det_diagonal,
    Fin.prod_univ_three]
  simp

theorem continuous_axisStretch : Continuous fun q : ℝ × ℝ => axisStretch q.1 q.2 := by
  have h1 : Continuous endMatrix.symm := endMatrix.symm.toLinearMap.continuous_of_finiteDimensional
  refine h1.comp (Continuous.matrix_diagonal (continuous_pi fun i => ?_))
  fin_cases i
  exacts [continuous_fst, continuous_fst, continuous_snd]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M} {a b : M → ℝ}

/-- **The vectors of a framing may be stretched** away from the ball in which the fan starts. -/
theorem isSideHomotopic_axisStretch (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ p, 0 < a p)
    (hb0 : ∀ p, 0 < b p) (hfix : ∀ v ∈ startBall σ, a (χ v) = 1 ∧ b (χ v) = 1) :
    IsSideHomotopic o h σ γ χ F (frameMul F fun p => axisStretch (a p) (b p)) := by
  let k : unitInterval → M → EndThree := fun t p =>
    axisStretch (1 - t + t * a p) (1 - t + t * b p)
  have hpos : ∀ (t : unitInterval) {x : ℝ}, 0 < x → 0 < 1 - (t : ℝ) + t * x := fun t x hx => by
    rcases t.2.1.eq_or_lt with h1 | h1
    · rw [← h1]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos h1 hx)
  have hk : Continuous fun q : unitInterval × M => k q.1 q.2 :=
    continuous_axisStretch.comp (f := fun q : unitInterval × M =>
      (1 - (q.1 : ℝ) + q.1 * a q.2, 1 - (q.1 : ℝ) + q.1 * b q.2)) (by fun_prop)
  have h1 : (fun p => axisStretch (a p) (b p)) = k 1 := by simp [k]
  rw [h1]
  refine isSideHomotopic_of_block hF hδ hp hk (fun p => by simp [k, axisStretch_one])
    (fun t p => ?_) (fun t p => ⟨⟨_, hpos t (ha0 p), ?_⟩, fun i hi => ?_⟩) fun v hv t => ?_
  · rw [det_axisStretch]
    exact mul_pos (mul_pos (hpos t (ha0 p)) (hpos t (ha0 p))) (hpos t (hb0 p))
  · rw [axisStretch_apply]
    ext i
    fin_cases i <;> simp
  · rw [axisStretch_apply]
    simp [hi.symm]
  · simp [k, hfix v hv, axisStretch_one]

end FurtherProofs.KuperbergFramed

end
