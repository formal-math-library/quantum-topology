/-
The flat four-torus with a torus factor that waves along the plane.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FourTorus
import Canon.Lemmas.TopologicalTheories.Excision.TorusNeck

/-!
# A waving structure on the four-torus

In the coordinates `(x, y, a, b)` let `J ∂x = ∂y` and `J ∂a = f(x) ∂b` with `f = 2 + sin (2π x)`,
orthogonal for `dx² + dy² + da² + db² / f²`.  It keeps the directions of the plane and those of the
torus, but the structure on the torus changes from one point of the plane to another.

## Main results

* `GaugeAnalysis.ExcisionWavyTorus.wavyField`: the structure.
* `GaugeAnalysis.ExcisionWavyTorus.mfderiv_param_fst`: the torus part of the differential
  of the parameters depends on the angles alone.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionWavyTorus

open scoped Manifold ContDiff Matrix
open InstantonWeb FarTopology.Excision FarTopology.Excision.FourTorus

/-- The torus part of the differential of the parameters depends on the angles of the point
alone. -/
theorem mfderiv_param_fst (e : Fin 4 ≃ Fin 4) {x x' : EuclideanSpace ℝ (Fin 4)}
    (hx : TorusNeck.anglePart e x = TorusNeck.anglePart e x') (v : EuclideanSpace ℝ (Fin 4)) :
    (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (TorusNeck.param e) x v).1 =
      (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (TorusNeck.param e) x' v).1 := by
  have key : ∀ y, (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (TorusNeck.param e) y v).1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1))
        (fun p : ℝ × ℝ => (Circle.exp p.1, Circle.exp p.2)) (TorusNeck.anglePart e y)
        (TorusNeck.anglePart e v) :=
    fun y => by
    have hE : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ)) ((𝓡 1).prod (𝓡 1))
        (fun p : ℝ × ℝ => (Circle.exp p.1, Circle.exp p.2)) (TorusNeck.anglePart e y) :=
      (((contMDiff_circleExp (m := ∞)).comp contDiff_fst.contMDiff).prodMk
        ((contMDiff_circleExp (m := ∞)).comp contDiff_snd.contMDiff) _).mdifferentiableAt (by simp)
    exact (congrArg Prod.fst (DFunLike.congr_fun ((hE.hasMFDerivAt.comp y
      (TorusNeck.anglePart e).hasFDerivAt.hasMFDerivAt).prodMk
        (TorusNeck.planePart e).hasFDerivAt.hasMFDerivAt).mfderiv v)).trans rfl
  exact ((key x).trans (by rw [hx])).trans (key x').symm

/-- The factor of the torus over a point. -/
def wave (x : Coord 4) : ℝ := 2 + Real.sin (2 * Real.pi * x 0)

/-- The factor is positive. -/
theorem wave_pos (x : Coord 4) : 0 < wave x := by
  have := Real.neg_one_le_sin (2 * Real.pi * x 0)
  unfold wave
  linarith

/-- The factor is smooth. -/
theorem contDiff_wave : ContDiff ℝ ∞ wave :=
  contDiff_const.add (Real.contDiff_sin.comp (by fun_prop))

/-- Changes of charts keep the factor. -/
theorem wave_lift {i j : torusAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : torusAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) : wave (ψ r) = wave r := by
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 (hl.2.2.2.2 r hr).symm 0
  rw [sub_eq_iff_eq_add] at hn
  rw [wave, wave, hn, mul_add, add_comm (2 * Real.pi * n), mul_comm (2 * Real.pi) (n : ℝ),
    Real.sin_add_int_mul_two_pi]

/-- The matrix `∂x ↦ ∂y`, `∂a ↦ f ∂b`. -/
def wavyMatrix (f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -f⁻¹; 0, 0, f, 0]

/-- The metric `dx² + dy² + da² + db² / f²`. -/
def wavyMetric : BifoldMetric torusAtlas where
  gram _ x := Matrix.diagonal ![1, 1, 1, (wave x)⁻¹ ^ 2]
  contDiffOn_gram _ μ ν := by
    refine ContDiff.contDiffOn ?_
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal] <;>
      first
        | exact contDiff_const
        | exact (contDiff_wave.pow 2).inv fun x => pow_ne_zero 2 (wave_pos x).ne'
  posDef_gram _ x _ := Matrix.PosDef.diagonal fun k => by
    have := wave_pos x
    fin_cases k <;> (simp; try positivity)
  gram_lift i j U ψ hl r hr := by simp [jacobian_lift hl hr, wave_lift hl hr]

/-- The structure whose torus factor waves along the plane. -/
def wavyField : ComplexField wavyMetric where
  toFun _ x := wavyMatrix (wave x)
  contDiffOn_toFun _ μ ν := by
    refine ContDiff.contDiffOn ?_
    fin_cases μ <;> fin_cases ν <;> simp [wavyMatrix] <;>
      first
        | exact contDiff_const
        | exact contDiff_wave
        | exact (contDiff_wave.inv fun x => (wave_pos x).ne').neg
  square _ x _ := by
    have := (wave_pos x).ne'
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [wavyMatrix, Matrix.mul_apply, Fin.sum_univ_four, this]
  orthogonal _ x _ := by
    have := (wave_pos x).ne'
    show (wavyMatrix (wave x))ᵀ * Matrix.diagonal ![1, 1, 1, (wave x)⁻¹ ^ 2] * wavyMatrix (wave x) =
      Matrix.diagonal ![1, 1, 1, (wave x)⁻¹ ^ 2]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [wavyMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
      field_simp
  positive _ x _ v u := by
    have hf := wave_pos x
    have key : (Matrix.of ![v, wavyMatrix (wave x) *ᵥ v, u, wavyMatrix (wave x) *ᵥ u]).det =
        wave x * ((v 0 * u 2 - (wave x)⁻¹ * v 1 * u 3 - v 2 * u 0 + (wave x)⁻¹ * v 3 * u 1) ^ 2 +
          ((wave x)⁻¹ * v 0 * u 3 + v 1 * u 2 - v 2 * u 1 - (wave x)⁻¹ * v 3 * u 0) ^ 2) := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, wavyMatrix, dotProduct, Fin.succAbove]
      field_simp
      ring
    rw [key]
    positivity
  comm_lift i j U ψ hl r hr := by simp [jacobian_lift hl hr, wave_lift hl hr]

end GaugeAnalysis.ExcisionWavyTorus

end
