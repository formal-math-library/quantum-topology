/-
A frame of the three-torus that turns and stretches along the first circle.
-/
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsOrientation

/-!
# Twisted frames of the three-torus

For `t ≠ 0` the three-torus has a frame `e` whose first field is the coordinate field of the first
circle, scaled to unit speed.  The other two fields span the plane of the last two coordinates and
turn once in it along the first circle.  The first of them has length `t` in the coordinate frame
and the second has length one.  All structure functions of this frame are constant:
`[e 0, e 1] = t • e 2`, `[e 2, e 0] = t⁻¹ • e 1` and `[e 1, e 2] = 0`.

## Main definitions

* `FurtherNotions.TwistedTorus.twistFrame t`: the twisted frame.

## Main results

* `FurtherNotions.TwistedTorus.isLocalFrameOn_twistFrame`: it is a smooth frame.
* `FurtherNotions.TwistedTorus.frameDeriv_twistFrame`: the derivatives along the frame of functions that
  are linear in a character of the first circle.
* `FurtherNotions.TwistedTorus.structureFunction_twistFrame`: its structure functions.
-/

open Set Manifold Manifold.FlatTorus
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.TwistedTorus

/-- The matrix of the twisted frame in the coordinate frame, at the point `w` of the circle. -/
def twistMatrix (t : ℝ) (w : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 * π)⁻¹, 0, 0; 0, t * w.re, t * w.im; 0, -w.im, w.re]

/-- The twisted frame: its rows in the coordinate frame are those of `twistMatrix`, at the angle of
the first coordinate. -/
def twistFrame (t : ℝ) : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q := fun i q =>
  ∑ j, twistMatrix t (torusPhase (Pi.single 0 1) q) i j • torusFrame j q

/-- The determinant of the matrix. -/
theorem det_twistMatrix (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) : (twistMatrix t w).det = (2 * π)⁻¹ * t := by
  have h : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hw, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [twistMatrix, Matrix.det_fin_three]
  simp
  linear_combination (π⁻¹ * 2⁻¹ * t) * h

variable {t : ℝ} (ht : t ≠ 0)

include ht in
/-- The matrix is invertible. -/
theorem isUnit_det_twistMatrix (q : FlatTorus 3) :
    IsUnit (twistMatrix t (torusPhase (Pi.single 0 1) q)).det := by
  rw [det_twistMatrix t (norm_torusPhase _ q)]
  exact (mul_ne_zero (inv_ne_zero (by positivity)) ht).isUnit

/-- The functions on the torus that are linear in a character are smooth. -/
theorem contMDiff_torusPhase_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℂ →L[ℝ] V) (n : Fin 3 → ℤ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun q : FlatTorus 3 => L (torusPhase n q) :=
  L.contMDiff.comp ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase n))

include ht in
/-- The twisted frame is a smooth frame. -/
theorem isLocalFrameOn_twistFrame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (twistFrame t) univ := by
  refine SeibergWitten.isLocalFrameOn_sum_smul isLocalFrameOn_torusFrame (fun i j => ?_)
    (isUnit_det_twistMatrix ht)
  have hre := contMDiff_torusPhase_comp (t • Complex.reCLM) (Pi.single 0 1)
  have him := contMDiff_torusPhase_comp (t • Complex.imCLM) (Pi.single 0 1)
  have hre' := contMDiff_torusPhase_comp Complex.reCLM (Pi.single 0 1)
  have him' := contMDiff_torusPhase_comp (-Complex.imCLM) (Pi.single 0 1)
  fin_cases i <;> fin_cases j <;>
    first
    | exact contMDiff_const
    | exact hre
    | exact him
    | exact hre'
    | exact him'

/-- The matrix of the twisted frame in the coordinate frame. -/
theorem frameMatrix_twistFrame (q : FlatTorus 3) :
    frameMatrix isLocalFrameOn_torusFrame (twistFrame t) q =
      twistMatrix t (torusPhase (Pi.single 0 1) q) :=
  SeibergWitten.frameMatrix_eq_of_forall_eq_sum_smul isLocalFrameOn_torusFrame fun _ => rfl

/-- The derivatives of a function that is linear in a character of the first circle. -/
theorem frameDeriv_twistFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℂ →L[ℝ] V) (n : ℤ) (i : Fin 3) (q : FlatTorus 3) :
    frameDeriv (twistFrame t) i (fun q => L (torusPhase (Pi.single 0 n) q)) q =
      if i = 0 then L (n * Complex.I * torusPhase (Pi.single 0 n) q) else 0 := by
  rw [frameDeriv_eq_sum_frameMatrix_smul isLocalFrameOn_torusFrame, frameMatrix_twistFrame,
    Fin.sum_univ_three]
  simp only [frameDeriv_torusFrame_clm_comp L
    ((contDiff_torusPhase (Pi.single 0 n)).of_le (by simp)), frameDeriv_torusPhase]
  have h0 : (2 * π)⁻¹ • L (2 * π * n * Complex.I * torusPhase (Pi.single 0 n) q) =
      L (n * Complex.I * torusPhase (Pi.single 0 n) q) := by
    rw [← map_smul, Complex.real_smul]
    congr 1
    push_cast
    field_simp
  fin_cases i <;> simp [twistMatrix, ← h0]

/-- The brackets of the twisted frame: `[e 0, e 1] = t • e 2` and `[e 2, e 0] = t⁻¹ • e 1`. -/
def twistBracket (t : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![0, ![0, 0, t], ![0, -t⁻¹, 0]], ![![0, 0, -t], 0, 0], ![![0, t⁻¹, 0], 0, 0]]

/-- The derivatives of the entries of the matrix of the twisted frame. -/
theorem frameDeriv_twistMatrix (i j k : Fin 3) (q : FlatTorus 3) :
    frameDeriv (twistFrame t) i (fun q => twistMatrix t (torusPhase (Pi.single 0 1) q) j k) q =
      if i = 0 then !![0, 0, 0; 0, -t * (torusPhase (Pi.single 0 1) q).im,
        t * (torusPhase (Pi.single 0 1) q).re; 0, -(torusPhase (Pi.single 0 1) q).re,
          -(torusPhase (Pi.single 0 1) q).im] j k else 0 := by
  have hc : ∀ a : ℝ, frameDeriv (twistFrame t) i (fun _ => a) q = 0 := fun a => by
    rw [frameDeriv_eq_sum_frameMatrix_smul isLocalFrameOn_torusFrame]
    simp [frameDeriv_torusFrame_const]
  have h := fun L : ℂ →L[ℝ] ℝ => frameDeriv_twistFrame (t := t) L 1 i q
  fin_cases j <;> fin_cases k
  · exact (hc _).trans (by simp)
  · exact (hc _).trans (by simp)
  · exact (hc _).trans (by simp)
  · exact (hc _).trans (by simp)
  · exact (h (t • Complex.reCLM)).trans (by simp)
  · exact (h (t • Complex.imCLM)).trans (by simp)
  · exact (hc _).trans (by simp)
  · exact (h (-Complex.imCLM)).trans (by simp)
  · exact (h Complex.reCLM).trans (by simp)

/-- The structure functions of the twisted frame. -/
theorem structureFunction_twistFrame (i j k : Fin 3) (q : FlatTorus 3) :
    structureFunction (isLocalFrameOn_twistFrame ht) i j k q = twistBracket t i j k := by
  refine congrFun (a := k) (Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_twistMatrix ht q))
      (a₁ := fun k => structureFunction (isLocalFrameOn_twistFrame ht) i j k q)
        (funext fun n => ?_))
  have key := sum_structureFunction_mul_frameMatrix isLocalFrameOn_torusFrame
    (isLocalFrameOn_twistFrame ht) i j n q
  simp only [frameMatrix_twistFrame, structureFunction_torusFrame, mul_zero,
    Finset.sum_const_zero, zero_add, frameDeriv_twistMatrix] at key
  refine key.trans ?_
  fin_cases i <;> fin_cases j <;> fin_cases n <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, twistBracket, twistMatrix, ht]

end FurtherNotions.TwistedTorus

end
