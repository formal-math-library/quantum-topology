/-
The volume of a flat connection in normal form.
-/
import Canon.Gauge.KirkKlassen.NormalForm
import Canon.Lemmas.Gauge.KirkKlassen.CollarIntegral
import Canon.Lemmas.Gauge.KirkKlassen.VolumeForm

/-!
# The volume of a flat connection in normal form

* `Gauge.four_pi_sq_mul_im_chernSimons_sub`: for a flat `SL(2, ℂ)` connection `A` on the exterior of
  a knot, in normal form with parameters `(a, b)`, the number `4 π² Im (CS(A) - ā b)` is the
  integral of the volume form of `A`, the pull-back of that of hyperbolic space by the developing
  map (`Gauge.Connection.volumeForm_eq_pullback`).
-/

open Set Module
open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}
  {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} {A : Connection (𝓡∂ 3) M G} {a b : ℂ}

/-- The values in the collar of a connection in normal form. -/
theorem Connection.IsInNormalForm.apply_mfderiv_collarMap (hA : A.IsInNormalForm c a b)
    {z : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < z 0) (h : z 0 < 1 / 2) (w : EuclideanSpace ℝ (Fin 3)) :
    A (collarMap c z) ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z w] =
      (2 * Real.pi * Complex.I * (a * w 1 + b * w 2)) • Matrix.diagonal ![(1 : ℂ), -1] := by
  have hr : range (𝓡∂ 3) ∈ nhds z := by
    rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
    exact h0
  set P := mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1))
    collarPoint (range (𝓡∂ 3)) z
  have hD : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z w =
      mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) c (collarPoint z) (P w) := by
    rw [← mfderivWithin_of_mem_nhds hr, mfderivWithin_collarMap hA.1.1 h0.le]
    rfl
  rw [hD]
  refine (hA.2 (collarPoint z) (P w)).trans ?_
  have e : (P w).1 = (w 1, w 2) := (mfderivWithin_collarPoint h0.le h w).1
  show (2 * Real.pi * Complex.I * (a * ((P w).1.1 : ℝ) + b * ((P w).1.2 : ℝ))) • _ = _
  rw [e]

/-- The trace of the product of the skew-Hermitian part and the Hermitian part of two multiples of
`diag (1, -1)`. -/
theorem trace_skewHermitianPart_mul_hermitianPart (p q : ℂ) :
    traceCLM 2 (skewHermitianPart 2 (p • Matrix.diagonal ![(1 : ℂ), -1]) *
      hermitianPart 2 (q • Matrix.diagonal ![(1 : ℂ), -1])) = 2 * (p.im * q.re) * Complex.I := by
  have hst : ∀ r : ℂ, star (r • Matrix.diagonal ![(1 : ℂ), -1]) =
      conj r • Matrix.diagonal ![(1 : ℂ), -1] := fun r => by
    rw [star_smul, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 2
    funext i
    fin_cases i <;> simp
  have hp : skewHermitianPart 2 (p • Matrix.diagonal ![(1 : ℂ), -1]) =
      (p.im * Complex.I) • Matrix.diagonal ![(1 : ℂ), -1] := by
    rw [skewHermitianPart_apply, hst, ← sub_smul, Complex.sub_conj, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hq : hermitianPart 2 (q • Matrix.diagonal ![(1 : ℂ), -1]) =
      (q.re : ℂ) • Matrix.diagonal ![(1 : ℂ), -1] := by
    rw [hermitianPart_apply, hst, ← add_smul, Complex.add_conj, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have h2 : (Matrix.diagonal ![(1 : ℂ), -1] * Matrix.diagonal ![(1 : ℂ), -1]).trace = 2 := by
    norm_num [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  rw [hp, hq, smul_mul_smul_comm, traceCLM_apply, Matrix.trace_smul, h2, smul_eq_mul]
  ring

/-- In the collar of a connection in normal form with parameters `(a, b)` the two-form
`trace (ω ∧ φ)` is `-8 π² i Im (ā b) dx ∧ dy`. -/
theorem Connection.IsInNormalForm.volumeTransgression_collarMap (hA : A.IsInNormalForm c a b)
    {z : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < z 0) (h : z 0 < 1 / 2)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    A.volumeTransgression (collarMap c z)
      ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z u,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z v] =
      (u 1 * v 2 - u 2 * v 1) • (-(8 * Real.pi ^ 2 * (conj a * b).im : ℝ) * Complex.I) := by
  have hv : ∀ (L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (x : M)
      (p : TangentSpace (𝓡∂ 3) x), (A.mapValues L).toFun x ![p] = L (A x ![p]) := fun L x p => rfl
  have hval : ∀ w : EuclideanSpace ℝ (Fin 3),
      (2 * Real.pi * Complex.I * (a * w 1 + b * w 2)).re =
        -(2 * Real.pi) * (a.im * w 1 + b.im * w 2) ∧
      (2 * Real.pi * Complex.I * (a * w 1 + b * w 2)).im =
        2 * Real.pi * (a.re * w 1 + b.re * w 2) := fun w => by
    constructor <;> simp
  rw [Connection.volumeTransgression, Manifold.wedgeOne_apply_one, mulForm_apply, mulForm_apply, hv,
    hv, hv, hv, hA.apply_mfderiv_collarMap h0 h, hA.apply_mfderiv_collarMap h0 h,
    trace_skewHermitianPart_mul_hermitianPart, trace_skewHermitianPart_mul_hermitianPart,
    (hval u).1, (hval u).2, (hval v).1, (hval v).2, Complex.real_smul, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  push_cast
  ring

/-- **The volume of a flat connection in normal form.**  Let `M` be the exterior of an
orientation-preserving tube of a knot in `S³`, with collar coordinates for the meridian and the
longitude, as in the variation formula.  For a flat `SL(2, ℂ)` connection `A` on `M` in normal form
with parameters `(a, b)` the number `4 π² Im (CS(A) - ā b)` is the integral of the volume form. -/
theorem four_pi_sq_mul_im_chernSimons_sub
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) [T2Space M] [CompactSpace M]
    (oM : Manifold.Orientation (𝓡∂ 3) M)
    {ι : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι)
    (hιo : oM.Preserves (Manifold.sphereOrientation 3) ι)
    (hcollar : T.IsPeripheralCollar (𝓡∂ 3) ι c) (hflat : A.IsFlat) (hA : A.IsInNormalForm c a b) :
    4 * Real.pi ^ 2 * (chernSimons oM A - conj a * b).im =
      Manifold.integral (𝓡∂ 3) oM A.volumeForm := by
  have hcb := hcollar.boundary_eq
  obtain ⟨⟨hc, hcd, hcp, -, -⟩, -, -, hcμ, hcl, -, hιr, -⟩ := hcollar
  have h := integral_extDeriv_eq_of_collar hc hcd hcp hcb oM
    (fun z h0 h => frameSign_mfderiv_collarMap T hT oM hι hιr hιo hc hcd hcμ hcl h0 h)
    A.isSmoothForm_volumeTransgression fun z h0 h u v => hA.volumeTransgression_collarMap h0 h u v
  have h1 := hflat.im_chernSimons oM finrank_euclideanSpace_fin.symm
  have him : ∀ r : ℝ, (-(r : ℂ) * Complex.I).im = -r := fun r => by simp
  rw [h, him] at h1
  rw [Complex.sub_im, mul_sub, h1]
  ring

end Gauge
