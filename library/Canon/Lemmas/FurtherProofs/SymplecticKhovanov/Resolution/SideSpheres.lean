import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Truncation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossForm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandlePoints

/-!
# Spheres over segments

For three points `-η`, `0`, `η` the matrices over a segment between two of them are parametrised by
the unit sphere, and the matrix gives back the point of the sphere.

## Main definitions

* `SymplecticKhovanov.sideMatrix ε η P v`

## Main results

* `SymplecticKhovanov.image_sideMatrix`: these are the matrices over the segment.
* `SymplecticKhovanov.exists_leftInverse_sideMatrix`
* `SymplecticKhovanov.potentialForm_sideMatrix`: only the form of the base is left on them.
-/

open EmbeddedKahler Matrix Metric FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ComplexConjugate ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

/-- The factor of the mixed blocks at the height `u`. -/
def sideBlock (η u : ℝ) : ℝ := √(η ^ 3 / 8 * truncation 1 (3 + u))

/-- The matrix over a segment at the point `v` of the sphere. -/
def sideMatrix (ε : Bool) (η : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  crossMatrix P (splitPauli P v)
    (-((if ε then 1 else -1) * (η / 2 * (1 + splitEntry P v) : ℝ)))
    (((η / 2 * (1 + splitEntry P v)) ^ 2 - η ^ 2 : ℝ))
    ((if ε then 1 else Complex.I) * sideBlock η (splitEntry P v))

variable {ε : Bool} {η : ℝ} (hη : 0 < η)
include hη

theorem sideBlock_pos (u : ℝ) : 0 < sideBlock η u :=
  Real.sqrt_pos.2 (mul_pos (by positivity) (truncation_pos one_pos _))

theorem contDiff_sideBlock : ContDiff ℝ ∞ (sideBlock η) :=
  (contDiff_const.mul ((contDiff_truncation 1).comp (contDiff_const.add contDiff_id))).sqrt
    fun _ => (mul_pos (by positivity) (truncation_pos one_pos _)).ne'

theorem sq_sideBlock {u : ℝ} (hu : -1 ≤ u) : sideBlock η u ^ 2 = η ^ 3 / 8 * (3 + u) := by
  rw [sideBlock, truncation_of_le one_pos (by linarith),
    Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]

/-- The matrices depend smoothly on the projection and the point. -/
theorem contDiff_sideMatrix : ContDiff ℝ ∞
    fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) => sideMatrix ε η x.1 x.2 := by
  have h1 := contDiff_splitEntry
  have h2 := contDiff_const (c := η / 2) |>.mul (contDiff_const (c := (1 : ℝ)) |>.add h1)
  have h3 := (contDiff_sideBlock hη).comp h1
  exact contDiff_crossMatrix.comp (contDiff_fst.prodMk (contDiff_snd.prodMk
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2)).neg.prodMk
      ((Complex.ofRealCLM.contDiff.comp ((h2.pow 2).sub contDiff_const)).prodMk
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h3))))))

/-- The matrix gives back the point of the sphere. -/
theorem exists_leftInverse_sideMatrix : ∃ F : Matrix (Fin 2) (Fin 2) ℂ ×
    Matrix (Fin 2) (Fin 2) ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ F ∧
      ∀ P v, P.trace = 1 → P.det = 0 → F (P, sideMatrix ε η P v) = v := by
  let U (x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
    -(if ε then 1 else -1) * (2 / η) * ((1 - x.1) * x.2).trace.re - 1
  have hU : ContDiff ℝ ∞ U := (contDiff_const.mul (Complex.reCLM.contDiff.comp
    ((Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp
      ((contDiff_const.sub contDiff_fst).mul contDiff_snd)))).sub contDiff_const
  have hq : ∀ u, (if ε then 1 else Complex.I) * (sideBlock η u : ℂ) ≠ 0 := fun u =>
    mul_ne_zero (by cases ε <;> simp) (Complex.ofReal_ne_zero.2 (sideBlock_pos hη u).ne')
  refine ⟨fun x => crossVector x.1 x.2 (U x) ((if ε then 1 else Complex.I) * sideBlock η (U x)),
    contDiff_iff_contDiffAt.2 fun x => ?_, fun P v htr hdet => ?_⟩
  · have h1 := (contDiffAt_crossVector (x := (x.1, x.2, U x,
      (if ε then 1 else Complex.I) * (sideBlock η (U x) : ℂ))) (hq _)).comp x
      (contDiff_fst.prodMk (contDiff_snd.prodMk (hU.prodMk (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp ((contDiff_sideBlock hη).comp hU)))))).contDiffAt
    exact h1
  · have h1 : U (P, sideMatrix ε η P v) = splitEntry P v := by
      simp only [U, sideMatrix, (trace_mul_crossMatrix htr hdet).1]
      cases ε <;> simp <;> field_simp <;> ring
    simp only [h1]
    exact crossVector_crossMatrix htr hdet (hq _) v

/-- **The matrices over a segment.** -/
theorem image_sideMatrix {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1) (hdet : P.det = 0) :
    sideMatrix ε η P '' sphere 0 1 = arcMatrices P (-η ^ 2) 0 (sideArc ε η) := by
  have hβ : ∀ u, (if ε then 1 else Complex.I) * (sideBlock η u : ℂ) ≠ 0 := fun u =>
    mul_ne_zero (by cases ε <;> simp) (Complex.ofReal_ne_zero.2 (sideBlock_pos hη u).ne')
  have h1 : ∀ u ∈ Icc (-1 : ℝ) 1, ((if ε then 1 else Complex.I) * (sideBlock η u : ℂ)) ^ 2 *
      (1 - (u : ℂ) ^ 2) = -(((if ε then 1 else -1) * (η / 2 * (1 + u) : ℝ)) ^ 3 +
        -(η : ℂ) ^ 2 * ((if ε then 1 else -1) * (η / 2 * (1 + u) : ℝ)) - 0) := fun u hu => by
    have h1 : (sideBlock η u : ℂ) ^ 2 = η ^ 3 / 8 * (3 + u) := by
      exact_mod_cast sq_sideBlock hη hu.1
    rw [mul_pow, h1]
    push_cast
    cases ε
    · simp only [Bool.false_eq_true, if_false, Complex.I_sq]
      ring
    · simp only [if_true]
      ring
  have h2 : ∀ u : ℝ, ((if ε then 1 else -1) * (η / 2 * (1 + u) : ℝ) : ℂ) ^ 2 + -(η : ℂ) ^ 2 =
      ((η / 2 * (1 + u)) ^ 2 - η ^ 2 : ℝ) := fun u => by
    push_cast
    cases ε <;> simp <;> ring
  ext m
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' := mem_sphere_zero_iff_norm.1 hv
    have hu := abs_le.1 (splitEntry_spec htr hdet hv').2
    have h3 := crossMatrix_mem_arcMatrices htr hdet hv' ((mem_sideArc_iff_height hη).2 ⟨_, hu, rfl⟩)
      (hβ _) (h1 _ hu)
    rwa [h2] at h3
  · intro hm
    obtain ⟨_, hx, hm⟩ := mem_arcMatrices_iff.1 hm
    obtain ⟨u, hu, rfl⟩ := (mem_sideArc_iff_height hη).1 hx
    obtain ⟨v, hv, rfl, rfl⟩ := exists_crossMatrix_eq htr hdet (abs_le.2 hu) (hβ _) (h1 u hu) hm
    exact ⟨v, mem_sphere_zero_iff_norm.2 hv, by rw [h2]; rfl⟩

section Form

variable {F E₀ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₀]
  [InnerProductSpace ℂ E₀]

omit hη in
/-- Functions with values on a line have no angular form. -/
theorem im_conj_mul_fderiv_eq_zero {x : F} (c : ℂ) {g : F → ℝ} (hg : DifferentiableAt ℝ g x)
    (w : F) : (conj (c * (g x : ℂ)) * fderiv ℝ (fun y => c * (g y : ℂ)) x w).im = 0 := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).const_mul c
  have h2 : fderiv ℝ (fun y => c * (g y : ℂ)) x w = c * (fderiv ℝ g x w : ℝ) :=
    DFunLike.congr_fun h1.fderiv w
  have h3 : conj (c * (g x : ℂ)) * (c * (fderiv ℝ g x w : ℝ)) =
      ((Complex.normSq c * (g x * fderiv ℝ g x w) : ℝ) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.mul_conj]
    ring
  rw [h2, h3, Complex.ofReal_im]

/-- **On the spheres over a segment only the form of the base is left.** -/
theorem potentialForm_sideMatrix {X : Set F} {x w : F} (hx : x ∈ X)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ X x)) {F₀ : Set E₀}
    {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ} (hP : ContDiff ℂ ω P)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) {Q : F → E₀}
    {v : F → EuclideanSpace ℝ (Fin 3)} (hQ : DifferentiableAt ℝ Q x)
    (hv : DifferentiableAt ℝ v x) (hQF : MapsTo Q X F₀) (hv1 : ∀ y ∈ X, ‖v y‖ = 1) :
    potentialForm (matrixPotential fun z => splitMetric 1 (P z.1))
        (Q x, sideMatrix ε η (P (Q x)) (v x))
        (fderiv ℝ Q x w, fderiv ℝ (fun y => sideMatrix ε η (P (Q y)) (v y)) x w) =
      liouvilleForm (Q x) (fderiv ℝ Q x w) := by
  have hu : DifferentiableAt ℝ (fun y => splitEntry (P (Q y)) (v y)) x := by
    have h1 := (contDiff_splitEntry.differentiable (by simp) _).comp x
      (((((hP.differentiable (by simp) (Q x)).hasFDerivAt.restrictScalars ℝ).comp x
        hQ.hasFDerivAt).differentiableAt).prodMk hv)
    exact h1
  have h1 := ((hu.const_add 1).const_mul (η / 2))
  have h2 := (h1.fun_pow 2).sub_const (η ^ 2)
  have h3 : DifferentiableAt ℝ (fun y => sideBlock η (splitEntry (P (Q y)) (v y))) x :=
    ((contDiff_sideBlock hη).differentiable (by simp) _).comp x hu
  have ha := im_conj_mul_fderiv_eq_zero (-(if ε then 1 else -1)) h1 w
  have he := im_conj_mul_fderiv_eq_zero 1 h2 w
  have hq := im_conj_mul_fderiv_eq_zero (if ε then 1 else Complex.I) h3 w
  have h4 := potentialForm_crossMatrix hx hw hP hF hQ hv
    (a := fun y => -(if ε then 1 else -1) * (η / 2 * (1 + splitEntry (P (Q y)) (v y)) : ℝ))
    (e := fun y => 1 * (((η / 2 * (1 + splitEntry (P (Q y)) (v y))) ^ 2 - η ^ 2 : ℝ) : ℂ))
    (q := fun y => (if ε then 1 else Complex.I) * (sideBlock η (splitEntry (P (Q y)) (v y)) : ℂ))
    ((Complex.ofRealCLM.differentiableAt.comp x h1).const_mul _)
    ((Complex.ofRealCLM.differentiableAt.comp x h2).const_mul _)
    ((Complex.ofRealCLM.differentiableAt.comp x h3).const_mul _) hQF hv1
    (mul_ne_zero (by cases ε <;> simp) (Complex.ofReal_ne_zero.2 (sideBlock_pos hη _).ne'))
    (m := fun y => sideMatrix ε η (P (Q y)) (v y)) (by simp only [sideMatrix, neg_mul, one_mul])
  refine h4.trans ?_
  rw [ha, he, hq]
  simp

end Form

end SymplecticKhovanov
