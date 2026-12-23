/-
A condition on lines that turns over the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CrossedSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OpenExtension
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FactorSections

/-!
# Dots that turn

A condition on the slopes of lines may depend on the place in the pair of planes.  Here the slope
turns from a given value to infinity, so that over one part of the planes the condition is the given
one, and over another part it says that the first row of the matrix is zero.  The condition also
makes sense in an extension of the manifold.

## Main definitions

* `SeidelSmith.PointCondition.extend`: a condition in an extension of the manifold.
* `SeidelSmith.turnedMatrix c t`: the matrix that turns the slope `c`.
* `SeidelSmith.turningLine`: the condition on lines whose slope turns.

## Main results

* `SeidelSmith.mem_fibre_turningLine_iff_of_eq`: where the slope is turned to infinity, the points
  that satisfy the condition are those whose first row is zero.
* `SeidelSmith.toFun_turningLine`: where the slope is not turned, the condition is the given one.
* `SeidelSmith.exists_form_turningLine_eq`: the derivative of the condition is surjective.
-/

open Set Matrix
open Manifold (IsChartExtension)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

namespace PointCondition

variable {d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : Z → X}

/-- The condition in an extension of the manifold: the points that satisfy it lie in the
manifold. -/
def extend (h : PointCondition d Z) (hj : IsChartExtension (Fin d → ℂ) j) : PointCondition d X where
  source := j '' h.source
  toFun := Function.extend j h.toFun 0
  isOpen_source := hj.isOpenEmbedding.isOpenMap _ h.isOpen_source
  contMDiffOn := by
    rintro _ ⟨z, hz, rfl⟩
    refine (hj.contMDiffAt_of_comp ?_).contMDiffWithinAt
    rw [Function.extend_comp hj.isOpenEmbedding.injective]
    exact h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hz)

/-- Its fibres. -/
theorem fibre_extend (h : PointCondition d Z) (hj : IsChartExtension (Fin d → ℂ) j) (c : ℂ) :
    (h.extend hj).fibre c = j '' h.fibre c := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hc⟩
    exact ⟨z, ⟨hz, (hj.isOpenEmbedding.injective.extend_apply _ _ z).symm.trans hc⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_image_of_mem j hz.1, (hj.isOpenEmbedding.injective.extend_apply _ _ z).trans hz.2⟩

/-- Its derivative. -/
theorem form_extend (h : PointCondition d Z) (hj : IsChartExtension (Fin d → ℂ) j) {z : Z}
    (hz : z ∈ h.source) : (h.extend hj).form (j z) = h.form z := by
  have h1 := (((h.extend hj).contMDiffOn.contMDiffAt ((h.extend hj).isOpen_source.mem_nhds
    (mem_image_of_mem j hz))).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (h1.comp z (hj.hasMFDerivAt z)).mfderiv
  rw [show (h.extend hj).toFun ∘ j = h.toFun from
    Function.extend_comp hj.isOpenEmbedding.injective _ _] at h2
  exact h2.symm

end PointCondition

section Line

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {v : X → Matrix (Fin 2) (Fin 2) ℂ}
  (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x i j)
  (hS : ∀ x, v x ∈ singularMatrices) {x : X} (hx : x ∈ (lineCondition v hv).fibre 0) {w : Fin d → ℂ}

include hS hx

/-- Where a line has the slope zero, the derivative of the slope is that of the second row. -/
theorem derivAt_eq_mul_form (j : Fin 2) : derivAt (E := Fin d → ℂ) (fun x => v x 1 j) x w =
    v x 0 j * (lineCondition v hv).form x w := by
  have h1 := (((lineCondition v hv).contMDiffOn.contMDiffAt
    ((lineCondition v hv).isOpen_source.mem_nhds hx.1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := h1.mul (((hv 0 j) x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : (fun y => v y 1 j) =ᶠ[𝓝 x] (lineCondition v hv).toFun * fun y => v y 0 j := by
    filter_upwards [(lineCondition v hv).isOpen_source.mem_nhds hx.1] with y hy
    exact (slope_mul (hS y).2 hy j).symm
  have h4 : derivAt (E := Fin d → ℂ) (fun x => v x 1 j) x w =
      slope (v x) * derivAt (fun y => v y 0 j) x w + v x 0 j * (lineCondition v hv).form x w :=
    congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ => L w) (h2.congr_of_eventuallyEq h3).mfderiv
  rw [h4, show slope (v x) = 0 from hx.2, zero_mul, zero_add]

/-- So it is an entry of a matrix that moves the lines. -/
theorem form_lineCondition_eq {T S : Matrix (Fin 2) (Fin 2) ℂ}
    (hw : ∀ j, derivAt (E := Fin d → ℂ) (fun x => v x 1 j) x w = (T * v x - v x * S) 1 j) :
    (lineCondition v hv).form x w = T 1 0 := by
  have h0 : ∀ j, v x 1 j = 0 := fun j => by
    rw [← slope_mul (hS x).2 hx.1, show slope (v x) = 0 from hx.2, zero_mul]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.1
  have h1 := (derivAt_eq_mul_form hv hS hx j).symm.trans (hw j)
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply] at h1
  simp only [Fin.sum_univ_two, h0, mul_zero, zero_mul, add_zero, sub_zero] at h1
  exact mul_left_cancel₀ hj (h1.trans (mul_comm _ _))

end Line

/-- The slope of a line that is sheared. -/
theorem slope_eq_sub {A B : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ} (hA : A 0 ≠ 0)
    (h0 : ∀ j, B 0 j = A 0 j) (h1 : ∀ j, B 1 j = A 1 j - c * A 0 j) : slope B = slope A - c := by
  have h : ∀ i, (B * Bᴴ) i 0 = B i 0 * star (A 0 0) + B i 1 * star (A 0 1) := fun i => by
    rw [mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply, h0, h0]
  have h' : ∀ i, (A * Aᴴ) i 0 = A i 0 * star (A 0 0) + A i 1 * star (A 0 1) := fun i => by
    rw [mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply]
  have h2 := mul_conjTranspose_apply_ne_zero_iff.2 hA
  rw [slope, slope, eq_sub_iff_add_eq, h, h, h0, h0, ← h', div_add' _ _ _ h2, h1, h1]
  congr 1
  rw [h', h']
  ring

/-- The matrix that turns lines by the angle `t`, after it has moved the slope `c` to zero. -/
def turnedMatrix (c : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos t : ℂ), -Real.sin t; Real.sin t, Real.cos t] * !![1, 0; -c, 1]

theorem turnedMatrix_mul_one (c : ℂ) (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (turnedMatrix c t * A) 1 j = Real.sin t * A 0 j + Real.cos t * (A 1 j - c * A 0 j) := by
  simp [turnedMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem turnedMatrix_mul_zero (c : ℂ) (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (turnedMatrix c t * A) 0 j = Real.cos t * A 0 j - Real.sin t * (A 1 j - c * A 0 j) := by
  simp [turnedMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem det_turnedMatrix (c : ℂ) (t : ℝ) : (turnedMatrix c t).det = 1 := by
  have h : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [turnedMatrix, Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  linear_combination h

/-- Singular matrices stay singular. -/
theorem turnedMatrix_mul_mem {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ singularMatrices) (c : ℂ)
    (t : ℝ) : turnedMatrix c t * A ∈ singularMatrices := by
  refine ⟨fun h => hA.1 ?_, by rw [Matrix.det_mul, hA.2, mul_zero]⟩
  have h1 : IsUnit (turnedMatrix c t).det := by simp [det_turnedMatrix]
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1] using
    congrArg ((turnedMatrix c t)⁻¹ * ·) h

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d b : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin b → ℂ) B] (v : M → Matrix (Fin 2) (Fin 2) ℂ)
  (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x i j) (c : ℂ) {k : B → ℝ}
  (hk : ContMDiff 𝓘(ℝ, Fin b → ℂ) 𝓘(ℝ, ℝ) ∞ k)

include hv hk in
theorem contMDiff_turnedMatrix_mul (i j : Fin 2) :
    ContMDiff 𝓘(ℝ, Fin (d + b) → ℂ) 𝓘(ℝ, ℂ) ∞
      fun p : M × B => (turnedMatrix c (k p.2) * v p.1) i j := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => (Real.sin t : ℂ) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  have hc : ContDiff ℝ ∞ fun t : ℝ => (Real.cos t : ℂ) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have h : ContDiff ℝ ∞ fun z : ℝ × ℂ × ℂ =>
      (turnedMatrix c z.1 * !![z.2.1, 0; z.2.2, 0]) i 0 := by
    fin_cases i
    · simp only [Fin.zero_eta, turnedMatrix_mul_zero]
      exact ((hc.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).sub
        ((hs.comp contDiff_fst).mul ((contDiff_snd.comp contDiff_snd).sub
          (contDiff_const.mul (contDiff_fst.comp contDiff_snd))))
    · simp only [Fin.mk_one, turnedMatrix_mul_one]
      exact ((hs.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).add
        ((hc.comp contDiff_fst).mul ((contDiff_snd.comp contDiff_snd).sub
          (contDiff_const.mul (contDiff_fst.comp contDiff_snd))))
  have h1 := (hk.comp (contMDiff_snd.comp contMDiff_ofJoined)).prodMk_space
    (((hv 0 j).comp (contMDiff_fst.comp contMDiff_ofJoined)).prodMk_space
      ((hv 1 j).comp (contMDiff_fst.comp contMDiff_ofJoined)))
  exact (h.contMDiff.comp h1).congr fun p => by simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The condition that the line at the point has the slope `c`, turned by the angle `k`. -/
def turningLine : PointCondition (d + b) (M × B) :=
  lineCondition (fun p => turnedMatrix c (k p.2) * v p.1) (contMDiff_turnedMatrix_mul v hv c hk)

variable {v c hk} {p : M × B}

/-- **The points that satisfy the condition.** -/
theorem mem_fibre_turningLine_iff (hS : v p.1 ∈ singularMatrices) :
    p ∈ (turningLine v hv c hk).fibre 0 ↔ ∀ j, Real.sin (k p.2) * v p.1 0 j +
      Real.cos (k p.2) * (v p.1 1 j - c * v p.1 0 j) = 0 := by
  have h := turnedMatrix_mul_mem hS c (k p.2)
  simp only [← turnedMatrix_mul_one]
  constructor
  · rintro ⟨h1, h2⟩ j
    rw [← slope_mul h.2 h1, show slope _ = 0 from h2, zero_mul]
  · intro h1
    have h2 : (turnedMatrix c (k p.2) * v p.1) 0 ≠ 0 := fun h2 => h.1 (by
      ext i j
      fin_cases i
      exacts [congrFun h2 j, h1 j])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
    exact ⟨h2, (mul_eq_zero.1 ((slope_mul h.2 h2 j).trans (h1 j))).resolve_right hj⟩

/-- Where the condition is turned to the right angle, it says that the first row is zero. -/
theorem mem_fibre_turningLine_iff_of_eq (hS : v p.1 ∈ singularMatrices) (hp : k p.2 = Real.pi / 2) :
    p ∈ (turningLine v hv c hk).fibre 0 ↔ v p.1 0 = 0 := by
  rw [mem_fibre_turningLine_iff hv hS, hp, funext_iff]
  simp

/-- The points that satisfy the condition are a closed subset. -/
theorem isClosed_fibre_turningLine (hS : ∀ x, v x ∈ singularMatrices) :
    IsClosed ((turningLine v hv c hk).fibre 0) :=
  isClosed_fibre_lineCondition (v := fun p : M × B => turnedMatrix c (k p.2) * v p.1) _
    (fun p => turnedMatrix_mul_mem (hS p.1) c _) 0

/-- Where the condition is not turned, it is defined where the slope is. -/
theorem mem_source_turningLine_iff (hp : k p.2 = 0) :
    p ∈ (turningLine v hv c hk).source ↔ p.1 ∈ (lineCondition v hv).source := by
  have h : (turnedMatrix c (k p.2) * v p.1) 0 = v p.1 0 := funext fun j => by
    simp [turnedMatrix_mul_zero, hp]
  exact not_congr (Eq.congr_left h)

/-- Where the condition is not turned, it is the one on the slope. -/
theorem toFun_turningLine (hp : k p.2 = 0) (hp' : p.1 ∈ (lineCondition v hv).source) :
    (turningLine v hv c hk).toFun p = (lineCondition v hv).toFun p.1 - c :=
  slope_eq_sub hp' (fun j => by simp [turnedMatrix_mul_zero, hp])
    fun j => by simp [turnedMatrix_mul_one, hp]

/-- There the first row does not change along the vectors on which the derivative of the condition
is zero. -/
theorem derivAt_eq_zero_of_form_turningLine (hS : ∀ x, v x ∈ singularMatrices)
    (hp : p ∈ (turningLine v hv c hk).fibre 0) (hp' : ∀ᶠ ζ in 𝓝 p.2, k ζ = Real.pi / 2)
    {w : Fin (d + b) → ℂ} (hw : (turningLine v hv c hk).form p w = 0) (j : Fin 2) :
    derivAt (E := Fin (d + b) → ℂ) (fun p : M × B => v p.1 0 j) p w = 0 := by
  have h1 : (fun p : M × B => v p.1 0 j) =ᶠ[𝓝 p] fun p => (turnedMatrix c (k p.2) * v p.1) 1 j := by
    filter_upwards [continuous_snd.continuousAt.eventually hp'] with q hq
    simp [turnedMatrix_mul_one, hq]
  rw [derivAt, h1.mfderiv_eq]
  exact (derivAt_eq_mul_form (contMDiff_turnedMatrix_mul v hv c hk)
    (fun p => turnedMatrix_mul_mem (hS p.1) c _) hp j).trans ((congrArg _ hw).trans (mul_zero _))

/-- The derivative of the condition takes all values on the vectors of the first factor, if the
matrices can be moved by conjugation. -/
theorem exists_form_turningLine_eq (hS : ∀ x, v x ∈ singularMatrices)
    (hp : p ∈ (turningLine v hv c hk).fibre 0) (hconj : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
      ∃ w : Fin d → ℂ, ∀ i j, derivAt (E := Fin d → ℂ) (fun x => v x i j) p.1 w =
        (T * v p.1 - v p.1 * T) i j) (z : ℂ) :
    ∃ w : Fin d → ℂ, (turningLine v hv c hk).form p (joinEquiv d b (w, 0)) = z := by
  set G := turnedMatrix c (k p.2)
  obtain ⟨w, hw⟩ := hconj (G⁻¹ * !![0, 0; z, 0] * G)
  have hGv : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => (G * v x) i j := fun i j => by
    have h : ContDiff ℝ ∞ fun y : ℂ × ℂ => G i 0 * y.1 + G i 1 * y.2 := by fun_prop
    exact (h.comp_contMDiff ((hv 0 j).prodMk_space (hv 1 j))).congr fun x => by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨w, ?_⟩
  have h1 := (((turningLine v hv c hk).contMDiffOn.contMDiffAt
    ((turningLine v hv c hk).isOpen_source.mem_nhds hp.1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (h1.comp p.1 (hasMFDerivAt_fibreInclusion (d := d) (n := b) p.2 p.1)).mfderiv
  have h3 : (turningLine v hv c hk).form p (joinEquiv d b (w, 0)) =
      (lineCondition (fun x => G * v x) hGv).form p.1 w :=
    (congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ => L w) h2).symm
  rw [h3, form_lineCondition_eq hGv (fun x => turnedMatrix_mul_mem (hS x) c _) (T := !![0, 0; z, 0])
    (S := G⁻¹ * !![0, 0; z, 0] * G) hp]
  · simp
  · intro j
    have h := fun i => ((hv i j p.1).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (f := fun x => (v x 0 j, v x 1 j)) p.1
      ((hasFDerivAt_fst.const_mul (G 1 0)).add (hasFDerivAt_snd.const_mul (G 1 1))).hasMFDerivAt
      ⟨(h 0).1.prodMk (h 1).1, (h 0).2.prodMk (h 1).2⟩
    have h5 : (fun x => (G * v x) 1 j) =
        (fun y : ℂ × ℂ => G 1 0 * y.1 + G 1 1 * y.2) ∘ fun x => (v x 0 j, v x 1 j) :=
      funext fun x => by simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h6 : derivAt (E := Fin d → ℂ) (fun x => (G * v x) 1 j) p.1 w =
        G 1 0 * derivAt (E := Fin d → ℂ) (fun x => v x 0 j) p.1 w +
          G 1 1 * derivAt (E := Fin d → ℂ) (fun x => v x 1 j) p.1 w := by
      rw [h5]
      exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ => L w) h4.mfderiv
    have h7 : IsUnit G.det := by simp [G, det_turnedMatrix]
    rw [h6, hw, hw, ← Fin.sum_univ_two (fun i => G 1 i * (_ : Matrix (Fin 2) (Fin 2) ℂ) i j),
      ← Matrix.mul_apply, mul_sub]
    simp only [← mul_assoc, Matrix.mul_nonsing_inv _ h7, one_mul]

end SeidelSmith
