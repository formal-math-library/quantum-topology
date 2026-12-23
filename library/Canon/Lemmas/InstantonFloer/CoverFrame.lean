/-
Frames of the double covers branched along a surface.
-/
import Canon.Lemmas.InstantonFloer.SelfDualSmooth
import Canon.Lemmas.FurtherProofs.SingularCobordism.RootForm
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.ExactStructure

/-!
# Frames of a double cover

Let `ζ` be an equation of the surface `S` in `ℝ × S³`.  Two constant functionals and the two parts
of the differential of `ζ` form a coframe near a point of `S`, and the double cover `w² = ζ` has the
frame whose last two vectors have the last coordinates `1` and `i`.

## Main definitions and results

* `surfaceCoframe s₀ s₁ ζ`, `coverFrame s₀ s₁ ζ`: the coframe and the frame.
* `exists_coverGram`: in the frame the metric of an orbifold is smooth.
-/

open Matrix Filter Topology
open scoped Quaternion ContDiff

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold (IsCoverMetric exists_bilinear)
open FurtherProofs.SingularCube (surfaceDeriv_eq_sum liftVector_add liftVector_smul)

/-- The matrix whose rows are two constant functionals and the two parts of the differential of the
equation `ζ`. -/
def surfaceCoframe (s₀ s₁ : Fin 4 → ℝ) (ζ : ℝ → ℍ[ℝ] → ℂ) (p : ℝ × ℍ[ℝ]) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![s₀, s₁, fun μ => (surfaceDeriv ζ p (Pi.single μ 1)).re,
    fun μ => (surfaceDeriv ζ p (Pi.single μ 1)).im]

/-- The differential `z ↦ 2 w z` of the square on the last two coordinates. -/
def branchMatrix (w : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2 * w.re, -2 * w.im; 0, 0, 2 * w.im, 2 * w.re]

variable {s₀ s₁ : Fin 4 → ℝ} {ζ : ℝ → ℍ[ℝ] → ℂ} {p : ℝ × ℍ[ℝ]}

/-- The coframe on a vector. -/
theorem surfaceCoframe_mulVec (c : Fin 4 → ℝ) : surfaceCoframe s₀ s₁ ζ p *ᵥ c =
    ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, (surfaceDeriv ζ p c).re, (surfaceDeriv ζ p c).im] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp [surfaceCoframe, Matrix.mulVec, dotProduct, surfaceDeriv_eq_sum ζ p c, mul_comm]
  · simp [surfaceCoframe, Matrix.mulVec, dotProduct, surfaceDeriv_eq_sum ζ p c, mul_comm]

theorem branchMatrix_mulVec (w : ℂ) (a : Fin 4 → ℝ) : branchMatrix w *ᵥ a =
    ![a 0, a 1, (2 * w * ⟨a 2, a 3⟩).re, (2 * w * ⟨a 2, a 3⟩).im] := by
  ext i
  fin_cases i <;> simp [branchMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ring
  · ring

theorem det_branchMatrix (w : ℂ) : (branchMatrix w).det = 4 * ‖w‖ ^ 2 := by
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [branchMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  ring

variable (s₀ s₁ ζ) in
/-- The frame of the double cover of `ζ` whose last two vectors have the last coordinates `1` and
`i`, given by the components of its projection to `ℝ × S³`. -/
def coverFrame (q : ℝ × ℍ[ℝ] × ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1)))⁻¹ * branchMatrix q.2.2

variable (s₀ s₁ ζ) in
/-- The vector of the double cover with the components `a` in the frame. -/
def coverVector (q : ℝ × ℍ[ℝ] × ℂ) (a : Fin 4 → ℝ) : ℝ × ℍ[ℝ] × ℂ :=
  liftVector q.2.1 (coverFrame s₀ s₁ ζ q *ᵥ a) ⟨a 2, a 3⟩

/-- The differential of the equation on the vectors of the frame. -/
theorem surfaceDeriv_coverFrame {q : ℝ × ℍ[ℝ] × ℂ} (hq : ‖q.2.1‖ = 1)
    (h : (surfaceCoframe s₀ s₁ ζ (q.1, q.2.1)).det ≠ 0) (a : Fin 4 → ℝ) :
    surfaceDeriv ζ (q.1, q.2.1) (coverFrame s₀ s₁ ζ q *ᵥ a) = 2 * q.2.2 * ⟨a 2, a 3⟩ := by
  have h1 := surfaceCoframe_mulVec (s₀ := s₀) (s₁ := s₁) (ζ := ζ) (p := (q.1, q.2.1))
    (coverFrame s₀ s₁ ζ q *ᵥ a)
  rw [coverFrame, toCylinder_of_norm_eq_one (p := (q.1, q.2.1)) hq, mulVec_mulVec,
    Matrix.mul_nonsing_inv_cancel_left _ _ h.isUnit, branchMatrix_mulVec] at h1
  rw [coverFrame, toCylinder_of_norm_eq_one (p := (q.1, q.2.1)) hq]
  exact Complex.ext (congrFun h1 2).symm (congrFun h1 3).symm

/-- The coframe depends smoothly on the point. -/
theorem contDiffAt_surfaceCoframe {S U : Set (ℝ × ℍ[ℝ])} (hζ : IsSurfaceFunctionOn S U ζ)
    (hp : p ∈ overCylinder U) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p => surfaceCoframe s₀ s₁ ζ (toCylinder p) i j) p := by
  have h1 (μ : Fin 4) : ContDiffAt ℝ ∞
      (fun p => surfaceDeriv ζ (toCylinder p) (Pi.single μ 1)) p :=
    (contDiffOn_surfaceDeriv hζ.1 hζ.2.1 (c := fun _ => Pi.single μ 1) contDiffOn_const).contDiffAt
      ((isOpen_overCylinder hζ.1).mem_nhds hp)
  fin_cases i
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact Complex.reCLM.contDiff.contDiffAt.comp p (h1 j)
  · exact Complex.imCLM.contDiff.contDiffAt.comp p (h1 j)

/-- The coframe is positive near a point at which it is positive. -/
theorem eventually_det_surfaceCoframe {S U : Set (ℝ × ℍ[ℝ])} (hζ : IsSurfaceFunctionOn S U ζ)
    (hpU : p ∈ U) (hp : ‖p.2‖ = 1) (h : 0 < (surfaceCoframe s₀ s₁ ζ p).det) :
    ∀ᶠ p in 𝓝 p, ‖p.2‖ = 1 → 0 < (surfaceCoframe s₀ s₁ ζ p).det := by
  have hp0 : toCylinder p = p := toCylinder_of_norm_eq_one hp
  have hpU : p ∈ overCylinder U := ⟨fun h0 => by simp [h0] at hp, by rwa [hp0]⟩
  have h1 := (contDiffAt_det (contDiffAt_surfaceCoframe (s₀ := s₀) (s₁ := s₁) hζ
    hpU)).continuousAt.eventually_const_lt
      (show 0 < (surfaceCoframe s₀ s₁ ζ (toCylinder p)).det by rwa [hp0])
  exact h1.mono fun p hp h => by rwa [toCylinder_of_norm_eq_one h] at hp

/-- An endomorphism that preserves the tangent plane of the surface has a block triangular matrix in
the coframe. -/
theorem surfaceCoframe_conj_apply {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hdet : (surfaceCoframe s₀ s₁ ζ p).det ≠ 0)
    (hT : ∀ c, surfaceDeriv ζ p c = 0 → surfaceDeriv ζ p (B *ᵥ c) = 0) {i j : Fin 4}
    (hi : i.val / 2 = 1) (hj : j.val / 2 = 0) :
    (surfaceCoframe s₀ s₁ ζ p * B * (surfaceCoframe s₀ s₁ ζ p)⁻¹) i j = 0 := by
  set c := (surfaceCoframe s₀ s₁ ζ p)⁻¹ *ᵥ Pi.single j 1 with hc
  have h1 : surfaceCoframe s₀ s₁ ζ p *ᵥ c = Pi.single j 1 := by
    rw [hc, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, one_mulVec]
  rw [surfaceCoframe_mulVec] at h1
  have h2 := hT c (Complex.ext ((congrFun h1 2).trans
    (Pi.single_eq_of_ne (by rintro rfl; simp at hj) _)) ((congrFun h1 3).trans
    (Pi.single_eq_of_ne (by rintro rfl; simp at hj) _)))
  have h3 : (surfaceCoframe s₀ s₁ ζ p * B * (surfaceCoframe s₀ s₁ ζ p)⁻¹) i j =
      (surfaceCoframe s₀ s₁ ζ p *ᵥ (B *ᵥ c)) i := by
    rw [hc, mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    rfl
  rw [h3, surfaceCoframe_mulVec, h2]
  fin_cases i
  exacts [absurd hi (by decide), absurd hi (by decide), rfl, rfl]

/-- The points of the double cover off the branch points do not lie over the surface. -/
theorem notMem_of_mem_doubleCover {S U : Set (ℝ × ℍ[ℝ])} (hζ : IsSurfaceFunctionOn S U ζ)
    {q : ℝ × ℍ[ℝ] × ℂ} (hq : q ∈ doubleCover U ζ) (hw : q.2.2 ≠ 0) : (q.1, q.2.1) ∉ S := fun h => by
  have h1 := hq.2.2
  rw [(hζ.2.2.1 _ _ hq.1 hq.2.1).2 h] at h1
  exact hw (by simpa using h1)

/-- The frame depends smoothly on the point. -/
theorem contDiffAt_coverFrame {S U : Set (ℝ × ℍ[ℝ])} (hζ : IsSurfaceFunctionOn S U ζ)
    {q : ℝ × ℍ[ℝ] × ℂ} (hq : (q.1, q.2.1) ∈ overCylinder U)
    (h : (surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1))).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun q => coverFrame s₀ s₁ ζ q i j) q := by
  have h1 (i j : Fin 4) : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] × ℂ =>
      surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1)) i j) q :=
    ContDiffAt.comp q (f := fun q : ℝ × ℍ[ℝ] × ℂ => (q.1, q.2.1))
      (contDiffAt_surfaceCoframe hζ hq i j) (by fun_prop)
  refine contDiffAt_mul_apply (contDiffAt_inv_apply h1 h) (fun i j => ?_) i j
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℍ[ℝ] × ℂ => q.2.2 := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] × ℂ => q.2.2.re) q :=
    (Complex.reCLM.contDiff.comp h0).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] × ℂ => q.2.2.im) q :=
    (Complex.imCLM.contDiff.comp h0).contDiffAt
  fin_cases i <;> fin_cases j <;> simp [branchMatrix] <;> fun_prop

/-- The vectors with constant components depend smoothly on the point. -/
theorem contDiffAt_coverVector {S U : Set (ℝ × ℍ[ℝ])} (hζ : IsSurfaceFunctionOn S U ζ)
    {q : ℝ × ℍ[ℝ] × ℂ} (hq : (q.1, q.2.1) ∈ overCylinder U)
    (h : (surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1))).det ≠ 0) (a : Fin 4 → ℝ) :
    ContDiffAt ℝ ∞ (fun q => coverVector s₀ s₁ ζ q a) q := by
  have h1 (i : Fin 4) : ContDiffAt ℝ ∞ (fun q => (coverFrame s₀ s₁ ζ q *ᵥ a) i) q := by
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (contDiffAt_coverFrame hζ hq h i j).mul contDiffAt_const
  exact (h1 0).prodMk ((ContDiffAt.sum fun k _ => (h1 k.succ).smul (by fun_prop)).prodMk
    contDiffAt_const)

theorem coverVector_add (q : ℝ × ℍ[ℝ] × ℂ) (a b : Fin 4 → ℝ) :
    coverVector s₀ s₁ ζ q (a + b) = coverVector s₀ s₁ ζ q a + coverVector s₀ s₁ ζ q b := by
  rw [coverVector, mulVec_add, coverVector, coverVector, ← liftVector_add]
  rfl

theorem coverVector_smul (q : ℝ × ℍ[ℝ] × ℂ) (r : ℝ) (a : Fin 4 → ℝ) :
    coverVector s₀ s₁ ζ q (r • a) = r • coverVector s₀ s₁ ζ q a := by
  rw [coverVector, mulVec_smul, coverVector, ← liftVector_smul]
  congr 1
  apply Complex.ext <;> simp

/-- Symmetric matrices with the same quadratic form are equal. -/
theorem eq_of_dotProduct_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n] {M N : Matrix n n ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (h : ∀ a, a ⬝ᵥ M *ᵥ a = a ⬝ᵥ N *ᵥ a) : M = N := by
  ext i j
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  simp [mulVec_add] at h1 h2 h3
  linarith [hM.apply i j, hN.apply i j]

/-- **The metric of the double cover** in the frame. -/
theorem exists_coverGram {S U : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    {Q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ} (hQ : IsCoverMetric G U ζ Q)
    (hG : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (G t x).IsSymm) (hζ : IsSurfaceFunctionOn S U ζ)
    (s₀ s₁ : Fin 4 → ℝ) : ∃ g : ℝ × ℍ[ℝ] × ℂ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ q, (q.1, q.2.1) ∈ overCylinder U →
        (surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1))).det ≠ 0 →
          ∀ i j, ContDiffAt ℝ ∞ (fun q => g q i j) q) ∧
      ∀ q ∈ doubleCover U ζ, (surfaceCoframe s₀ s₁ ζ (q.1, q.2.1)).det ≠ 0 → (g q).PosDef ∧
        (q.2.2 ≠ 0 → g q = (coverFrame s₀ s₁ ζ q)ᵀ * G q.1 q.2.1 * coverFrame s₀ s₁ ζ q) := by
  obtain ⟨B, hB, hBs, hBQ⟩ := exists_bilinear hQ.contDiff hQ.apply_smul
  let e (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1
  let g (q : ℝ × ℍ[ℝ] × ℂ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    B q (coverVector s₀ s₁ ζ q (e i)) (coverVector s₀ s₁ ζ q (e j))
  have hg (q : ℝ × ℍ[ℝ] × ℂ) (a b : Fin 4 → ℝ) :
      a ⬝ᵥ g q *ᵥ b = B q (coverVector s₀ s₁ ζ q a) (coverVector s₀ s₁ ζ q b) := by
    let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × ℍ[ℝ] × ℂ :=
      ⟨⟨coverVector s₀ s₁ ζ q, coverVector_add q⟩, coverVector_smul q⟩
    show _ = B q (L a) (L b)
    rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, mulVec_sum, dotProduct_sum, sum_dotProduct, mulVec_smul, dotProduct_smul,
      smul_dotProduct]
    refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_single_one, single_one_dotProduct]
    rfl
  have hsym (q : ℝ × ℍ[ℝ] × ℂ) : (g q).IsSymm := by
    ext i j
    exact hBs _ _ _
  refine ⟨g, fun q hq h i j => ?_, fun q hq h => ⟨?_, fun hw => ?_⟩⟩
  · exact ((hB.contDiffAt.clm_apply (contDiffAt_coverVector hζ hq h (e i))).clm_apply
      (contDiffAt_coverVector hζ hq h (e j)))
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (hsym q)) fun a ha => ?_
    rw [star_trivial, hg, hBQ]
    refine hQ.pos hq (surfaceDeriv_coverFrame hq.1 h a).symm (not_and_or.1 fun h0 => ha ?_)
    have h1 := congrArg (surfaceCoframe s₀ s₁ ζ (q.1, q.2.1) *ᵥ ·) h0.1
    simp only [coverFrame, toCylinder_of_norm_eq_one (p := (q.1, q.2.1)) hq.1, mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_left _ _ h.isUnit, branchMatrix_mulVec, mulVec_zero] at h1
    ext i
    fin_cases i
    exacts [congrFun h1 0, congrFun h1 1, congrArg Complex.re h0.2, congrArg Complex.im h0.2]
  · have hS := notMem_of_mem_doubleCover hζ hq hw
    refine eq_of_dotProduct_mulVec_eq (hsym q) ?_ fun a => ?_
    · have := (hG _ _ hq.1 hS).eq
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, this, transpose_transpose, Matrix.mul_assoc]
    · rw [hg, hBQ, ← mulVec_dotProduct_mulVec]
      have h1 := hQ.sum_eq (coverFrame s₀ s₁ ζ q *ᵥ a) hq hw
      rw [surfaceDeriv_coverFrame hq.1 h, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hw)] at h1
      refine h1.symm.trans ?_
      generalize coverFrame s₀ s₁ ζ q *ᵥ a = c
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

end SingularInstanton
