/-
The solid torus of the great circle in the resolved conifold, in formulas.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalTransfer

/-!
# The solid torus of the great circle

The conormal of the great circle, shifted by one, goes by the conifold transition to the matrices
`[[e^{it}(r + 1), -iv], [i v̄, e^{-it}(r - 1)]] / √r` with `r = √(1 + |v|²)`.

## Main results

* `FurtherProofs.OoguriVafa.circleTorus_snd`, `FurtherProofs.OoguriVafa.circleTorus_fst`: the
  matrix and the line of a point of the torus.
-/

open ConifoldTransition Real SkeinCount
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The conormal of the great circle, shifted by one, in the resolved conifold. -/
def circleTorus (x : ℝ × ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  conifoldMap (circleConormal 1 x)

/-- The length of the covector. -/
def radius (v : ℂ) : ℝ := √(1 + ‖v‖ ^ 2)

/-- The covectors are not zero. -/
theorem radius_pos (v : ℂ) : 0 < radius v := sqrt_pos.2 (by positivity)

/-- The square of the length of the covector. -/
theorem radius_sq (v : ℂ) : radius v ^ 2 = 1 + ‖v‖ ^ 2 := sq_sqrt (by positivity)

/-- The covector of a point of the shifted conormal. -/
theorem circleConormal_apply (x : ℝ × ℂ) : circleConormal 1 x =
    (greatCircle x.1, !₂[-sin x.1, cos x.1, x.2.re, x.2.im]) := by
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [circleConormal, displacedTorus]

/-- The shifted conormal lies in the cotangent bundle and misses the zero section. -/
theorem circleConormal_mem (x : ℝ × ℂ) :
    circleConormal 1 x ∈ cotangentSphere ∧ (circleConormal 1 x).2 ≠ 0 := by
  have h := (covectorMap_displacedTorus_facts isKnotFrame_greatCircle one_ne_zero (.refl ℝ _)
    0).2.1 x
  exact h

/-- The length of the covector of a point of the shifted conormal. -/
theorem norm_circleConormal (x : ℝ × ℂ) : ‖(circleConormal 1 x).2‖ = radius x.2 := by
  have h := isKnotFrame_greatCircle.norm_sq_displacedTorus_snd 1 x
  rw [one_pow, ← radius_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (radius_pos _).le).1 h

/-- The matrix of a point of the torus. -/
theorem circleTorus_snd (x : ℝ × ℂ) : (circleTorus x).2 = ((√(radius x.2))⁻¹ : ℝ) •
    ![![(radius x.2 + 1 : ℝ) * Complex.exp (x.1 * Complex.I), -(Complex.I * x.2)],
      ![Complex.I * conj x.2, (radius x.2 - 1 : ℝ) * Complex.exp (-(x.1 * Complex.I))]] := by
  have hr := radius_pos x.2
  obtain ⟨g, hg, hgr⟩ : ∃ g : ℝ, 0 < g ∧ radius x.2 = g ^ 2 :=
    ⟨√(radius x.2), sqrt_pos.2 hr, (sq_sqrt hr.le).symm⟩
  have h1 : (circleTorus x).2 = quadricMatrix (conePoint (circleConormal 1 x)) := by
    rw [circleTorus, conifoldMap_eq (circleConormal_mem x).1 (circleConormal_mem x).2]
    rfl
  have he : Complex.exp (x.1 * Complex.I) = cos x.1 + sin x.1 * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he' : Complex.exp (-(x.1 * Complex.I)) = cos x.1 - sin x.1 * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  rw [h1, he, he']
  have hz : ∀ k, conePoint (circleConormal 1 x) k = (√(radius x.2) * greatCircle x.1 k : ℝ) -
      (((!₂[-sin x.1, cos x.1, x.2.re, x.2.im] : EuclideanSpace ℝ (Fin 4)) k / √(radius x.2) : ℝ) :
        ℂ) * Complex.I := fun k => by
    rw [conePoint, norm_circleConormal, circleConormal_apply]
  rw [hgr, sqrt_sq hg.le] at hz ⊢
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quadricMatrix, hz, greatCircle, -Complex.ofReal_pow, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;> field_simp <;> ring

/-- The torus lies in the resolved conifold off the zero section. -/
theorem circleTorus_mem (x : ℝ × ℂ) : circleTorus x ∈ resolvedConifold \ zeroSection :=
  conifoldMap_mem (circleConormal_mem x).1 (circleConormal_mem x).2

/-- The squared entries of the matrix of a point of the torus add up to `4 r`. -/
theorem sum_normSq_circleTorus (x : ℝ × ℂ) :
    ∑ i, ∑ j, Complex.normSq ((circleTorus x).2 i j) = 4 * radius x.2 := by
  rw [circleTorus, sum_normSq_conifoldMap (circleConormal_mem x).1 (circleConormal_mem x).2,
    norm_circleConormal]

/-- The line of a point of the torus. -/
theorem circleTorus_fst (x : ℝ × ℂ) : (circleTorus x).1 =
    ![(((radius x.2)⁻¹ : ℝ) * (Complex.I * conj x.2 * Complex.exp (-(x.1 * Complex.I)))).re,
      (((radius x.2)⁻¹ : ℝ) * (Complex.I * conj x.2 * Complex.exp (-(x.1 * Complex.I)))).im,
      (radius x.2)⁻¹] := by
  have hr := radius_pos x.2
  have hm := circleTorus_mem x
  have h0 := sum_normSq_circleTorus x
  have h1 : (circleTorus x).1 = columnLine (circleTorus x).2 :=
    (columnLine_eq hm.1 fun h => hm.2 ⟨hm.1, h⟩).symm
  obtain ⟨g, hg, hgr⟩ : ∃ g : ℝ, 0 < g ∧ radius x.2 = g ^ 2 :=
    ⟨√(radius x.2), sqrt_pos.2 hr, (sq_sqrt hr.le).symm⟩
  have h2 := circleTorus_snd x
  rw [hgr, sqrt_sq hg.le] at h2
  have hc : ∑ j, (circleTorus x).2 1 j * conj ((circleTorus x).2 0 j) =
      2 * (Complex.I * conj x.2 * Complex.exp (-(x.1 * Complex.I))) := by
    have he : conj (Complex.exp (x.1 * Complex.I)) = Complex.exp (-(x.1 * Complex.I)) := by
      rw [← Complex.exp_conj]
      simp
    have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    simp [h2, Fin.sum_univ_two, he]
    field_simp
    ring
  have hd : (∑ j, Complex.normSq ((circleTorus x).2 0 j)) -
      ∑ j, Complex.normSq ((circleTorus x).2 1 j) = 4 := by
    have he : Complex.normSq (Complex.exp (x.1 * Complex.I)) = 1 ∧
        Complex.normSq (Complex.exp (-(x.1 * Complex.I))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.norm_exp]
      simp
    have h3 : Complex.normSq (((g ^ 2 : ℝ) : ℂ) + 1) = (g ^ 2 + 1) ^ 2 ∧
        Complex.normSq (((g ^ 2 : ℝ) : ℂ) - 1) = (g ^ 2 - 1) ^ 2 := by
      constructor <;> simp [Complex.normSq_apply, -Complex.ofReal_pow] <;> ring
    simp [h2, Fin.sum_univ_two, he.1, he.2, h3.1, h3.2, -Complex.ofReal_pow]
    field_simp
    ring
  rw [h1, columnLine, h0, hc, hd]
  funext k
  fin_cases k <;> simp <;> field_simp <;> ring

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
