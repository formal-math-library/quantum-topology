/-
First properties of the conifold transition between the cotangent bundle of the three-sphere and
the resolved conifold.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The conifold transition

The transition is, on `T^*S³ ∖ S³`, the map `coneLift`: the matrix of `z` with the line of its
columns, and near that set this after the retraction.  So it is smooth there, sends `T^*S³ ∖ S³`
to the resolved conifold off its zero section, commutes with the radial flows, and has the smooth
left inverse that reads the covector off the point `z` of the cone: `q = Re z / √|p|`,
`p = -√|p| Im z`, `|p| = ∑ |zᵢ|² / 2`.

## Main definitions

* `ConifoldTransition.quadricMatrix`, `ConifoldTransition.columnLine`: the matrix of a point of
  `ℂ⁴` and the line of a matrix of rank one.
* `ConifoldTransition.coneLift`: the transition in formulas.
* `ConifoldTransition.conifoldInverse`: the left inverse of the transition.

## Main results

* `ConifoldTransition.canonicalForm_apply`: the canonical form is constant.
* `ConifoldTransition.contDiffAt_conifoldMap`, `ConifoldTransition.conifoldMap_mem`,
  `ConifoldTransition.injOn_conifoldMap`, `ConifoldTransition.conifoldMap_liouvilleFlow`.
* `ConifoldTransition.fderiv_conifoldMap_mem`, `ConifoldTransition.injOn_fderiv_conifoldMap`: the
  differential maps tangent spaces injectively to tangent spaces.
* `ConifoldTransition.conifoldDiscrepancy_tangent`: the discrepancy on tangent vectors.
-/

open scoped RealInnerProductSpace ContDiff Matrix Topology
open Real Filter

noncomputable section

namespace ConifoldTransition

/-- The canonical form is `dp ∧ dq`. -/
theorem canonicalForm_apply (x u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    canonicalForm x ![u, v] = ⟪u.2, v.1⟫ - ⟪v.2, u.1⟫ := by
  have hd : DifferentiableAt ℝ liouvilleOneForm x := by
    let e : ((EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ) →L[ℝ]
        ((EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := innerSL ℝ
    exact e.differentiableAt.comp x
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) ℝ).flip
          (ContinuousLinearMap.fst ℝ _ _)).differentiableAt.comp x
        (L.differentiableAt.comp x differentiableAt_snd))
  have key : ∀ w z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      fderiv ℝ (fun y => liouvilleOneForm y ![z]) x w = ⟪w.2, z.1⟫ := fun w z => by
    rw [show (fun y => liouvilleOneForm y ![z]) = fun y => ⟪y.2, z.1⟫ from funext fun y => by
      simp [liouvilleOneForm], fderiv_inner_apply ℝ differentiableAt_snd (differentiableAt_const _)]
    simp [fderiv_snd]
  rw [canonicalForm, extDeriv_apply hd, Fin.sum_univ_two,
    show Fin.removeNth 0 ![u, v] = ![v] from funext fun i => by fin_cases i; rfl,
    show Fin.removeNth 1 ![u, v] = ![u] from funext fun i => by fin_cases i; rfl]
  simp [key, sub_eq_add_neg]

/-- The canonical form does not depend on the point. -/
theorem canonicalForm_eq_const : canonicalForm = fun _ => canonicalForm (0, 0) :=
  funext fun y => ContinuousAlternatingMap.ext fun v => by
    rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl, canonicalForm_apply,
      canonicalForm_apply]

/-- The matrix `[[z₀ + i z₁, z₂ + i z₃], [-z₂ + i z₃, z₀ - i z₁]]`, of determinant `∑ zᵢ²`. -/
def quadricMatrix (z : Fin 4 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  ![![z 0 + Complex.I * z 1, z 2 + Complex.I * z 3],
    ![-z 2 + Complex.I * z 3, z 0 - Complex.I * z 1]]

/-- The unit vector of the line spanned by the columns of a nonzero matrix of rank at most one. -/
def columnLine (W : Fin 2 → Fin 2 → ℂ) : Fin 3 → ℝ :=
  let T := ∑ i, ∑ j, Complex.normSq (W i j)
  let c := ∑ j, W 1 j * (starRingEnd ℂ) (W 0 j)
  ![2 * c.re / T, 2 * c.im / T,
    ((∑ j, Complex.normSq (W 0 j)) - ∑ j, Complex.normSq (W 1 j)) / T]

/-- The transition in formulas: the matrix of the point of the cone with the line of its
columns. -/
def coneLift (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (columnLine (quadricMatrix (conePoint a)), quadricMatrix (conePoint a))

/-! ### The retraction onto `T^*S³` -/

/-- The retraction fixes `T^*S³`. -/
theorem cotangentRetraction_eq {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) : cotangentRetraction a = a :=
  Prod.ext (by simp [cotangentRetraction, ha.1]) (by simp [cotangentRetraction, ha.2])

/-- A point of `T^*S³` has a nonzero base point. -/
theorem fst_ne_zero {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) : a.1 ≠ 0 := fun h => by simpa [h] using ha.1

/-- The retraction lands in `T^*S³`. -/
theorem cotangentRetraction_mem {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hb : b.1 ≠ 0) : cotangentRetraction b ∈ cotangentSphere := by
  have h : ‖b.1‖ ≠ 0 := norm_ne_zero_iff.2 hb
  refine ⟨by simp [cotangentRetraction, norm_smul, h], ?_⟩
  simp [cotangentRetraction, inner_smul_left, inner_sub_right, inner_smul_right]
  field_simp
  ring

/-- The retraction is smooth off `q = 0`. -/
theorem contDiffAt_cotangentRetraction {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hb : b.1 ≠ 0) : ContDiffAt ℝ ∞ cotangentRetraction b := by
  have h1 : ContDiffAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => ‖y.1‖) b :=
    contDiffAt_fst.norm ℝ hb
  exact ((h1.inv (norm_ne_zero_iff.2 hb)).smul contDiffAt_fst).prodMk
    (contDiffAt_snd.sub (((contDiffAt_fst.inner ℝ contDiffAt_snd).div (h1.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hb))).smul contDiffAt_fst))

/-- A map into `T^*S³` differentiates into its tangent spaces. -/
theorem fderiv_mem_cotangentSphereTangent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {x : X}
    (hf : DifferentiableAt ℝ f x) (hmem : ∀ᶠ y in 𝓝 x, f y ∈ cotangentSphere) (v : X) :
    fderiv ℝ f x v ∈ cotangentSphereTangent (f x) := by
  have h1 : fderiv ℝ (fun y => ⟪(f y).1, (f y).1⟫) x v = 0 := by
    rw [EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) (by
      filter_upwards [hmem] with y hy
      rw [real_inner_self_eq_norm_sq, hy.1, one_pow])]
    simp
  have h2 : fderiv ℝ (fun y => ⟪(f y).1, (f y).2⟫) x v = 0 := by
    rw [EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) (by
      filter_upwards [hmem] with y hy using hy.2)]
    simp
  rw [fderiv_inner_apply ℝ hf.fst hf.fst, fderiv.fst hf] at h1
  rw [fderiv_inner_apply ℝ hf.fst hf.snd, fderiv.fst hf, fderiv.snd hf] at h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at h1 h2
  rw [real_inner_comm (f x).1 (fderiv ℝ f x v).1] at h1
  exact ⟨by linarith, by linarith⟩

/-- On tangent vectors of `T^*S³` the retraction differentiates to the identity. -/
theorem fderiv_cotangentRetraction_tangent
    {a v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere)
    (hv : v ∈ cotangentSphereTangent a) : fderiv ℝ cotangentRetraction a v = v := by
  have hc : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have h₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt 0 hc
  have h₂ := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt 0 hc
  have hn : HasDerivAt (fun t : ℝ => ‖(a + t • v).1‖) 0 0 := by
    simpa [Function.comp_def, hv.1, Real.sqrt_sq] using h₁.norm_sq.sqrt (by simp [ha.1])
  have hd := ((contDiffAt_cotangentRetraction (fst_ne_zero ha)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hexp := ((hn.inv (by simp [ha.1])).smul h₁).prodMk
    (h₂.sub (((h₁.inner ℝ h₂).div (hn.pow 2) (by simp [ha.1])).smul h₁))
  refine (hd.unique hexp).trans ?_
  have h2 : ⟪a.1, v.2⟫ + ⟪v.1, a.2⟫ = 0 := by linarith [hv.2]
  simp [ha.1, ha.2, h2]

/-! ### The transition -/

/-- The squared entries of the matrix of the transition add up to `2 |p| (|q|² + 1)`. -/
theorem sum_normSq_quadricMatrix_conePoint
    {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hp : a.2 ≠ 0) :
    ∑ i, ∑ j, Complex.normSq (quadricMatrix (conePoint a) i j) =
      2 * ‖a.2‖ * (‖a.1‖ ^ 2 + 1) := by
  have h1 := EuclideanSpace.real_norm_sq_eq a.1
  have h2 := EuclideanSpace.real_norm_sq_eq a.2
  rw [Fin.sum_univ_four] at h1 h2
  have hg : √‖a.2‖ ^ 2 = ‖a.2‖ := sq_sqrt (norm_nonneg _)
  have hg0 : √‖a.2‖ ≠ 0 := by positivity
  simp only [quadricMatrix, conePoint, Fin.sum_univ_two, Complex.normSq_apply]
  simp
  generalize √‖a.2‖ = g at hg hg0
  rw [← hg] at h2 ⊢
  field_simp
  linear_combination (-2 * g ^ 4) * h1 - 2 * h2

/-- On `T^*S³` the squared entries of the image add up to `4 |p|`. -/
theorem sum_normSq_coneLift {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) :
    ∑ i, ∑ j, Complex.normSq ((coneLift a).2 i j) = 4 * ‖a.2‖ := by
  rw [show (coneLift a).2 = quadricMatrix (conePoint a) from rfl,
    sum_normSq_quadricMatrix_conePoint hp, ha.1]
  ring

/-- The formula is smooth wherever the covector is not zero. -/
theorem contDiffAt_coneLift {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hp : a.2 ≠ 0) : ContDiffAt ℝ ∞ coneLift a := by
  have hg : ContDiffAt ℝ ∞
      (fun b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => √‖b.2‖) a :=
    (contDiffAt_snd.norm ℝ hp).sqrt (norm_ne_zero_iff.2 hp)
  have hz : ∀ k, ContDiffAt ℝ ∞ (fun b => conePoint b k) a := fun k =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp a (hg.mul (((EuclideanSpace.proj k).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)))).contDiff.contDiffAt))).sub
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp a ((((EuclideanSpace.proj k).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)))).contDiff.contDiffAt).div hg (by positivity))).mul
      contDiffAt_const)
  have hW : ∀ i j, ContDiffAt ℝ ∞ (fun b => quadricMatrix (conePoint b) i j) a := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [quadricMatrix]
    exacts [(hz 0).add (contDiffAt_const.mul (hz 1)), (hz 2).add (contDiffAt_const.mul (hz 3)),
      (hz 2).neg.add (contDiffAt_const.mul (hz 3)), (hz 0).sub (contDiffAt_const.mul (hz 1))]
  have hn : ∀ i j,
      ContDiffAt ℝ ∞ (fun b => Complex.normSq (quadricMatrix (conePoint b) i j)) a := by
    intro i j
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp a (hW i j)).mul
      (Complex.reCLM.contDiff.contDiffAt.comp a (hW i j))).add
      ((Complex.imCLM.contDiff.contDiffAt.comp a (hW i j)).mul
      (Complex.imCLM.contDiff.contDiffAt.comp a (hW i j)))
  have hT : ContDiffAt ℝ ∞
      (fun b => ∑ i, ∑ j, Complex.normSq (quadricMatrix (conePoint b) i j)) a :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => hn i j
  have hT0 : ∑ i, ∑ j, Complex.normSq (quadricMatrix (conePoint a) i j) ≠ 0 := by
    rw [sum_normSq_quadricMatrix_conePoint hp]
    positivity
  have hc : ContDiffAt ℝ ∞ (fun b => ∑ j, quadricMatrix (conePoint b) 1 j *
      (starRingEnd ℂ) (quadricMatrix (conePoint b) 0 j)) a :=
    ContDiffAt.sum fun j _ => (hW 1 j).mul (Complex.conjCLE.contDiff.contDiffAt.comp a (hW 0 j))
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_)
    (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => hW i j)
  fin_cases i <;> simp only [columnLine, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exacts [(contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp a hc)).div hT hT0,
    (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp a hc)).div hT hT0,
    ((ContDiffAt.sum fun j _ => hn 0 j).sub (ContDiffAt.sum fun j _ => hn 1 j)).div hT hT0]

/-- Membership in the resolved conifold, column by column. -/
theorem mem_resolvedConifold_iff (n : Fin 3 → ℝ) (W : Fin 2 → Fin 2 → ℂ) :
    (n, W) ∈ resolvedConifold ↔
      n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 ∧ ∀ j,
        ((n 0 : ℂ) - n 1 * Complex.I) * W 1 j = (1 - n 2) * W 0 j ∧
        ((n 0 : ℂ) + n 1 * Complex.I) * W 0 j = (1 + n 2) * W 1 j := by
  simp only [resolvedConifold, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_three]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h => ?_⟩
  · have h0 := congrFun (congrFun h 0) j
    have h1 := congrFun (congrFun h 1) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
    simp [lineProjection] at h0 h1
    exact ⟨by linear_combination 2 * h0, by linear_combination 2 * h1⟩
  · funext i j
    obtain ⟨a, b⟩ := h j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [lineProjection]
    · linear_combination a / 2
    · linear_combination b / 2

/-- A nonzero matrix of determinant zero with the line of its columns is a point of the resolved
conifold. -/
theorem columnLine_mem {W : Fin 2 → Fin 2 → ℂ} (hdet : W 0 0 * W 1 1 - W 0 1 * W 1 0 = 0)
    (hT : ∑ i, ∑ j, Complex.normSq (W i j) ≠ 0) : (columnLine W, W) ∈ resolvedConifold := by
  obtain ⟨T, hTdef⟩ : ∃ T, T = ∑ i, ∑ j, Complex.normSq (W i j) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ j, W 1 j * (starRingEnd ℂ) (W 0 j) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, Complex.normSq (W 0 j) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, Complex.normSq (W 1 j) := ⟨_, rfl⟩
  have hAB : T = A + B := by rw [hTdef, hA, hB, Fin.sum_univ_two]
  rw [← hTdef] at hT
  have hline : columnLine W = ![2 * c.re / T, 2 * c.im / T, (A - B) / T] := by
    rw [hTdef, hc, hA, hB]
    rfl
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  rw [hline, mem_resolvedConifold_iff]
  refine ⟨?_, fun j => ?_⟩
  · have hlag : A * B = c.re ^ 2 + c.im ^ 2 := by
      have : Complex.normSq (W 0 0 * W 1 1 - W 0 1 * W 1 0) = 0 := by rw [hdet, map_zero]
      rw [hA, hB, hc]
      simp [Fin.sum_univ_two, Complex.normSq_apply] at this ⊢
      linear_combination this
    simp
    field_simp
    rw [hAB]
    linear_combination (-4) * hlag
  · have key : c * W 0 j = (A : ℂ) * W 1 j ∧ (starRingEnd ℂ) c * W 1 j = (B : ℂ) * W 0 j := by
      rw [hA, hB, hc]
      simp [Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self]
      fin_cases j <;> simp
      · exact ⟨by linear_combination (starRingEnd ℂ) (W 0 1) * hdet,
          by linear_combination (starRingEnd ℂ) (W 1 1) * (-hdet)⟩
      · exact ⟨by linear_combination (starRingEnd ℂ) (W 0 0) * (-hdet),
          by linear_combination (starRingEnd ℂ) (W 1 0) * hdet⟩
    obtain ⟨k1, k2⟩ := key
    have hcb : (c.re : ℂ) - c.im * Complex.I = (starRingEnd ℂ) c := by
      apply Complex.ext <;> simp
    have hTC : (T : ℂ) = A + B := by exact_mod_cast hAB
    simp
    constructor
    · field_simp
      linear_combination 2 * k2 + 2 * W 1 j * hcb - W 0 j * hTC
    · field_simp
      linear_combination 2 * k1 + 2 * W 0 j * Complex.re_add_im c - W 1 j * hTC

/-- The formula lands in the resolved conifold off its zero section. -/
theorem coneLift_mem {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) :
    coneLift a ∈ resolvedConifold \ zeroSection := by
  have hT : ∑ i, ∑ j, Complex.normSq ((coneLift a).2 i j) ≠ 0 := by
    rw [sum_normSq_coneLift ha hp]
    positivity
  have h1 := EuclideanSpace.real_norm_sq_eq a.1
  have h2 := EuclideanSpace.real_norm_sq_eq a.2
  have h3 := ha.2
  rw [ha.1, Fin.sum_univ_four] at h1
  rw [Fin.sum_univ_four] at h2
  simp [PiLp.inner_apply, Fin.sum_univ_four] at h3
  refine ⟨columnLine_mem ?_ hT, fun h => hT (by simp [h.2])⟩
  have hg : √‖a.2‖ ^ 2 = ‖a.2‖ := sq_sqrt (norm_nonneg _)
  have hg0 : √‖a.2‖ ≠ 0 := by positivity
  apply Complex.ext <;> simp [quadricMatrix, conePoint] <;>
    generalize √‖a.2‖ = g at hg hg0 <;> rw [← hg] at h2 <;> field_simp
  · linear_combination (-g ^ 4) * h1 + h2
  · linear_combination (-2 * g ^ 2) * h3

/-- The line does not change under a real scaling of the matrix. -/
theorem columnLine_smul {r : ℝ} (hr : r ≠ 0) (W : Fin 2 → Fin 2 → ℂ) :
    columnLine (r • W) = columnLine W := by
  simp only [columnLine, Pi.smul_apply, Complex.real_smul, Fin.sum_univ_two, map_mul,
    Complex.normSq_ofReal, Complex.conj_ofReal]
  funext i
  fin_cases i <;> simp <;> field_simp

/-- The formula matches the radial flows. -/
theorem coneLift_liouvilleFlow (s : ℝ)
    (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    coneLift (liouvilleFlow s a) = conifoldFlow s (coneLift a) := by
  have hz : ∀ k, conePoint (liouvilleFlow s a) k = (exp (s / 2) : ℝ) * conePoint a k := fun k => by
    have h1 : √(exp s * ‖a.2‖) = exp (s / 2) * √‖a.2‖ := by
      rw [sqrt_mul (exp_nonneg _), exp_half]
    simp only [conePoint, liouvilleFlow, norm_smul, Real.norm_eq_abs, abs_exp, h1,
      PiLp.smul_apply, smul_eq_mul]
    rw [show exp s = exp (s / 2) * exp (s / 2) by rw [← exp_add]; ring_nf,
      mul_assoc (exp (s / 2)) (exp (s / 2)) (a.2.ofLp k),
      mul_div_mul_left _ _ (exp_pos (s / 2)).ne', mul_div_assoc]
    push_cast
    ring
  have h : quadricMatrix (conePoint (liouvilleFlow s a)) =
      exp (s / 2) • quadricMatrix (conePoint a) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [quadricMatrix, hz, Complex.real_smul] <;> ring
  simp only [coneLift, conifoldFlow, h, columnLine_smul (exp_pos _).ne']

/-! ### The left inverse -/

/-- The covector read off a point of the resolved conifold: `q = Re z / √|p|` and
`p = -√|p| Im z`, with `4 |p|` the sum of the squared entries of the matrix. -/
def conifoldInverse (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (WithLp.toLp 2 fun k =>
      (quadricPoint x.2 k).re / √((∑ i, ∑ j, Complex.normSq (x.2 i j)) / 4),
    WithLp.toLp 2 fun k =>
      -((quadricPoint x.2 k).im * √((∑ i, ∑ j, Complex.normSq (x.2 i j)) / 4)))

/-- The left inverse is smooth where the matrix is not zero. -/
theorem contDiffAt_conifoldInverse {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x.2 ≠ 0) :
    ContDiffAt ℝ ∞ conifoldInverse x := by
  have hpos : 0 < ∑ i, ∑ j, Complex.normSq (x.2 i j) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
    exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ j, Complex.normSq_pos.2 hj⟩⟩
  have hW : ∀ i j, ContDiffAt ℝ ∞
      (fun y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => y.2 i j) x := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_snd i) j
  have hz : ∀ k, ContDiffAt ℝ ∞
      (fun y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => quadricPoint y.2 k) x := by
    intro k
    fin_cases k <;> simp [quadricPoint]
    exacts [((hW 0 0).add (hW 1 1)).div_const _,
      (contDiffAt_const.mul ((hW 0 0).sub (hW 1 1))).neg.div_const _,
      ((hW 0 1).sub (hW 1 0)).div_const _,
      (contDiffAt_const.mul ((hW 0 1).add (hW 1 0))).neg.div_const _]
  have hr : ContDiffAt ℝ ∞ (fun y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
      √((∑ i, ∑ j, Complex.normSq (y.2 i j)) / 4)) x := by
    refine ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_).div_const _).sqrt
      (div_pos hpos four_pos).ne'
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp x (hW i j)).mul
      (Complex.reCLM.contDiff.contDiffAt.comp x (hW i j))).add
      ((Complex.imCLM.contDiff.contDiffAt.comp x (hW i j)).mul
      (Complex.imCLM.contDiff.contDiffAt.comp x (hW i j)))
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.2
      fun k => (Complex.reCLM.contDiff.contDiffAt.comp x (hz k)).div hr (by positivity))).prodMk
    ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.2
      fun k => ((Complex.imCLM.contDiff.contDiffAt.comp x (hz k)).mul hr).neg))

/-- The matrix determines the point of `ℂ⁴`. -/
theorem quadricPoint_quadricMatrix (z : Fin 4 → ℂ) : quadricPoint (quadricMatrix z) = z := by
  funext k
  fin_cases k <;> simp [quadricPoint, quadricMatrix] <;> ring_nf <;> simp [Complex.I_sq]

/-- The matrix of the point read off a matrix is that matrix. -/
theorem quadricMatrix_quadricPoint (W : Fin 2 → Fin 2 → ℂ) :
    quadricMatrix (quadricPoint W) = W := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [quadricPoint, quadricMatrix] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-! ### The transition in formulas -/

/-- Off the zero section the matrix determines the line. -/
theorem columnLine_eq {n : Fin 3 → ℝ} {W : Fin 2 → Fin 2 → ℂ}
    (h : (n, W) ∈ resolvedConifold) (hW : W ≠ 0) : columnLine W = n := by
  obtain ⟨-, h⟩ := (mem_resolvedConifold_iff n W).1 h
  obtain ⟨a, b⟩ := h 0
  obtain ⟨a', b'⟩ := h 1
  have ca := congrArg (starRingEnd ℂ) a
  have cb := congrArg (starRingEnd ℂ) b
  have ca' := congrArg (starRingEnd ℂ) a'
  have cb' := congrArg (starRingEnd ℂ) b'
  simp at ca cb ca' cb'
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, ∑ j, Complex.normSq (W i j) := ⟨_, rfl⟩
  have hT0 : T ≠ 0 := fun e => hW <| funext fun i => funext fun j => Complex.normSq_eq_zero.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Complex.normSq_nonneg _).1 (hT ▸ e) i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have e1 : 2 * (∑ j, W 1 j * (starRingEnd ℂ) (W 0 j)) = ((n 0 : ℂ) + n 1 * Complex.I) * T := by
    simp only [hT, Fin.sum_univ_two]
    push_cast
    simp only [Complex.normSq_eq_conj_mul_self]
    linear_combination -(starRingEnd ℂ) (W 0 0) * b - (starRingEnd ℂ) (W 0 1) * b' -
      W 1 0 * ca - W 1 1 * ca'
  have e2 : (((∑ j, Complex.normSq (W 0 j)) - ∑ j, Complex.normSq (W 1 j) : ℝ) : ℂ) =
      (n 2 : ℂ) * T := by
    simp only [hT, Fin.sum_univ_two]
    push_cast
    simp only [Complex.normSq_eq_conj_mul_self]
    linear_combination -(starRingEnd ℂ) (W 0 0) * a - (starRingEnd ℂ) (W 0 1) * a' +
      W 1 0 * cb + W 1 1 * cb'
  have r0 := congrArg Complex.re e1
  have r1 := congrArg Complex.im e1
  have r2 : (∑ j, Complex.normSq (W 0 j)) - ∑ j, Complex.normSq (W 1 j) = n 2 * T := by
    exact_mod_cast e2
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at r0 r1
  simp only [columnLine, ← hT]
  funext i
  fin_cases i <;> simp [div_eq_iff hT0]
  · simp at r0; linarith
  · simp at r1; linarith
  · simpa using r2

/-- Near `T^*S³ ∖ S³` the transition is the formula after the retraction. -/
theorem conifoldMap_eq_coneLift_retraction
    {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hb : b.1 ≠ 0)
    (hb' : (cotangentRetraction b).2 ≠ 0) :
    conifoldMap b = coneLift (cotangentRetraction b) := by
  have hc := cotangentRetraction_mem hb
  rw [conifoldMap, if_pos ⟨hc, hb'⟩]
  have h0 : coneLift (cotangentRetraction b) ∈ resolvedConifold \ zeroSection :=
    coneLift_mem hc hb'
  have hex : ∃ x ∈ resolvedConifold \ zeroSection,
      quadricPoint x.2 = conePoint (cotangentRetraction b) :=
    ⟨_, h0, quadricPoint_quadricMatrix _⟩
  obtain ⟨hm, hv⟩ := Function.invFunOn_pos hex
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFunOn
      (fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => quadricPoint x.2)
      (resolvedConifold \ zeroSection) (conePoint (cotangentRetraction b)) := ⟨_, rfl⟩
  rw [← hx] at hm hv ⊢
  have h2 : x.2 = (coneLift (cotangentRetraction b)).2 := by
    rw [← quadricMatrix_quadricPoint x.2, hv]
    rfl
  refine Prod.ext ?_ h2
  rw [← columnLine_eq hm.1 fun e => hm.2 ⟨hm.1, e⟩, h2]
  rfl

/-- On `T^*S³ ∖ S³` the transition is the formula. -/
theorem conifoldMap_eq {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) : conifoldMap a = coneLift a := by
  rw [conifoldMap_eq_coneLift_retraction (fst_ne_zero ha) (by rwa [cotangentRetraction_eq ha]),
    cotangentRetraction_eq ha]

/-- Near a point of `T^*S³ ∖ S³` the transition is the formula after the retraction. -/
theorem conifoldMap_eventuallyEq {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) :
    conifoldMap =ᶠ[𝓝 a] coneLift ∘ cotangentRetraction := by
  have hr := contDiffAt_cotangentRetraction (fst_ne_zero ha)
  filter_upwards [continuousAt_fst.eventually_ne (fst_ne_zero ha),
    (continuousAt_snd.comp hr.continuousAt).eventually_ne
      (show (cotangentRetraction a).2 ≠ 0 by rwa [cotangentRetraction_eq ha])] with b hb hb'
  exact conifoldMap_eq_coneLift_retraction hb hb'

/-- The transition is smooth at the points of `T^*S³ ∖ S³`. -/
theorem contDiffAt_conifoldMap {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) : ContDiffAt ℝ ∞ conifoldMap a := by
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.comp a ?_
    (contDiffAt_cotangentRetraction (fst_ne_zero ha))) (conifoldMap_eventuallyEq ha hp)
  rw [cotangentRetraction_eq ha]
  exact contDiffAt_coneLift hp

/-- On tangent vectors the differential of the transition is that of the formula. -/
theorem fderiv_conifoldMap_eq {a v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) (hv : v ∈ cotangentSphereTangent a) :
    fderiv ℝ conifoldMap a v = fderiv ℝ coneLift a v := by
  have hr := contDiffAt_cotangentRetraction (fst_ne_zero ha)
  rw [(conifoldMap_eventuallyEq ha hp).fderiv_eq, fderiv_comp a
    (by rw [cotangentRetraction_eq ha]; exact (contDiffAt_coneLift hp).differentiableAt (by simp))
    (hr.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    fderiv_cotangentRetraction_tangent ha hv, cotangentRetraction_eq ha]

/-- On `T^*S³` the squared entries of the image add up to `4 |p|`. -/
theorem sum_normSq_conifoldMap {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) :
    ∑ i, ∑ j, Complex.normSq ((conifoldMap a).2 i j) = 4 * ‖a.2‖ := by
  rw [conifoldMap_eq ha hp, sum_normSq_coneLift ha hp]

/-- The transition lands in the resolved conifold off its zero section. -/
theorem conifoldMap_mem {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) :
    conifoldMap a ∈ resolvedConifold \ zeroSection := by
  rw [conifoldMap_eq ha hp]
  exact coneLift_mem ha hp

/-- The retraction commutes with the Liouville flow. -/
theorem cotangentRetraction_liouvilleFlow (s : ℝ)
    (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    cotangentRetraction (liouvilleFlow s a) = liouvilleFlow s (cotangentRetraction a) := by
  refine Prod.ext rfl ?_
  simp only [cotangentRetraction, liouvilleFlow, inner_smul_right, smul_sub, smul_smul]
  ring_nf

/-- The transition matches the radial flows. -/
theorem conifoldMap_liouvilleFlow (s : ℝ)
    (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    conifoldMap (liouvilleFlow s a) = conifoldFlow s (conifoldMap a) := by
  by_cases h : a.1 ≠ 0 ∧ (cotangentRetraction a).2 ≠ 0
  · rw [conifoldMap_eq_coneLift_retraction (b := liouvilleFlow s a) h.1 (by
        rw [cotangentRetraction_liouvilleFlow]
        exact smul_ne_zero (exp_pos s).ne' h.2),
      cotangentRetraction_liouvilleFlow, coneLift_liouvilleFlow,
      conifoldMap_eq_coneLift_retraction h.1 h.2]
  · have hout : ∀ b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
        ¬(b.1 ≠ 0 ∧ (cotangentRetraction b).2 ≠ 0) → conifoldMap b = (0, 0) := fun b hb => by
      rw [conifoldMap, if_neg]
      rintro ⟨hm, h0⟩
      refine hb ⟨fun e => ?_, h0⟩
      simpa [cotangentRetraction, e] using hm.1
    have hflow : conifoldMap (liouvilleFlow s a) = (0, 0) := hout _ fun e => by
      have e2 := e.2
      rw [cotangentRetraction_liouvilleFlow] at e2
      exact h ⟨e.1, fun e' => e2 (by simp [liouvilleFlow, e'])⟩
    rw [hout a h, hflow]
    simp [conifoldFlow]

/-- The inverse reads the covector back. -/
theorem conifoldInverse_conifoldMap {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) : conifoldInverse (conifoldMap a) = a := by
  have hg0 : √‖a.2‖ ≠ 0 := by positivity
  simp only [conifoldInverse, sum_normSq_conifoldMap ha hp,
    mul_div_cancel_left₀ _ (four_ne_zero' ℝ)]
  refine Prod.ext ?_ ?_ <;> ext k <;>
    simp [conifoldMap_eq ha hp, coneLift, quadricPoint_quadricMatrix, conePoint, hg0]

/-- The transition is injective on `T^*S³ ∖ S³`. -/
theorem injOn_conifoldMap : Set.InjOn conifoldMap {a | a ∈ cotangentSphere ∧ a.2 ≠ 0} :=
  fun a ha b hb h => by
    rw [← conifoldInverse_conifoldMap ha.1 ha.2, h, conifoldInverse_conifoldMap hb.1 hb.2]

/-- A map into the resolved conifold differentiates into its tangent spaces. -/
theorem fderiv_mem_resolvedConifoldTangent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {x : X}
    (hf : DifferentiableAt ℝ f x) (hmem : ∀ᶠ y in 𝓝 x, f y ∈ resolvedConifold) (v : X) :
    fderiv ℝ f x v ∈ resolvedConifoldTangent (f x) := by
  have hc : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (x + t • v) ∈ resolvedConifold :=
    hc.continuousAt.tendsto.eventually (by simpa using hmem)
  have hn := hasDerivAt_pi.1 ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
    (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hd)
  have hW := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
    (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hd) i) j
  simp only [Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hn hW
  refine ⟨hmem.self_of_nhds, ?_, Matrix.ext fun i j => ?_⟩
  · have h := ((hn 0).fun_mul (hn 0)).fun_add ((hn 1).fun_mul (hn 1)) |>.fun_add
      ((hn 2).fun_mul (hn 2))
    have h0 := h.unique ((hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun t ht => ((mem_resolvedConifold_iff _ _).1 ht).1))
    simp at h0
    simp [dotProduct, Fin.sum_univ_three]
    linarith
  · have hP : ∀ k, HasDerivAt (fun t : ℝ => lineProjection (f (x + t • v)).1 i k)
        (lineProjectionDeriv (fderiv ℝ f x v).1 i k) 0 := by
      intro k
      fin_cases i <;> fin_cases k <;> simp [lineProjection, lineProjectionDeriv]
      exacts [((hn 2).ofReal_comp.const_add 1).const_mul _,
        ((hn 0).ofReal_comp.sub ((hn 1).ofReal_comp.mul_const _)).const_mul _,
        ((hn 0).ofReal_comp.add ((hn 1).ofReal_comp.mul_const _)).const_mul _,
        (((hn 2).ofReal_comp.const_sub 1).const_mul _).congr_deriv (mul_neg _ _)]
    have h := ((hP 0).fun_mul (hW 0 j)).fun_add ((hP 1).fun_mul (hW 1 j))
    have h0 := h.unique ((hW i j).congr_of_eventuallyEq (hev.mono fun t ht => by
      have := congrFun (congrFun ht.2 i) j
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this))
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h0 ⊢
    linear_combination h0

/-- The differential of the transition maps tangent vectors to tangent vectors. -/
theorem fderiv_conifoldMap_mem {a v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) (hv : v ∈ cotangentSphereTangent a) :
    fderiv ℝ conifoldMap a v ∈ resolvedConifoldTangent (conifoldMap a) := by
  have hr := contDiffAt_cotangentRetraction (fst_ne_zero ha)
  have heq := cotangentRetraction_eq ha
  have hc : ContDiffAt ℝ ∞ conifoldMap (cotangentRetraction a) := by
    rw [heq]; exact contDiffAt_conifoldMap ha hp
  have hev : ∀ᶠ b in 𝓝 a, conifoldMap (cotangentRetraction b) ∈ resolvedConifold := by
    filter_upwards [continuousAt_fst.eventually_ne (fst_ne_zero ha),
      (continuousAt_snd.comp hr.continuousAt).eventually_ne
        (show (cotangentRetraction a).2 ≠ 0 by rwa [heq])] with b hb hb'
    exact (conifoldMap_mem (cotangentRetraction_mem hb) hb').1
  have h := fderiv_mem_resolvedConifoldTangent ((hc.comp a hr).differentiableAt (by simp)) hev v
  simp only [Function.comp_def] at h
  rwa [fderiv_fun_comp a (hc.differentiableAt (by simp)) (hr.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, fderiv_cotangentRetraction_tangent ha hv, heq] at h

/-- The differential of the transition is injective on tangent vectors. -/
theorem injOn_fderiv_conifoldMap {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) :
    Set.InjOn (fderiv ℝ conifoldMap a) (cotangentSphereTangent a) := by
  intro u hu v hv h
  have hr := contDiffAt_cotangentRetraction (fst_ne_zero ha)
  have heq := cotangentRetraction_eq ha
  have hc : DifferentiableAt ℝ conifoldMap (cotangentRetraction a) := by
    rw [heq]; exact (contDiffAt_conifoldMap ha hp).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ conifoldInverse (conifoldMap (cotangentRetraction a)) := by
    rw [heq]
    exact (contDiffAt_conifoldInverse fun e => (conifoldMap_mem ha hp).2
      ⟨(conifoldMap_mem ha hp).1, e⟩).differentiableAt (by simp)
  have hev : (fun b => conifoldInverse (conifoldMap (cotangentRetraction b))) =ᶠ[𝓝 a]
      cotangentRetraction := by
    filter_upwards [continuousAt_fst.eventually_ne (fst_ne_zero ha),
      (continuousAt_snd.comp hr.continuousAt).eventually_ne
        (show (cotangentRetraction a).2 ≠ 0 by rwa [heq])] with b hb hb'
    exact conifoldInverse_conifoldMap (cotangentRetraction_mem hb) hb'
  have key : ∀ w ∈ cotangentSphereTangent a,
      fderiv ℝ conifoldInverse (conifoldMap a) (fderiv ℝ conifoldMap a w) = w := fun w hw => by
    have e := DFunLike.congr_fun (hev.fderiv_eq (𝕜 := ℝ)) w
    rw [fderiv_fun_comp a (f := fun b => conifoldMap (cotangentRetraction b)) hi
      (hc.comp a (hr.differentiableAt (by simp))),
      fderiv_fun_comp a hc (hr.differentiableAt (by simp))] at e
    simpa only [ContinuousLinearMap.comp_apply, fderiv_cotangentRetraction_tangent ha hw, heq]
      using e
  rw [← key u hu, h, key v hv]

/-- A pulled back two-form on a pair of vectors. -/
theorem pullbackTwoForm_apply {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (f : V → V')
    (β : V' → V' [⋀^Fin 2]→L[ℝ] ℝ) (a u v : V) :
    pullbackTwoForm f β a ![u, v] = β (f a) ![fderiv ℝ f a u, fderiv ℝ f a v] := by
  rw [pullbackTwoForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- On tangent vectors the discrepancy is `Ψ^*η - ω₀`. -/
theorem conifoldDiscrepancy_tangent
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    {a u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere)
    (hp : a.2 ≠ 0) (hu : u ∈ cotangentSphereTangent a) (hv : v ∈ cotangentSphereTangent a) :
    conifoldDiscrepancy η a ![u, v] =
      η (conifoldMap a) ![fderiv ℝ conifoldMap a u, fderiv ℝ conifoldMap a v] -
        canonicalForm a ![u, v] := by
  have hr := cotangentRetraction_eq ha
  rw [conifoldDiscrepancy, ContinuousAlternatingMap.sub_apply, pullbackTwoForm_apply,
    pullbackTwoForm_apply, fderiv_fun_comp a (by
      rw [hr]; exact (contDiffAt_conifoldMap ha hp).differentiableAt (by simp))
      ((contDiffAt_cotangentRetraction (fst_ne_zero ha)).differentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, fderiv_cotangentRetraction_tangent ha hu,
    fderiv_cotangentRetraction_tangent ha hv, hr]

end ConifoldTransition
