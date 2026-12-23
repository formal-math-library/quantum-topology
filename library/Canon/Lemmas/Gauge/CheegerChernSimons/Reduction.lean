/-
Triangular factors of maps to SL(n, ℂ).
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Triangular factors of matrices of determinant one

Matrices with first row `r` and zero below it in the first column, matrices that differ from the
unit matrix in the first column, and the upper triangular matrix that makes the first entry of `Y`
non-zero when the first column of `Y` avoids the slit `ℝ≤0 e₀`. Smooth functions of a map to
`SL(n, ℂ)` that take such values serve to change it without changing the integral of
`trace (g⁻¹ dg)³`.

## Main results

* `Gauge.slitShear_spec`: the first entry off the slit.
* `Gauge.GaugeTransformation.cubicFormOf_maurerCartan_firstRowBlock`: the cubic form of `1 ⊕ g`.
* `Gauge.cubicIntegral_maurerCartan_eq_zero_of_le_one`: the integral vanishes for `n ≤ 1`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {m n : ℕ}

section Algebra

/-- The matrix with first row `r`, zero below it in the first column, and lower block `X`. -/
def firstRowBlock (r : Fin (m + 1) → ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of (Fin.cons r fun i => Fin.cons 0 (X i))

@[simp]
theorem firstRowBlock_zero (r : Fin (m + 1) → ℂ) (X : Matrix (Fin m) (Fin m) ℂ)
    (j : Fin (m + 1)) : firstRowBlock r X 0 j = r j := rfl

@[simp]
theorem firstRowBlock_succ_zero (r : Fin (m + 1) → ℂ) (X : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    firstRowBlock r X i.succ 0 = 0 := rfl

@[simp]
theorem firstRowBlock_succ_succ (r : Fin (m + 1) → ℂ) (X : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) : firstRowBlock r X i.succ j.succ = X i j := rfl

theorem firstRowBlock_mul (r s : Fin (m + 1) → ℂ) (X Y : Matrix (Fin m) (Fin m) ℂ) :
    firstRowBlock r X * firstRowBlock s Y = firstRowBlock (r ᵥ* firstRowBlock s Y) (X * Y) := by
  ext i j
  induction i using Fin.cases with
  | zero => rw [firstRowBlock_zero, Matrix.mul_apply_eq_vecMul]; rfl
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem firstRowBlock_eq_self {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (h : ∀ i : Fin m, Y i.succ 0 = 0) :
    firstRowBlock (Y 0) (Y.submatrix Fin.succ Fin.succ) = Y := by
  ext i j
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (h i).symm
    | succ j => rfl

theorem det_firstRowBlock (r : Fin (m + 1) → ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    (firstRowBlock r X).det = r 0 * X.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [show (firstRowBlock r X).submatrix Fin.succ Fin.succ = X from rfl]

theorem firstRowBlock_diagonal_blockTriangular (r : Fin (m + 1) → ℂ) (d : Fin m → ℂ) :
    (firstRowBlock r (diagonal d)).BlockTriangular id := by
  intro i j hij
  induction i using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero j)
  | succ i =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact diagonal_apply_ne _ (fun h => hij.ne' (congrArg Fin.succ h))

theorem trace_firstRowBlock (r : Fin (m + 1) → ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    (firstRowBlock r X).trace = r 0 + X.trace := by
  simp [Matrix.trace, Fin.sum_univ_succ]

theorem firstRowBlock_zero_mul (X Y : Matrix (Fin m) (Fin m) ℂ) :
    firstRowBlock 0 X * firstRowBlock 0 Y = firstRowBlock 0 (X * Y) := by
  rw [firstRowBlock_mul, Matrix.zero_vecMul]

theorem firstRowBlock_single_mul (s : Fin (m + 1) → ℂ) (X Y : Matrix (Fin m) (Fin m) ℂ) :
    firstRowBlock (Pi.single 0 1) X * firstRowBlock s Y = firstRowBlock s (X * Y) := by
  rw [firstRowBlock_mul, Matrix.single_one_vecMul]
  rfl

/-- The unit matrix with `c` put below the first entry of the first column. -/
def firstColumnShear (c : Fin m → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of (Fin.cons (Pi.single 0 1) fun i => Fin.cons (c i) ((1 : Matrix (Fin m) (Fin m) ℂ) i))

@[simp]
theorem firstColumnShear_mul_succ (c : Fin m → ℂ) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (i : Fin m) (j : Fin (m + 1)) :
    (firstColumnShear c * Y) i.succ j = c i * Y 0 j + Y i.succ j := by
  simp [firstColumnShear, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem firstColumnShear_blockTriangular (c : Fin m → ℂ) :
    (firstColumnShear c).BlockTriangular OrderDual.toDual := by
  intro i j hij
  rw [OrderDual.toDual_lt_toDual] at hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero i)
  | succ j =>
    induction i using Fin.cases with
    | zero => simp [firstColumnShear, Fin.succ_ne_zero]
    | succ i => simpa [firstColumnShear] using Matrix.one_apply_ne (fun h => hij.ne (congrArg Fin.succ h))

theorem det_firstColumnShear (c : Fin m → ℂ) : (firstColumnShear c).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (firstColumnShear_blockTriangular c), Fin.prod_univ_succ]
  simp [firstColumnShear]

/-- A matrix valued map with smooth entries is smooth. -/
theorem contDiffAt_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin n) (Fin n) ℂ} {y : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => f z i j) y) : ContDiffAt ℝ ∞ f y := by
  have he : f = fun z => ∑ i, ∑ j, f z i j • Matrix.single i j (1 : ℂ) := funext fun z => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f z)]
    simp
  rw [he]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (h i j).smul contDiffAt_const

theorem contDiffAt_firstRowBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → Fin (m + 1) → ℂ} {X : E → Matrix (Fin m) (Fin m) ℂ} {y : E}
    (hr : ∀ j, ContDiffAt ℝ ∞ (fun z => r z j) y)
    (hX : ∀ i j, ContDiffAt ℝ ∞ (fun z => X z i j) y) :
    ContDiffAt ℝ ∞ (fun z => firstRowBlock (r z) (X z)) y := by
  refine contDiffAt_of_entries fun i j => ?_
  induction i using Fin.cases with
  | zero => exact hr j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact contDiffAt_const
    | succ j => exact hX i j

theorem contDiffAt_entry (Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun Z : Matrix (Fin n) (Fin n) ℂ => Z i j) Y :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.contDiffAt

/-- The sum of the squared absolute values of the first column below its first entry. -/
def offSlitSq (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : ℝ :=
  ∑ i : Fin m, ((Y i.succ 0).re ^ 2 + (Y i.succ 0).im ^ 2)

/-- A smooth non-negative function of the first column that vanishes on the slit alone. -/
def slitDistance (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : ℝ :=
  offSlitSq Y + ((Y 0 0).im ^ 2 + expNegInvGlue (Y 0 0).re)

/-- The upper triangular matrix that makes the first entry non-zero off the slit. -/
def slitShear (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  firstRowBlock (Fin.cons 1 fun j => ((slitDistance Y)⁻¹ : ℝ) •
    ((1 - Y 0 0) * (starRingEnd ℂ) (Y j.succ 0))) 1

theorem slitShear_mul_zero_zero (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (slitShear Y * Y) 0 0 =
      Y 0 0 + ((slitDistance Y)⁻¹ : ℝ) * ((1 - Y 0 0) * (offSlitSq Y : ℝ)) := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [slitShear, firstRowBlock_zero, Fin.cons_zero, Fin.cons_succ, one_mul, offSlitSq,
    Complex.real_smul, Complex.ofReal_sum, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_assoc, mul_assoc, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_apply]
  push_cast
  ring

/-- Off the slit the distance function is positive and the sheared first entry is non-zero. -/
theorem slitShear_spec {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (h : ¬((Y 0 0).im = 0 ∧ (Y 0 0).re ≤ 0 ∧ ∀ i, i ≠ 0 → Y i 0 = 0)) :
    0 < slitDistance Y ∧ (slitShear Y * Y) 0 0 ≠ 0 := by
  have hS0 : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (0 : ℝ) ≤ (Y i.succ 0).re ^ 2 + (Y i.succ 0).im ^ 2 := fun i _ => by positivity
  have hS : 0 ≤ offSlitSq Y := Finset.sum_nonneg hS0
  have hF : 0 ≤ (Y 0 0).im ^ 2 + expNegInvGlue (Y 0 0).re :=
    add_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  -- on the slit both parts vanish
  have hcol : offSlitSq Y = 0 → ∀ i, i ≠ 0 → Y i 0 = 0 := by
    intro h0 i hi
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    have := (Finset.sum_eq_zero_iff_of_nonneg hS0).1 h0 k (Finset.mem_univ k)
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> nlinarith
  have hhead : (Y 0 0).im ^ 2 + expNegInvGlue (Y 0 0).re = 0 →
      (Y 0 0).im = 0 ∧ (Y 0 0).re ≤ 0 := fun h0 => by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)).1 h0
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, expNegInvGlue.zero_iff_nonpos.1 h2⟩
  have hD : 0 < slitDistance Y := by
    refine (add_nonneg hS hF).lt_of_ne fun h0 => h ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hS hF).1 h0.symm
    exact ⟨(hhead h2).1, (hhead h2).2, hcol h1⟩
  refine ⟨hD, fun hz => ?_⟩
  rw [slitShear_mul_zero_zero] at hz
  have hDne : (slitDistance Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  have key : Y 0 0 * ((Y 0 0).im ^ 2 + expNegInvGlue (Y 0 0).re : ℝ) =
      -(offSlitSq Y : ℂ) := by
    have h1 := congrArg (· * (slitDistance Y : ℂ)) hz
    simp only [zero_mul] at h1
    push_cast at h1
    field_simp at h1
    rw [slitDistance] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero] at hre him
  rcases hF.eq_or_lt with hF0 | hFpos
  · obtain ⟨h1, h2⟩ := hhead hF0.symm
    refine h ⟨h1, h2, hcol ?_⟩
    rw [← hF0, mul_zero] at hre
    linarith
  · have h1 : (Y 0 0).im = 0 := (mul_eq_zero.1 him).resolve_right hFpos.ne'
    have h2 : (Y 0 0).re ≤ 0 := by nlinarith
    rw [h1, expNegInvGlue.zero_of_nonpos h2] at hFpos
    simp at hFpos

theorem contDiffAt_slitShear {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hY : slitDistance Y ≠ 0) : ContDiffAt ℝ ∞ (slitShear (m := m)) Y := by
  have hre : ∀ i j, ContDiffAt ℝ ∞
      (fun Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => (Z i j).re) Y := fun i j =>
    Complex.reCLM.contDiff.contDiffAt.comp Y (contDiffAt_entry Y i j)
  have him : ∀ i j, ContDiffAt ℝ ∞
      (fun Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => (Z i j).im) Y := fun i j =>
    Complex.imCLM.contDiff.contDiffAt.comp Y (contDiffAt_entry Y i j)
  have hdist : ContDiffAt ℝ ∞ (slitDistance (m := m)) Y :=
    (ContDiffAt.sum fun i _ => ((hre _ _).pow 2).add ((him _ _).pow 2)).add
      (((him _ _).pow 2).add (expNegInvGlue.contDiff.contDiffAt.comp Y (hre 0 0)))
  refine contDiffAt_firstRowBlock (fun j => ?_) fun i j => contDiffAt_const
  induction j using Fin.cases with
  | zero => exact contDiffAt_const
  | succ j =>
    exact (hdist.inv hY).smul ((contDiffAt_const.sub (contDiffAt_entry Y 0 0)).mul
      (Complex.conjCLE.contDiff.contDiffAt.comp Y (contDiffAt_entry Y j.succ 0)))

end Algebra

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth function of determinant one of a gauge transformation. -/
def GaugeTransformation.compMap (g : GaugeTransformation I M (specialLinearMker n))
    (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hΦ : ∀ x, ContDiffAt ℝ ∞ Φ (g x)) (hd : ∀ x, (Φ (g x)).det = 1) :
    GaugeTransformation I M (specialLinearMker m) :=
  ofDet (fun x => Φ (g x)) (fun x => (hΦ x).contMDiffAt.comp x (g.smooth' x)) hd

@[simp]
theorem GaugeTransformation.compMap_apply (g : GaugeTransformation I M (specialLinearMker n))
    (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ) (hΦ hd) (x : M) :
    g.compMap Φ hΦ hd x = Φ (g x) := rfl

/-- Adding a one in the first place does not change the cubic form. -/
theorem GaugeTransformation.cubicFormOf_maurerCartan_firstRowBlock
    (g : GaugeTransformation I M (specialLinearMker m))
    (f : GaugeTransformation I M (specialLinearMker (m + 1)))
    (he : ∀ x, f x = firstRowBlock (Pi.single 0 1) (g x)) :
    f.maurerCartan.cubicFormOf (traceCLM (m + 1)) = g.maurerCartan.cubicFormOf (traceCLM m) := by
  let L : Matrix (Fin m) (Fin m) ℂ →L[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := firstRowBlock 0
        map_add' := fun X Y => by
          ext i j
          induction i using Fin.cases <;> induction j using Fin.cases <;> simp
        map_smul' := fun c X => by
          ext i j
          induction i using Fin.cases <;> induction j using Fin.cases <;> simp }
  have hL : ∀ X, L X = firstRowBlock 0 X := fun _ => rfl
  have hadd : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      firstRowBlock (Pi.single 0 1) X = firstRowBlock (Pi.single 0 1) 0 + L X := fun X => by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp [hL]
  have hθ : ∀ x (v : TangentSpace I x),
      f.maurerCartan x ![v] = L (g.maurerCartan x ![v]) := by
    intro x v
    have hΦ : HasFDerivAt (fun X => firstRowBlock (Pi.single 0 1) X) L (g x) := by
      rw [funext hadd]
      exact L.hasFDerivAt.const_add _
    have hadj : (f x).adjugate = firstRowBlock (Pi.single 0 1) (g x).adjugate := by
      have h1 : f x * firstRowBlock (Pi.single 0 1) (g x).adjugate = 1 := by
        rw [he, firstRowBlock_single_mul, g.mul_adjugate_self]
        conv_rhs => rw [← firstRowBlock_eq_self (Y := 1) fun i =>
          Matrix.one_apply_ne (Fin.succ_ne_zero i)]
        rw [Matrix.submatrix_one _ (Fin.succ_injective m)]
        refine congrArg (fun r => firstRowBlock r 1) (funext fun j => ?_)
        rw [Matrix.one_apply, Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      calc (f x).adjugate = (f x).adjugate * (f x * firstRowBlock (Pi.single 0 1) (g x).adjugate) :=
            by rw [h1, mul_one]
        _ = _ := by rw [← mul_assoc, f.adjugate_mul_self, one_mul]
    rw [f.maurerCartan_apply, g.maurerCartan_apply, g.differentialForm_comp f he
      hΦ.differentiableAt v, hΦ.fderiv, hadj, hL, hL, firstRowBlock_single_mul]
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v, Connection.cubicFormOf_apply traceCLM_mul_comm,
    Connection.cubicFormOf_apply traceCLM_mul_comm]
  simp only [hθ]
  generalize g.maurerCartan x ![v 0] = a
  generalize g.maurerCartan x ![v 1] = b
  generalize g.maurerCartan x ![v 2] = c
  have hmul : ∀ X Y, L X * L Y = L (X * Y) := fun X Y => firstRowBlock_zero_mul X Y
  rw [hmul, hmul, ← map_sub, hmul, hL, traceCLM_apply, traceCLM_apply, trace_firstRowBlock]
  simp

end Maps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A smooth function of a map constant along the boundary is constant along it. -/
theorem GaugeTransformation.IsConstantAlongBoundary.compMap
    {g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)} (hg : g.IsConstantAlongBoundary)
    (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ) (hΦ hd) :
    (g.compMap Φ hΦ hd).IsConstantAlongBoundary :=
  hg.comp (fun _ => rfl) fun x => (hΦ x).differentiableAt (by simp)

variable [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)

/-- The cubic integral vanishes for maps to `SL(n, ℂ)` with `n ≤ 1`. -/
theorem cubicIntegral_maurerCartan_eq_zero_of_le_one (hn : n ≤ 1)
    (g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)) :
    cubicIntegral o g.maurerCartan = 0 :=
  cubicIntegral_maurerCartan_of_blockTriangular o (b := id) Function.injective_id g
    fun x i j hij => absurd hij (by simp only [id, Fin.lt_def]; omega)

end Gauge

end
