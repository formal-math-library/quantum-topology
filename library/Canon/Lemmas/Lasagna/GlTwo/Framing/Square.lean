/-
Parametrised squares in four-space as currents.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Current
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Squares as currents

A smooth map of `[0, 1] × ℝ` into `ℝ⁴`, of period `2π` in the second variable, is a current whose
boundary is the loop at `1` less that at `0`.  The integral over it of a two-form that is closed
near it and zero near its edges does not change in families, and the intersection number of a
square with a current is symmetric.

## Main definitions

* `Lasagna.GlTwo.loopCurrent`, `Lasagna.GlTwo.squareCurrent`: the currents.

## Main results

* `Lasagna.GlTwo.hasBoundary_squareCurrent`: Stokes on a square.
* `Lasagna.GlTwo.pairing_squareCurrent_eq`: invariance in families.
* `Lasagna.GlTwo.pairing_squareCurrent_comm`: symmetry.
-/

open scoped BoundedContinuousFunction ContDiff
open MeasureTheory Set Function intervalIntegral

noncomputable section

namespace Lasagna.GlTwo

theorem continuous_coord (i : Fin 4) : Continuous fun x : R4 => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

open scoped Classical in
/-- The integral `∫ g dxⱼ` along a loop of period `2π`, zero unless it is continuously
differentiable. -/
def loopCurrent (γ : ℝ → R4) : Current₁ := fun j =>
  if h : ContDiff ℝ 1 γ then
    LinearMap.mkContinuous
      { toFun := fun g => ∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * deriv γ θ j
        map_add' := fun g g' => by
          have hc : ∀ g : R4 →ᵇ ℝ, Continuous fun θ => g (γ θ) * deriv γ θ j := fun g =>
            (g.continuous.comp h.continuous).mul
              ((continuous_coord j).comp h.continuous_deriv_one)
          simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, add_mul]
          exact intervalIntegral.integral_add ((hc g).intervalIntegrable _ _)
            ((hc g').intervalIntegrable _ _)
        map_smul' := fun c g => by
          simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, mul_assoc,
            intervalIntegral.integral_const_mul, RingHom.id_apply] }
      (∫ θ in (0 : ℝ)..(2 * Real.pi), |deriv γ θ j|)
      fun g => by
        have hc := (continuous_coord j).comp h.continuous_deriv_one
        refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
        rw [mul_comm _ ‖g‖, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (((g.continuous.comp h.continuous).mul hc).norm.intervalIntegrable _ _)
          ((continuous_const.mul hc.abs).intervalIntegrable _ _) fun θ _ => ?_
        rw [norm_mul, Real.norm_eq_abs (deriv γ θ j)]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (abs_nonneg _)
  else 0

theorem loopCurrent_apply {γ : ℝ → R4} (h : ContDiff ℝ 1 γ) (j : Fin 4) (g : R4 →ᵇ ℝ) :
    loopCurrent γ j g = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * deriv γ θ j := by
  rw [loopCurrent, dif_pos h]
  rfl

theorem loopCurrent_const (c : R4) : loopCurrent (fun _ => c) = 0 := by
  funext j
  ext g
  simp [loopCurrent_apply contDiff_const]

theorem isCarried_loopCurrent {γ : ℝ → R4} {S : Set R4} (h : ∀ θ, γ θ ∈ S) :
    IsCarried₁ (loopCurrent γ) S := by
  intro j g hg
  by_cases hγ : ContDiff ℝ 1 γ
  · simp [loopCurrent_apply hγ, hg _ (h _)]
  · simp [loopCurrent, hγ]

/-- The Jacobian of two coordinates of a square. -/
def squareJac (F : ℝ × ℝ → R4) (i j : Fin 4) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (1, 0) i * fderiv ℝ F p (0, 1) j - fderiv ℝ F p (1, 0) j * fderiv ℝ F p (0, 1) i

theorem continuous_squareJac {F : ℝ × ℝ → R4} (h : ContDiff ℝ 1 F) (i j : Fin 4) :
    Continuous (squareJac F i j) := by
  have : ∀ v k, Continuous fun p => fderiv ℝ F p v k := fun v k =>
    (continuous_coord k).comp ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact ((this _ i).mul (this _ j)).sub ((this _ j).mul (this _ i))

/-- The integral of a continuous function over the square of angle and radius. -/
def boxIntegral (u : ℝ × ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, u (r, θ)

theorem continuous_boxInner {u : ℝ × ℝ → ℝ} (h : Continuous u) :
    Continuous fun θ => ∫ r in (0 : ℝ)..1, u (r, θ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ r => u (r, θ)) (h.comp continuous_swap) _ _

theorem boxIntegral_add {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    boxIntegral (fun p => u p + v p) = boxIntegral u + boxIntegral v := by
  simp only [boxIntegral]
  rw [← intervalIntegral.integral_add ((continuous_boxInner hu).intervalIntegrable _ _)
    ((continuous_boxInner hv).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_add
    ((hu.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    ((hv.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)

theorem boxIntegral_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) :
    boxIntegral (fun p => c * u p) = c * boxIntegral u := by
  simp [boxIntegral, intervalIntegral.integral_const_mul]

theorem boxIntegral_sum {ι : Type*} (s : Finset ι) {u : ι → ℝ × ℝ → ℝ}
    (h : ∀ i, Continuous (u i)) :
    boxIntegral (fun p => ∑ i ∈ s, u i p) = ∑ i ∈ s, boxIntegral (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boxIntegral]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [boxIntegral_add (h a) (continuous_finsetSum s fun i _ => h i), ih]

open scoped Classical in
/-- The integral `∫ g dxᵢ ∧ dxⱼ` over a square, zero unless it is continuously differentiable. -/
def squareCurrent (F : ℝ × ℝ → R4) : Current₂ := fun i j =>
  if h : ContDiff ℝ 1 F then
    LinearMap.mkContinuous
      { toFun := fun g => boxIntegral fun p => g (F p) * squareJac F i j p
        map_add' := fun g g' => by
          simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, add_mul]
          exact boxIntegral_add ((g.continuous.comp h.continuous).mul (continuous_squareJac h i j))
            ((g'.continuous.comp h.continuous).mul (continuous_squareJac h i j))
        map_smul' := fun c g => by
          simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, mul_assoc,
            boxIntegral_const_mul, RingHom.id_apply] }
      (boxIntegral fun p => |squareJac F i j p|)
      fun g => by
        have hc : Continuous fun p => g (F p) * squareJac F i j p :=
          (g.continuous.comp h.continuous).mul (continuous_squareJac h i j)
        have ha := (continuous_squareJac h i j).abs
        refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
        rw [mul_comm _ ‖g‖, boxIntegral, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((continuous_boxInner hc).norm.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_boxInner ha)).intervalIntegrable _ _) fun θ _ => ?_
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hc.comp (continuous_id.prodMk continuous_const)).norm.intervalIntegrable _ _)
          ((continuous_const.mul (ha.comp (continuous_id.prodMk continuous_const))
            ).intervalIntegrable _ _) fun r _ => ?_
        rw [norm_mul, Real.norm_eq_abs (squareJac F i j (r, θ))]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (abs_nonneg _)
  else 0

theorem squareCurrent_apply {F : ℝ × ℝ → R4} (h : ContDiff ℝ 1 F) (i j : Fin 4) (g : R4 →ᵇ ℝ) :
    squareCurrent F i j g = boxIntegral fun p => g (F p) * squareJac F i j p := by
  rw [squareCurrent, dif_pos h]
  rfl

/-- The square is carried by the points of `[0, 1] × ℝ`. -/
theorem isCarried_squareCurrent {F : ℝ × ℝ → R4} {S : Set R4}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ, F (r, θ) ∈ S) : IsCarried₂ (squareCurrent F) S := by
  intro i j g hg
  by_cases hF : ContDiff ℝ 1 F
  · rw [squareCurrent_apply hF, boxIntegral]
    refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
    refine (intervalIntegral.integral_congr fun r hr => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hr
    simp [hg _ (h r hr θ)]
  · simp [squareCurrent, hF]

theorem squareCurrent_swap (F : ℝ × ℝ → R4) (i j : Fin 4) :
    squareCurrent F j i = -squareCurrent F i j := by
  by_cases h : ContDiff ℝ 1 F
  · refine ContinuousLinearMap.ext fun g => ?_
    rw [neg_apply, squareCurrent_apply h, squareCurrent_apply h, neg_eq_neg_one_mul,
      ← boxIntegral_const_mul]
    exact congrArg boxIntegral (funext fun p => by rw [squareJac, squareJac]; ring)
  · simp only [squareCurrent, dif_neg h]
    exact (neg_zero (G := (R4 →ᵇ ℝ) →L[ℝ] ℝ)).symm

section Green

/-- The order of integration of a continuous function over a rectangle can be changed. -/
theorem intervalIntegral_swap_of_continuous {f : ℝ → ℝ → ℝ} (h : Continuous (uncurry f))
    (a b c d : ℝ) : ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y :=
  intervalIntegral_intervalIntegral_swap
    ((h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

variable {u v : ℝ × ℝ → ℝ}

theorem hasDerivAt_fst (h : ContDiff ℝ 1 u) (r θ : ℝ) :
    HasDerivAt (fun s => u (s, θ)) (fderiv ℝ u (r, θ) (1, 0)) r :=
  ((h.differentiable one_ne_zero (r, θ)).hasFDerivAt).comp_hasDerivAt r
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))

theorem hasDerivAt_snd (h : ContDiff ℝ 1 u) (r θ : ℝ) :
    HasDerivAt (fun s => u (r, s)) (fderiv ℝ u (r, θ) (0, 1)) θ :=
  ((h.differentiable one_ne_zero (r, θ)).hasFDerivAt).comp_hasDerivAt θ
    ((hasDerivAt_const θ r).prodMk (hasDerivAt_id θ))

/-- Green's formula on the square, for a second component of period `2π` in the angle. -/
theorem boxIntegral_green (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hper : ∀ r, v (r, (2 * Real.pi)) = v (r, 0)) :
    boxIntegral (fun p => fderiv ℝ u p (1, 0) - fderiv ℝ v p (0, 1)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (u (1, θ) - u (0, θ)) := by
  have cu : Continuous fun p => fderiv ℝ u p (1, 0) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cv : Continuous fun p => fderiv ℝ v p (0, 1) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have e0 : boxIntegral (fun p => fderiv ℝ v p (0, 1)) = 0 := by
    rw [boxIntegral, intervalIntegral_swap_of_continuous
      (f := fun θ r => fderiv ℝ v (r, θ) (0, 1)) (cv.comp continuous_swap)]
    refine (intervalIntegral.integral_congr fun r _ => ?_).trans intervalIntegral.integral_zero
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_snd hv r θ)
      ((cv.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _), hper, sub_self]
  have e1 : boxIntegral (fun p => fderiv ℝ u p (1, 0)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (u (1, θ) - u (0, θ)) :=
    intervalIntegral.integral_congr fun θ _ =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_fst hu r θ)
        ((cu.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have := boxIntegral_add (u := fun p => fderiv ℝ u p (1, 0) - fderiv ℝ v p (0, 1))
    (v := fun p => fderiv ℝ v p (0, 1)) (cu.sub cv) cv
  simp only [sub_add_cancel, e0, add_zero] at this
  exact this.symm.trans e1

end Green

/-- Periodic maps have periodic derivatives. -/
theorem fderiv_add_period {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {w : E} (h : ∀ x, F (x + w) = F x)
    (x : E) : fderiv ℝ F (x + w) = fderiv ℝ F x := by
  rw [← fderiv_comp_add_right w]
  simp only [h]

/-- The coordinates of the derivative of a smooth map, and their symmetry. -/
theorem hasFDerivAt_fderiv_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → R4} (h : ContDiff ℝ 2 F) (v : E) (k : Fin 4) (p : E) :
    HasFDerivAt (fun q => fderiv ℝ F q v k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp ((fderiv ℝ (fderiv ℝ F) p).flip v)) p := by
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    (((h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p).hasFDerivAt
  have e : (EuclideanSpace.proj (𝕜 := ℝ) k).comp (((fderiv ℝ F p).comp (0 : E →L[ℝ] E)) +
      (fderiv ℝ (fderiv ℝ F) p).flip v) =
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp ((fderiv ℝ (fderiv ℝ F) p).flip v) := by
    ext; simp
  exact e ▸ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p
    (hd.clm_apply (hasFDerivAt_const v p))

theorem contDiff_fderiv_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → R4} (h : ContDiff ℝ 2 F) (v : E) (k : Fin 4) :
    ContDiff ℝ 1 fun q => fderiv ℝ F q v k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
    (((h.fderiv_right (m := 1) (by norm_num))).clm_apply contDiff_const)

/-- The chain rule of a test function along a map, applied to a vector. -/
theorem IsTest.fderiv_comp {g : R4 →ᵇ ℝ} {g' : Fin 4 → (R4 →ᵇ ℝ)} (hg : IsTest g g') {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → R4} {p : E} (hF : DifferentiableAt ℝ F p) :
    HasFDerivAt (fun q => g (F q))
      ((∑ i, g' i (F p) • EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ F p)) p :=
  (hg.hasFDerivAt (F p)).comp p hF.hasFDerivAt

theorem IsTest.contDiff {g : R4 →ᵇ ℝ} {g' : Fin 4 → (R4 →ᵇ ℝ)} (hg : IsTest g g') :
    ContDiff ℝ 1 g := by
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (hg.hasFDerivAt x).differentiableAt, ?_⟩
  rw [funext fun x => (hg.hasFDerivAt x).fderiv]
  exact continuous_finsetSum _ fun i _ => (g' i).continuous.smul continuous_const

/-- **Stokes on a square.** -/
theorem hasBoundary_squareCurrent {F : ℝ × ℝ → R4} (h : ContDiff ℝ 2 F)
    (hper : ∀ r θ, F (r, θ + (2 * Real.pi)) = F (r, θ)) :
    HasBoundary (squareCurrent F)
      (loopCurrent (fun θ => F (1, θ)) - loopCurrent fun θ => F (0, θ)) := by
  refine ⟨squareCurrent_swap F, fun g g' hg j => ?_⟩
  have h1 : ContDiff ℝ 1 F := h.of_le one_le_two
  have hc : ∀ i, Continuous fun p => g' i (F p) * squareJac F i j p := fun i =>
    ((g' i).continuous.comp h1.continuous).mul (continuous_squareJac h1 i j)
  simp only [squareCurrent_apply h1]
  rw [← boxIntegral_sum _ hc]
  let u : ℝ × ℝ → ℝ := fun p => g (F p) * fderiv ℝ F p (0, 1) j
  let v : ℝ × ℝ → ℝ := fun p => g (F p) * fderiv ℝ F p (1, 0) j
  have hu : ContDiff ℝ 1 u := (hg.contDiff.comp h1).mul (contDiff_fderiv_coord h _ j)
  have hv : ContDiff ℝ 1 v := (hg.contDiff.comp h1).mul (contDiff_fderiv_coord h _ j)
  have hvp : ∀ r, v (r, (2 * Real.pi)) = v (r, 0) := fun r => by
    have e : ((r, (2 * Real.pi)) : ℝ × ℝ) = (r, 0) + (0, (2 * Real.pi)) := by simp
    have hp : ∀ x : ℝ × ℝ, F (x + (0, (2 * Real.pi))) = F x := fun x => by
      rw [show x + (0, (2 * Real.pi)) = (x.1, x.2 + (2 * Real.pi)) by simp [Prod.ext_iff]]
      exact hper _ _
    simp only [v]
    rw [e, hp, fderiv_add_period hp]
  have key : ∀ p, (∑ i, g' i (F p) * squareJac F i j p) =
      fderiv ℝ u p (1, 0) - fderiv ℝ v p (0, 1) := by
    intro p
    have hg1 := hg.fderiv_comp (h1.differentiable one_ne_zero p)
    have hs := (h.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    have d1 : HasFDerivAt u _ p := hg1.mul (hasFDerivAt_fderiv_coord h (0, 1) j p)
    have d2 : HasFDerivAt v _ p := hg1.mul (hasFDerivAt_fderiv_coord h (1, 0) j p)
    rw [d1.fderiv, d2.fderiv]
    simp [squareJac, Fin.sum_univ_four, hs]
    ring
  rw [funext key, boxIntegral_green hu hv hvp]
  have hl : ∀ r : ℝ, ContDiff ℝ 1 (fun θ => F (r, θ)) ∧ ∀ θ,
      deriv (fun θ => F (r, θ)) θ = fderiv ℝ F (r, θ) (0, 1) := fun r =>
    ⟨h1.comp (contDiff_const.prodMk contDiff_id), fun θ =>
      ((h1.differentiable one_ne_zero (r, θ)).hasFDerivAt.comp_hasDerivAt θ
        (show HasDerivAt (fun s => (r, s)) ((0 : ℝ), (1 : ℝ)) θ from
          (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ))).deriv⟩
  have hc' : ∀ r : ℝ, Continuous fun θ => u (r, θ) := fun r =>
    hu.continuous.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_sub ((hc' 1).intervalIntegrable _ _)
    ((hc' 0).intervalIntegrable _ _), Pi.sub_apply, sub_apply, loopCurrent_apply (hl 1).1,
    loopCurrent_apply (hl 0).1]
  simp only [u, (hl 1).2, (hl 0).2]

/-- The pull-back of a two-form by a map, on two vectors. -/
def pullForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : Fin 4 → Fin 4 → (R4 →ᵇ ℝ)) (F : E → R4) (v w : E) (p : E) : ℝ :=
  ∑ i, ∑ j, η i j (F p) * (fderiv ℝ F p v i * fderiv ℝ F p w j)

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {η : Fin 4 → Fin 4 → (R4 →ᵇ ℝ)} {η' : Fin 4 → Fin 4 → Fin 4 → (R4 →ᵇ ℝ)}

theorem contDiff_pullForm (hη : ∀ i j, IsTest (η i j) fun k => η' k i j) {F : E → R4}
    (hF : ContDiff ℝ 2 F) (v w : E) : ContDiff ℝ 1 (pullForm η F v w) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((hη i j).contDiff.comp (hF.of_le one_le_two)).mul
      ((contDiff_fderiv_coord hF v i).mul (contDiff_fderiv_coord hF w j))

/-- The pull-back of a closed alternating form is closed. -/
theorem fderiv_pullForm_cyclic (hη : ∀ i j, IsTest (η i j) fun k => η' k i j)
    (hanti : ∀ i j, η j i = -η i j) {F : E → R4} (hF : ContDiff ℝ 2 F) (p : E)
    (hcl : ∀ i j k, η' i j k (F p) + η' j k i (F p) + η' k i j (F p) = 0) (u v w : E) :
    fderiv ℝ (pullForm η F v w) p u + fderiv ℝ (pullForm η F w u) p v +
      fderiv ℝ (pullForm η F u v) p w = 0 := by
  have hd := (hF.of_le one_le_two).differentiable one_ne_zero p
  set D := fun a i => fderiv ℝ F p a i with hD
  set D2 := fun a b i => (fderiv ℝ (fderiv ℝ F) p a b) i with hD2
  have e : ∀ a b c, fderiv ℝ (pullForm η F b c) p a =
      ∑ i, ∑ j, ((∑ k, η' k i j (F p) * D a k) * (D b i * D c j) +
        η i j (F p) * (D2 a b i * D c j + D b i * D2 a c j)) := by
    intro a b c
    have h : HasFDerivAt (pullForm η F b c) _ p := HasFDerivAt.fun_sum fun i _ =>
      HasFDerivAt.fun_sum fun j _ => ((hη i j).fderiv_comp hd).mul
        ((hasFDerivAt_fderiv_coord hF b i p).mul (hasFDerivAt_fderiv_coord hF c j p))
    rw [h.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [D, D2]
    ring
  have hs : ∀ a b i, D2 b a i = D2 a b i := fun a b i => by
    simp only [D2, (hF.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) b a]
  have ho : ∀ i j, η j i (F p) = -η i j (F p) := fun i j => by rw [hanti i j]; rfl
  have first : (∑ i, ∑ j, ∑ k, η' k i j (F p) * D u k * (D v i * D w j)) +
      (∑ i, ∑ j, ∑ k, η' k i j (F p) * D v k * (D w i * D u j)) +
      (∑ i, ∑ j, ∑ k, η' k i j (F p) * D w k * (D u i * D v j)) = 0 := by
    have r1 : ∀ f : Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, f j k i := fun f => by
      conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
    rw [r1 (fun i j k => η' k i j (F p) * D v k * (D w i * D u j)),
      r1 (fun i j k => η' k i j (F p) * D w k * (D u i * D v j)),
      r1 (fun i j k => η' i j k (F p) * D w i * (D u j * D v k))]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => ?_
    linear_combination (D u k * D v i * D w j) * hcl i j k
  have second : ∀ a b c : E, (∑ i, ∑ j, η i j (F p) * (D2 a b i * D c j)) +
      ∑ i, ∑ j, η i j (F p) * (D c i * D2 a b j) = 0 := fun a b c => by
    rw [Finset.sum_comm (f := fun i j => η i j (F p) * (D c i * D2 a b j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by rw [ho i j]; ring
  have s1 := second u v w
  have s2 := second v w u
  have s3 := second w u v
  rw [e, e, e]
  simp only [Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  simp only [hs u v, hs v w, hs w u] at s1 s2 s3 ⊢
  linarith

end Family

/-- The integral of an alternating form over a square is that of its pull-back. -/
theorem sum_squareCurrent_eq {η : Fin 4 → Fin 4 → (R4 →ᵇ ℝ)} (hanti : ∀ i j, η j i = -η i j)
    {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 1 F) :
    ∑ i, ∑ j, squareCurrent F i j (η i j) =
      2 * boxIntegral (pullForm η F (1, 0) (0, 1)) := by
  have hc : ∀ i j, Continuous fun p => η i j (F p) * squareJac F i j p := fun i j =>
    ((η i j).continuous.comp hF.continuous).mul (continuous_squareJac hF i j)
  simp only [squareCurrent_apply hF]
  rw [← boxIntegral_const_mul]
  simp only [← boxIntegral_sum _ (hc _)]
  rw [← boxIntegral_sum _ fun i => continuous_finsetSum _ fun j _ => hc i j]
  refine congrArg boxIntegral (funext fun p => ?_)
  have ho : ∀ i j, η j i (F p) = -η i j (F p) := fun i j => by rw [hanti i j]; rfl
  simp only [squareJac, mul_sub, Finset.sum_sub_distrib, pullForm]
  rw [Finset.sum_comm
    (f := fun i j => η i j (F p) * (fderiv ℝ F p (1, 0) j * fderiv ℝ F p (0, 1) i))]
  have e : ∀ u v : Fin 4 → ℝ, (∑ j, ∑ i, η i j (F p) * (u j * v i)) =
      -∑ i, ∑ j, η i j (F p) * (u i * v j) := fun u v => by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ho i j]; ring
  rw [e (fun k => fderiv ℝ F p (1, 0) k) fun k => fderiv ℝ F p (0, 1) k]
  ring

/-- **The integral of a form over a square in a family.**  It does not change when the form is
closed along the family and zero at the edges. -/
theorem boxIntegral_pullForm_eq {η : Fin 4 → Fin 4 → (R4 →ᵇ ℝ)}
    {η' : Fin 4 → Fin 4 → Fin 4 → (R4 →ᵇ ℝ)} (hη : ∀ i j, IsTest (η i j) fun k => η' k i j)
    (hanti : ∀ i j, η j i = -η i j) {G : ℝ × (ℝ × ℝ) → R4} (hG : ContDiff ℝ 2 G)
    (hper : ∀ t r θ, G (t, r, θ + (2 * Real.pi)) = G (t, r, θ)) {a b : ℝ}
    (hcl : ∀ t ∈ uIcc a b, ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ i j k,
      η' i j k (G (t, r, θ)) + η' j k i (G (t, r, θ)) + η' k i j (G (t, r, θ)) = 0)
    (hedge : ∀ t ∈ uIcc a b, ∀ θ i j, η i j (G (t, 0, θ)) = 0 ∧ η i j (G (t, 1, θ)) = 0) :
    boxIntegral (pullForm η (fun p => G (b, p)) (1, 0) (0, 1)) =
      boxIntegral (pullForm η (fun p => G (a, p)) (1, 0) (0, 1)) := by
  let et : ℝ × (ℝ × ℝ) := (1, 0, 0)
  let er : ℝ × (ℝ × ℝ) := (0, 1, 0)
  let eθ : ℝ × (ℝ × ℝ) := (0, 0, 1)
  let Φ := pullForm η G er eθ
  let U := pullForm η G et eθ
  let V := pullForm η G et er
  have hG1 : ContDiff ℝ 1 G := hG.of_le one_le_two
  have hslice : ∀ t, (pullForm η (fun p => G (t, p)) (1, 0) (0, 1)) = fun p => Φ (t, p) :=
    fun t => funext fun p => by
      have e : fderiv ℝ (fun q => G (t, q)) p =
          (fderiv ℝ G (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) :=
        ((hG1.differentiable one_ne_zero (t, p)).hasFDerivAt.comp p
          ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))).fderiv
      simp [pullForm, Φ, e, er, eθ]
  have hΦ : ContDiff ℝ 1 Φ := contDiff_pullForm hη hG _ _
  have hU : ContDiff ℝ 1 U := contDiff_pullForm hη hG _ _
  have hV : ContDiff ℝ 1 V := contDiff_pullForm hη hG _ _
  have hdt : ∀ q : ℝ × ℝ, ∀ t, HasDerivAt (fun s => Φ (s, q)) (fderiv ℝ Φ (t, q) et) t :=
    fun q t => by
      have hp : HasDerivAt (fun s => (s, q)) ((1 : ℝ), (0 : ℝ × ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
      exact ((hΦ.differentiable one_ne_zero (t, q)).hasFDerivAt).comp_hasDerivAt t hp
  have hsl : ∀ {W : ℝ × (ℝ × ℝ) → ℝ}, ContDiff ℝ 1 W → ∀ t p v,
      fderiv ℝ (fun q => W (t, q)) p v = fderiv ℝ W (t, p) (0, v) := fun {W} hW t p v => by
    have e : fderiv ℝ (fun q => W (t, q)) p =
        (fderiv ℝ W (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) :=
      ((hW.differentiable one_ne_zero (t, p)).hasFDerivAt.comp p
        ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))).fderiv
    simp [e]
  have hVneg : ∀ q, pullForm η G eθ et q = -U q := fun q => by
    simp only [U, pullForm]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hanti i j, BoundedContinuousFunction.coe_neg, Pi.neg_apply]
    ring
  have hz : ∀ t ∈ uIcc a b, boxIntegral (fun p => fderiv ℝ Φ (t, p) et) = 0 := by
    intro t ht
    have e : boxIntegral (fun p => fderiv ℝ Φ (t, p) et) =
        boxIntegral fun p => fderiv ℝ (fun q => U (t, q)) p (1, 0) -
          fderiv ℝ (fun q => V (t, q)) p (0, 1) := by
      refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr
        fun r hr => ?_
      rw [uIcc_of_le zero_le_one] at hr
      have h := fderiv_pullForm_cyclic hη hanti hG (t, r, θ) (hcl t ht r hr θ) et er eθ
      rw [funext hVneg, fderiv_fun_neg, neg_apply] at h
      simp only [hsl hU, hsl hV]
      show fderiv ℝ Φ (t, r, θ) et = fderiv ℝ U (t, r, θ) er - fderiv ℝ V (t, r, θ) eθ
      linarith
    rw [e, boxIntegral_green (u := fun q => U (t, q)) (v := fun q => V (t, q))
      (hU.comp (contDiff_const.prodMk contDiff_id)) (hV.comp (contDiff_const.prodMk contDiff_id))
      fun r => ?_]
    · refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
      simp [U, pullForm, (hedge t ht θ _ _).1, (hedge t ht θ _ _).2]
    · have hp : ∀ x : ℝ × (ℝ × ℝ), G (x + (0, 0, (2 * Real.pi))) = G x := fun x => by
        rw [show x + (0, 0, (2 * Real.pi)) =
            (x.1, x.2.1, x.2.2 + (2 * Real.pi)) by simp [Prod.ext_iff]]
        exact hper _ _ _
      show V (t, r, (2 * Real.pi)) = V (t, r, 0)
      rw [show ((t, r, (2 * Real.pi)) : ℝ × (ℝ × ℝ)) = (t, r, 0) + (0, 0, (2 * Real.pi)) by simp]
      simp only [V, pullForm, hp, fderiv_add_period hp]
  have hc : Continuous fun q => fderiv ℝ Φ q et :=
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ t, Continuous fun p : ℝ × ℝ => fderiv ℝ Φ (t, p) et := fun t =>
    hc.comp (continuous_const.prodMk continuous_id)
  simp only [hslice]
  rw [← sub_eq_zero, boxIntegral, boxIntegral]
  have hcΦ : ∀ t, Continuous fun p : ℝ × ℝ => Φ (t, p) := fun t =>
    hΦ.continuous.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_sub ((continuous_boxInner (hcΦ b)).intervalIntegrable _ _)
    ((continuous_boxInner (hcΦ a)).intervalIntegrable _ _)]
  have e : ∀ θ, (∫ r in (0 : ℝ)..1, Φ (b, r, θ)) - (∫ r in (0 : ℝ)..1, Φ (a, r, θ)) =
      ∫ t in a..b, ∫ r in (0 : ℝ)..1, fderiv ℝ Φ (t, r, θ) et := by
    intro θ
    have hr : ∀ t, IntervalIntegrable (fun r => Φ (t, r, θ)) volume 0 1 := fun t =>
      ((hcΦ t).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral_swap_of_continuous (f := fun t r => fderiv ℝ Φ (t, r, θ) et)
        (hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))),
      ← intervalIntegral.integral_sub (hr b) (hr a)]
    exact intervalIntegral.integral_congr fun r _ =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdt (r, θ) t)
        ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
  simp only [e]
  rw [intervalIntegral_swap_of_continuous
    (f := fun θ t => ∫ r in (0 : ℝ)..1, fderiv ℝ Φ (t, r, θ) et)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) r => fderiv ℝ Φ (q.2, r, q.1) et)
      (hc.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))) _ _)]
  exact (intervalIntegral.integral_congr fun t ht => hz t ht).trans intervalIntegral.integral_zero

/-- The reflected kernel `z ↦ f (-z)`. -/
def reflect (f : R4 →ᵇ ℝ) : R4 →ᵇ ℝ := f.compContinuous ⟨Neg.neg, continuous_neg⟩

@[simp]
theorem reflect_apply (f : R4 →ᵇ ℝ) (z : R4) : reflect f z = f (-z) := rfl

theorem uniformContinuous_reflect {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    UniformContinuous (reflect f) :=
  hf.comp uniformContinuous_neg

/-- **Symmetry**: the kernel can be integrated first over a square. -/
theorem squareCurrent_conv {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 1 F) (i j : Fin 4)
    (L : (R4 →ᵇ ℝ) →L[ℝ] ℝ) {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    squareCurrent F i j (conv L hf) =
      L (conv (squareCurrent F i j) (uniformContinuous_reflect hf)) := by
  have hc : Continuous fun p => squareJac F i j p • shift f (F p) :=
    (continuous_squareJac hF i j).smul ((continuous_shift hf).comp hF.continuous)
  have hi : ∀ θ, Continuous fun r => squareJac F i j (r, θ) • shift f (F (r, θ)) := fun θ =>
    hc.comp (continuous_id.prodMk continuous_const)
  have ho : Continuous fun θ => ∫ r in (0 : ℝ)..1, squareJac F i j (r, θ) • shift f (F (r, θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ r => squareJac F i j (r, θ) • shift f (F (r, θ))) (hc.comp continuous_swap) _ _
  set W := ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (0 : ℝ)..1, squareJac F i j (r, θ) • shift f (F (r, θ))
    with hW
  have key : ∀ M : (R4 →ᵇ ℝ) →L[ℝ] ℝ,
      M W = boxIntegral fun p => M (shift f (F p)) * squareJac F i j p := by
    intro M
    rw [hW, ← M.intervalIntegral_comp_comm (ho.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← M.intervalIntegral_comp_comm ((hi θ).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun r _ => by simp [mul_comm]
  have e : W = conv (squareCurrent F i j) (uniformContinuous_reflect hf) := by
    ext y
    rw [conv_apply, squareCurrent_apply hF]
    refine (key (BoundedContinuousFunction.evalCLM ℝ y)).trans (congrArg boxIntegral ?_)
    funext p
    simp
  rw [squareCurrent_apply hF, ← e, key L]
  simp

/-- The intersection number with a square is symmetric, the kernel reflected. -/
theorem pairing_squareCurrent_comm {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 1 F) (B : Current₂)
    {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    pairing hf (squareCurrent F) B =
      pairing (uniformContinuous_reflect hf) B (squareCurrent F) := by
  simp only [pairing, squareCurrent_conv hF]
  ring

/-- **Invariance in families**: the intersection number of a square with a fixed current is
unchanged while the edges of either stay further from the other than the support of the
kernel. -/
theorem pairing_squareCurrent_eq {B : Current₂} {c : Current₁} (hB : HasBoundary B c)
    {S T : Set R4} (hBc : IsCarried₂ B S) (hc : IsCarried₁ c T) {f : R4 →ᵇ ℝ}
    {f' : Fin 4 → (R4 →ᵇ ℝ)} (h : IsTest f f') {G : ℝ × (ℝ × ℝ) → R4} (hG : ContDiff ℝ 2 G)
    (hper : ∀ t r θ, G (t, r, θ + (2 * Real.pi)) = G (t, r, θ)) {a b : ℝ}
    (hT : ∀ t ∈ uIcc a b, ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ, ∀ y ∈ T, f (G (t, r, θ) - y) = 0)
    (hS : ∀ t ∈ uIcc a b, ∀ θ, ∀ y ∈ S, f (G (t, 0, θ) - y) = 0 ∧ f (G (t, 1, θ) - y) = 0) :
    pairing h.uniform (squareCurrent fun p => G (b, p)) B =
      pairing h.uniform (squareCurrent fun p => G (a, p)) B := by
  have hη : ∀ i j, IsTest (dualForm h.uniform B i j)
      fun k => dualForm (h.uniform' k) B i j := by
    intro i j
    have hneg : ∀ {g : R4 →ᵇ ℝ} {g' : Fin 4 → (R4 →ᵇ ℝ)}, IsTest g g' →
        IsTest (-g) fun k => -g' k := fun hg =>
      ⟨hg.uniform.neg, fun k => (hg.uniform' k).neg, fun x => by
        refine (hg.hasFDerivAt x).neg.congr_fderiv ?_
        ext v
        simp [Finset.sum_neg_distrib]⟩
    have h0 : IsTest (0 : R4 →ᵇ ℝ) fun _ => 0 :=
      ⟨uniformContinuous_const, fun _ => uniformContinuous_const, fun x => by
        refine (hasFDerivAt_const (0 : ℝ) x).congr_fderiv ?_
        ext v
        simp⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact h0
      | exact h.conv _
      | exact hneg (h.conv _)
  have hanti := dualForm_swap h.uniform B
  have h1 : ∀ t, ContDiff ℝ 1 fun p => G (t, p) := fun t =>
    (hG.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
  refine mul_left_cancel₀ (two_ne_zero' ℝ) ?_
  rw [two_mul_pairing (squareCurrent_swap _), two_mul_pairing (squareCurrent_swap _),
    sum_squareCurrent_eq hanti (h1 b), sum_squareCurrent_eq hanti (h1 a)]
  congr 1
  refine boxIntegral_pullForm_eq (η' := fun k i j => dualForm (h.uniform' k) B i j) hη hanti hG
    hper (fun t ht r hr θ => dualForm_closed hB hc h (hT t ht r hr θ)) fun t ht θ i j => ?_
  have hconv : ∀ x, (∀ y ∈ S, f (x - y) = 0) → dualForm h.uniform B i j x = 0 := fun x hx => by
    have e : ∀ k l, B k l (shift f x) = 0 := fun k l => hBc k l _ hx
    fin_cases i <;> fin_cases j <;> simp [dualForm, e]
  exact ⟨hconv _ fun y hy => (hS t ht θ y hy).1, hconv _ fun y hy => (hS t ht θ y hy).2⟩

end Lasagna.GlTwo

end
