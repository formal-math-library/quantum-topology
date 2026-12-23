/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Step operators on vector valued functions on the interval

On the square integrable functions on `[0, 1)` with values in `ℂ^δ` a matrix acts at each point,
and cut points divide the interval into slots.  The operators that act on each slot by a matrix
of their own form a star algebra isomorphic to a product of the matrices of the slots of positive
length, and at each vector they are continuous in the cut points and the matrices together.  So
projective families of representations of different groups on `ℂ^δ` can be joined continuously
in one separable Hilbert space.

## Main definitions

* `KTheory.StepSpace`: the Hilbert space.
* `KTheory.stepOperator`: the operator of a sequence of cut points and a tuple of matrices.

## Main results

* `KTheory.stepOperator_mul`, `KTheory.star_stepOperator`, `KTheory.stepOperator_one`: the star
  algebra.
* `KTheory.continuous_stepOperator_apply`: strong continuity.
* `KTheory.separableSpace_stepSpace`, `KTheory.not_finiteDimensional_stepSpace`: the space is
  separable and has infinite dimension.
-/

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

variable (δ : Type*) [Fintype δ]

/-- The square integrable functions on `[0, 1)` with values in `ℂ^δ`. -/
abbrev StepSpace : Type _ :=
  Lp (EuclideanSpace ℂ δ) 2 ((volume : Measure ℝ).restrict (Ico 0 1))

variable {δ}

/-- The restriction of functions to the points below a cut point. -/
def cut (c : ℝ) : StepSpace δ →L[ℂ] StepSpace δ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator (s := Iio c) measurableSet_Iio).toLp
      map_add' := fun f g => Lp.ext <| by
        filter_upwards [Lp.coeFn_add f g,
          ((Lp.memLp (f + g)).indicator (s := Iio c) measurableSet_Iio).coeFn_toLp,
          ((Lp.memLp f).indicator (s := Iio c) measurableSet_Iio).coeFn_toLp,
          ((Lp.memLp g).indicator (s := Iio c) measurableSet_Iio).coeFn_toLp,
          Lp.coeFn_add ((Lp.memLp f).indicator (s := Iio c) measurableSet_Iio).toLp
            ((Lp.memLp g).indicator (s := Iio c) measurableSet_Iio).toLp] with x h h₁ h₂ h₃ h₄
        rw [h₁, h₄, Pi.add_apply, h₂, h₃]
        by_cases hx : x ∈ Iio c
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, h, Pi.add_apply]
        · simp [hx]
      map_smul' := fun z f => Lp.ext <| by
        filter_upwards [Lp.coeFn_smul z f,
          ((Lp.memLp (z • f)).indicator (s := Iio c) measurableSet_Iio).coeFn_toLp,
          ((Lp.memLp f).indicator (s := Iio c) measurableSet_Iio).coeFn_toLp,
          Lp.coeFn_smul z ((Lp.memLp f).indicator (s := Iio c) measurableSet_Iio).toLp]
          with x h h₁ h₂ h₃
        rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
        by_cases hx : x ∈ Iio c <;> simp [hx, h] }
    1 fun f => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [((Lp.memLp f).indicator (s := Iio c) measurableSet_Iio).coeFn_toLp]
        with x hx
      exact hx ▸ norm_indicator_le_norm_self _ _

/-- The values of a cut function. -/
theorem coeFn_cut (c : ℝ) (f : StepSpace δ) :
    cut c f =ᵐ[(volume : Measure ℝ).restrict (Ico 0 1)] (Iio c).indicator f :=
  ((Lp.memLp f).indicator (s := Iio c) measurableSet_Iio).coeFn_toLp

/-- Cuts multiply to the lower one. -/
theorem cut_mul_cut (c d : ℝ) : cut (δ := δ) c * cut d = cut (min c d) :=
  ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_cut c (cut d f), coeFn_cut d f, coeFn_cut (min c d) f]
      with x h₁ h₂ h₃
    rw [mul_apply_eq_comp, h₁, h₃]
    by_cases hc : x < c <;> by_cases hd : x < d <;> simp [hc, hd, h₂]

/-- A cut below the interval is zero. -/
theorem cut_of_nonpos {c : ℝ} (hc : c ≤ 0) : cut (δ := δ) c = 0 :=
  ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_cut c f, Lp.coeFn_zero (EuclideanSpace ℂ δ) 2 _,
      ae_restrict_mem measurableSet_Ico] with x h₁ h₂ hx
    rw [h₁, zero_apply, h₂]
    simp [not_lt.2 (hc.trans hx.1)]

/-- A cut above the interval is the identity. -/
theorem cut_of_one_le {c : ℝ} (hc : 1 ≤ c) : cut (δ := δ) c = 1 :=
  ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_cut c f, ae_restrict_mem measurableSet_Ico] with x h₁ hx
    rw [h₁, one_apply_eq_self]
    simp [hx.2.trans_le hc]

/-- Cuts are self-adjoint. -/
theorem star_cut (c : ℝ) : star (cut (δ := δ) c) = cut c := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun f g => ?_) |>.symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cut c f, coeFn_cut c g] with x h₁ h₂
  rw [h₁, h₂]
  by_cases hx : x ∈ Iio c <;> simp [hx]

/-- **Cuts are strongly continuous in the cut point.** -/
theorem continuous_cut_apply (f : StepSpace δ) : Continuous fun c => cut c f := by
  have hG : Continuous fun c => ⟪f, cut c f⟫_ℂ := by
    have he : (fun c => ⟪f, cut c f⟫_ℂ) =
        fun c => ∫ x in Ico (0 : ℝ) 1, (Iio c).indicator (fun x => ⟪f x, f x⟫_ℂ) x := by
      funext c
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_cut c f] with x hx
      rw [hx]
      by_cases h : x ∈ Iio c <;> simp [h]
    rw [he]
    refine continuous_iff_continuousAt.2 fun c₀ => ?_
    refine continuousAt_of_dominated (bound := fun x => ‖⟪f x, f x⟫_ℂ‖)
      (Eventually.of_forall fun c =>
        ((L2.integrable_inner f f).indicator measurableSet_Iio).aestronglyMeasurable)
      (Eventually.of_forall fun c => Eventually.of_forall fun x =>
        norm_indicator_le_norm_self _ _)
      (L2.integrable_inner f f).norm ?_
    have hnull : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ico 0 1), x ≠ c₀ :=
      ae_restrict_of_ae (Measure.ae_ne volume c₀)
    filter_upwards [hnull] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · refine (continuousAt_const : ContinuousAt (fun _ => ⟪f x, f x⟫_ℂ) c₀).congr ?_
      filter_upwards [Ioi_mem_nhds h] with c hc
      simp [show x < c from hc]
    · refine (continuousAt_const : ContinuousAt (fun _ => (0 : ℂ)) c₀).congr ?_
      filter_upwards [Iio_mem_nhds h] with c hc
      simp [not_lt.2 (le_of_lt (show c < x from hc))]
  refine continuous_iff_continuousAt.2 fun d => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hsq : ∀ c, ‖cut c f - cut d f‖ ^ 2 = (⟪f, cut c f⟫_ℂ).re + (⟪f, cut d f⟫_ℂ).re -
      2 * (⟪f, cut (min c d) f⟫_ℂ).re := fun c => by
    have key : ∀ a b, ⟪cut a f, cut b f⟫_ℂ = ⟪f, cut (min a b) f⟫_ℂ := fun a b => by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        star_cut, ← mul_apply_eq_comp (cut a) (cut b), cut_mul_cut]
    rw [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) (cut c f),
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (cut d f), key, key, key, min_self, min_self]
    simp only [RCLike.re_to_complex]
    ring
  have hlim : Tendsto (fun c => Real.sqrt ((⟪f, cut c f⟫_ℂ).re + (⟪f, cut d f⟫_ℂ).re -
      2 * (⟪f, cut (min c d) f⟫_ℂ).re)) (𝓝 d) (𝓝 0) := by
    refine Continuous.tendsto' ?_ d 0 ?_
    · have := Complex.continuous_re.comp hG
      exact (((this.add continuous_const).sub
        ((this.comp (continuous_id.min continuous_const)).const_mul 2))).sqrt
    · rw [min_self]
      ring_nf
      simp
  refine hlim.congr fun c => ?_
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

variable [DecidableEq δ]

/-- A matrix acting at each point. -/
def constOperator : Matrix δ δ ℂ →⋆ₐ[ℂ] (StepSpace δ →L[ℂ] StepSpace δ) where
  toFun A := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).compLpL 2 _
  map_one' := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix δ δ ℂ)).coeFn_compLpL f]
      with x hx
    rw [hx, map_one]
    rfl
  map_mul' A B := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B)).coeFn_compLpL f,
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A).coeFn_compLpL
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) B).compLpL 2 _ f),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) B).coeFn_compLpL f] with x h₁ h₂ h₃
    rw [h₁, mul_apply_eq_comp, h₂, h₃, map_mul]
    rfl
  map_zero' := by
    rw [map_zero]
    exact ContinuousLinearMap.ext fun f => Lp.ext <| by
      filter_upwards [(0 : EuclideanSpace ℂ δ →L[ℂ] EuclideanSpace ℂ δ).coeFn_compLpL f,
        Lp.coeFn_zero (EuclideanSpace ℂ δ) 2 _] with x h₁ h₂
      rw [h₁, zero_apply, zero_apply, h₂]
      rfl
  map_add' A B := by rw [map_add, ContinuousLinearMap.add_compLpL]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      ContinuousLinearMap.smul_compLpL, map_one]
    congr 1
    exact ContinuousLinearMap.ext fun f => Lp.ext <| by
      filter_upwards [(1 : EuclideanSpace ℂ δ →L[ℂ] EuclideanSpace ℂ δ).coeFn_compLpL f]
        with x hx
      rw [hx]
      rfl
  map_star' A := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℂ) (star A)).coeFn_compLpL f,
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A).coeFn_compLpL g] with x h₁ h₂
    rw [h₁, h₂, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

/-- The values of the function moved by a matrix. -/
theorem coeFn_constOperator (A : Matrix δ δ ℂ) (f : StepSpace δ) :
    constOperator A f =ᵐ[(volume : Measure ℝ).restrict (Ico 0 1)]
      fun x => Matrix.toEuclideanCLM (𝕜 := ℂ) A (f x) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) A).coeFn_compLpL f

/-- The action of a matrix is continuous in the matrix. -/
theorem continuous_constOperator : Continuous (constOperator (δ := δ)) :=
  LinearMap.continuous_of_finiteDimensional
    (constOperator (δ := δ)).toAlgHom.toLinearMap

/-- A matrix commutes with the cuts. -/
theorem commute_constOperator_cut (A : Matrix δ δ ℂ) (c : ℝ) :
    Commute (constOperator A) (cut c) :=
  ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_constOperator A (cut c f), coeFn_cut c (constOperator A f),
      coeFn_constOperator A f, coeFn_cut c f] with x h₁ h₂ h₃ h₄
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h₁, h₂, h₄]
    by_cases hx : x ∈ Iio c <;> simp [hx, h₃]

variable {M : ℕ}

/-- The projection on the slot between two consecutive cut points. -/
def slot (c : ℕ → ℝ) (j : ℕ) : StepSpace δ →L[ℂ] StepSpace δ :=
  cut (c (j + 1)) - cut (c j)

/-- **The step operator**: on the slot `j` it acts by the matrix `V j`. -/
def stepOperator (c : ℕ → ℝ) (V : Fin M → Matrix δ δ ℂ) : StepSpace δ →L[ℂ] StepSpace δ :=
  ∑ j, constOperator (V j) * slot c j

omit [DecidableEq δ] in
/-- The slots are orthogonal projections. -/
theorem slot_mul_slot {c : ℕ → ℝ} (hc : Monotone c) (i j : ℕ) :
    slot (δ := δ) c i * slot c j = if i = j then slot c j else 0 := by
  have h1 := hc (Nat.le_succ i)
  have h2 := hc (Nat.le_succ j)
  simp only [slot, mul_sub, sub_mul, cut_mul_cut]
  rcases lt_trichotomy i j with h | rfl | h
  · have h3 : c (i + 1) ≤ c j := hc h
    rw [if_neg h.ne, min_eq_left (h3.trans h2), min_eq_left (h1.trans (h3.trans h2)),
      min_eq_left h3, min_eq_left (h1.trans h3)]
    abel
  · rw [if_pos rfl, min_self, min_self, min_eq_left h1, min_eq_right h1]
    abel
  · have h3 : c (j + 1) ≤ c i := hc h
    rw [if_neg h.ne', min_eq_right (h3.trans h1), min_eq_right (h2.trans (h3.trans h1)),
      min_eq_right h3, min_eq_right (h2.trans h3)]
    abel

omit [DecidableEq δ] in
/-- The slots add up to the identity. -/
theorem sum_slot {c : ℕ → ℝ} (h0 : c 0 ≤ 0) (h1 : 1 ≤ c M) :
    ∑ j : Fin M, slot (δ := δ) c j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => slot (δ := δ) c j)]
  simp only [slot]
  rw [Finset.sum_range_sub (fun j => cut (δ := δ) (c j)), cut_of_nonpos h0, cut_of_one_le h1,
    sub_zero]

/-- Step operators multiply slot by slot. -/
theorem stepOperator_mul {c : ℕ → ℝ} (hc : Monotone c) (V W : Fin M → Matrix δ δ ℂ) :
    stepOperator c V * stepOperator c W = stepOperator c fun j => V j * W j := by
  have hcomm : ∀ (A : Matrix δ δ ℂ) j, slot c j * constOperator A = constOperator A * slot c j :=
    fun A j => by
      simp only [slot, mul_sub, sub_mul, (commute_constOperator_cut A _).eq]
  simp only [stepOperator, Finset.mul_sum, Finset.sum_mul, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j ?_ (by simp)]
  · rw [mul_assoc, ← mul_assoc (slot c j), hcomm, mul_assoc, slot_mul_slot hc, if_pos rfl,
      ← mul_assoc]
  · intro i _ hij
    rw [mul_assoc, ← mul_assoc (slot c (i : ℕ)), hcomm, mul_assoc, slot_mul_slot hc,
      if_neg (fun h => hij (Fin.ext h)), mul_zero, mul_zero]

/-- The adjoint of a step operator. -/
theorem star_stepOperator (c : ℕ → ℝ) (V : Fin M → Matrix δ δ ℂ) :
    star (stepOperator c V) = stepOperator c fun j => star (V j) := by
  simp only [stepOperator, star_sum, star_mul, slot, star_sub, star_cut, map_star, mul_sub]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_star, (commute_constOperator_cut _ _).eq, (commute_constOperator_cut _ _).eq]

/-- The step operator of the identity matrices. -/
theorem stepOperator_one {c : ℕ → ℝ} (h0 : c 0 ≤ 0) (h1 : 1 ≤ c M) :
    stepOperator (δ := δ) c (fun _ : Fin M => 1) = 1 := by
  simp only [stepOperator, map_one, one_mul]
  exact sum_slot h0 h1

/-- A common factor comes out. -/
theorem stepOperator_smul (c : ℕ → ℝ) (z : ℂ) (V : Fin M → Matrix δ δ ℂ) :
    stepOperator c (fun j => z • V j) = z • stepOperator c V := by
  simp only [stepOperator, map_smul, smul_mul_assoc, Finset.smul_sum]

/-- The matrices of the slots of length zero do not matter. -/
theorem stepOperator_congr {c : ℕ → ℝ} {V W : Fin M → Matrix δ δ ℂ}
    (h : ∀ j : Fin M, c (j + 1) ≠ c j → V j = W j) : stepOperator c V = stepOperator c W :=
  Finset.sum_congr rfl fun j _ => by
    by_cases hj : c (j + 1) = c j
    · simp [slot, hj]
    · rw [h j hj]

/-- Step operators of unitary matrices are unitary. -/
theorem stepOperator_mem_unitary {c : ℕ → ℝ} (hc : Monotone c) (h0 : c 0 ≤ 0) (h1 : 1 ≤ c M)
    {V : Fin M → Matrix δ δ ℂ} (hV : ∀ j, V j ∈ Matrix.unitaryGroup δ ℂ) :
    stepOperator c V ∈ unitary (StepSpace δ →L[ℂ] StepSpace δ) := by
  constructor <;> rw [star_stepOperator, stepOperator_mul hc]
  · simp_rw [Matrix.mem_unitaryGroup_iff'.1 (hV _)]
    exact stepOperator_one h0 h1
  · simp_rw [Matrix.mem_unitaryGroup_iff.1 (hV _)]
    exact stepOperator_one h0 h1

/-- **Step operators are strongly continuous in the cut points and the matrices.** -/
theorem continuous_stepOperator_apply {Y : Type*} [TopologicalSpace Y] {c : Y → ℕ → ℝ}
    {V : Y → Fin M → Matrix δ δ ℂ} (hc : ∀ k, Continuous fun y => c y k)
    (hV : ∀ j, Continuous fun y => V y j) (f : StepSpace δ) :
    Continuous fun y => stepOperator (c y) (V y) f := by
  simp only [stepOperator, sum_apply, mul_apply_eq_comp, slot, sub_apply,
    map_sub]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_constOperator.comp (hV j)).clm_apply
      ((continuous_cut_apply f).comp (hc _))).sub
    ((continuous_constOperator.comp (hV j)).clm_apply
      ((continuous_cut_apply f).comp (hc _)))

omit [DecidableEq δ] in
/-- The space has infinite dimension. -/
theorem not_finiteDimensional_stepSpace [Nonempty δ] :
    ¬ FiniteDimensional ℂ (StepSpace δ) := by
  classical
  intro hfin
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ico 0 1)
  let e : EuclideanSpace ℂ δ := EuclideanSpace.single (Classical.arbitrary δ) 1
  let u : ℕ → StepSpace δ := fun k => indicatorConstLp 2
    (measurableSet_Ico (a := (1 / (k + 2) : ℝ)) (b := 1 / (k + 1)))
    (measure_ne_top μ _) e
  have hdisj : ∀ i j : ℕ, i < j → Disjoint (Ico (1 / (i + 2) : ℝ) (1 / (i + 1)))
      (Ico (1 / (j + 2) : ℝ) (1 / (j + 1))) := fun i j hij => by
    refine Set.disjoint_left.2 fun x hi hj => ?_
    have h : (1 / (j + 1) : ℝ) ≤ 1 / (i + 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : ((i + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.2 hij
      push_cast at this
      linarith
    linarith [hi.1, hj.2]
  have horth : Pairwise fun i j => ⟪u i, u j⟫_ℂ = 0 := fun i j hij => by
    have hd : Ico (1 / (i + 2) : ℝ) (1 / (i + 1)) ∩ Ico (1 / (j + 2) : ℝ) (1 / (j + 1)) = ∅ := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hdisj i j h).inter_eq
      · exact (hdisj j i h).symm.inter_eq
    show ⟪u i, u j⟫_ℂ = 0
    rw [L2.inner_indicatorConstLp_indicatorConstLp, hd]
    simp
  have hne : ∀ k, u k ≠ 0 := fun k h => by
    have hn := congrArg norm h
    rw [norm_zero, norm_indicatorConstLp (by norm_num) (by norm_num)] at hn
    have hlt : (1 / (k + 2) : ℝ) < 1 / (k + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hle : (1 / (k + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(k : ℕ).cast_nonneg (α := ℝ)]
    have hμ : μ.real (Ico (1 / (k + 2) : ℝ) (1 / (k + 1))) = 1 / (k + 1) - 1 / (k + 2) := by
      rw [measureReal_restrict_apply measurableSet_Ico, Ico_inter_Ico, max_eq_left (by positivity),
        min_eq_left hle, Real.volume_real_Ico_of_le hlt.le]
    rw [hμ] at hn
    have : 0 < ‖e‖ * (1 / (k + 1) - 1 / (k + 2) : ℝ) ^ (1 / (2 : ENNReal).toReal) :=
      mul_pos (by simp [e]) (Real.rpow_pos_of_pos (sub_pos.2 hlt) _)
    exact this.ne' hn
  have := (linearIndependent_of_ne_zero_of_inner_eq_zero hne horth).finite
  exact not_finite ℕ

omit [DecidableEq δ] in
/-- The space is not zero. -/
instance [Nonempty δ] : Nontrivial (StepSpace δ) :=
  not_subsingleton_iff_nontrivial.1 fun _ => not_finiteDimensional_stepSpace (δ := δ) inferInstance

omit [DecidableEq δ] in
/-- The space is separable. -/
theorem separableSpace_stepSpace : TopologicalSpace.SeparableSpace (StepSpace δ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

end KTheory
