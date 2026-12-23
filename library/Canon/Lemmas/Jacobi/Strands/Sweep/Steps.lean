/-
Step functions and functions with a rate on an interval, and their products.
-/
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Step functions and rates

A step function on a set has finitely many jump times with their sizes.  A function with a rate
varies by the integral, over the times that fall in the interval, of a weight.  The products of
these are of the same kinds: the jumps of a product are the jumps of one factor times the other
factor, if no time occurs on both sides.

## Main definitions

* `Jacobi.Strands.Sweep.stepSum`: the sum of the jumps up to a time.
* `Jacobi.Strands.Sweep.StepOn`: step functions on a set.
* `Jacobi.Strands.Sweep.HasRate`: functions with a rate on an interval.

## Main results

* `Jacobi.Strands.Sweep.StepOn.mul`
* `Jacobi.Strands.Sweep.StepOn.mul_rate`
* `Jacobi.Strands.Sweep.HasRate.mul`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands.Sweep

variable {ι κ : Type*}

/-- The sum of the sizes of the jumps up to the time `t`. -/
def stepSum (s : Finset ι) (e d : ι → ℝ) (t : ℝ) : ℝ := ∑ j ∈ s, if e j ≤ t then d j else 0

/-- A step function on a set: there it is a constant plus the sizes of the jumps before.  The
set leaves out the times of jumps at which the value is neither of these two. -/
def StepOn (I : Set ℝ) (g : ℝ → ℝ) (s : Finset ι) (e d : ι → ℝ) : Prop :=
  ∃ c, ∀ t ∈ I, g t = c + stepSum s e d t

/-- Products of two sums of jumps. -/
theorem stepSum_mul (s : Finset ι) (e d : ι → ℝ) (u : Finset κ) (f w : κ → ℝ)
    (hne : ∀ i ∈ s, ∀ j ∈ u, d i ≠ 0 → w j ≠ 0 → e i ≠ f j) (t : ℝ) :
    stepSum s e d t * stepSum u f w t =
      stepSum s e (fun i => d i * stepSum u f w (e i)) t +
        stepSum u f (fun j => w j * stepSum s e d (f j)) t := by
  simp only [stepSum]
  rw [Finset.sum_mul_sum]
  calc ∑ i ∈ s, ∑ j ∈ u, (if e i ≤ t then d i else 0) * (if f j ≤ t then w j else 0)
      = ∑ i ∈ s, ∑ j ∈ u, ((if e i ≤ t then d i * (if f j ≤ e i then w j else 0) else 0) +
          if f j ≤ t then w j * (if e i ≤ f j then d i else 0) else 0) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        by_cases hd : d i = 0
        · simp [hd]
        by_cases hw : w j = 0
        · simp [hw]
        rcases lt_or_gt_of_ne (hne i hi j hj hd hw) with hlt | hlt
        · rw [if_pos hlt.le, if_neg (not_le.2 hlt)]
          by_cases hf : f j ≤ t
          · simp [hf, hlt.le.trans hf, mul_comm]
          · simp [hf]
        · rw [if_neg (not_le.2 hlt), if_pos hlt.le]
          by_cases he : e i ≤ t
          · simp [he, hlt.le.trans he]
          · simp [he]
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by
            by_cases he : e i ≤ t <;> simp [he, Finset.mul_sum]
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hf : f j ≤ t <;> simp [hf, Finset.mul_sum]

theorem stepSum_congr {s : Finset ι} {e d d' : ι → ℝ} (h : ∀ i ∈ s, d i = d' i) (t : ℝ) :
    stepSum s e d t = stepSum s e d' t :=
  Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem stepSum_add_const_mul (s : Finset ι) (e p d : ι → ℝ) (b t : ℝ) :
    stepSum s e (fun i => p i + b * d i) t = stepSum s e p t + b * stepSum s e d t := by
  simp only [stepSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- **The product of two step functions.**  It is a step function where one of the two vanishes and
is a step, or both are steps. -/
theorem StepOn.mul {I S T : Set ℝ} {g h : ℝ → ℝ} {s : Finset ι} {e d : ι → ℝ} {u : Finset κ}
    {f w : κ → ℝ} (hg : StepOn I g s e d) (hh : StepOn S h u f w)
    (hne : ∀ i ∈ s, ∀ j ∈ u, d i ≠ 0 → w j ≠ 0 → e i ≠ f j)
    (hT : ∀ t ∈ T, t ∈ I ∧ t ∈ S ∨ t ∈ I ∧ g t = 0 ∨ t ∈ S ∧ h t = 0)
    (hlive : ∀ i ∈ s, d i ≠ 0 → e i ∈ S) (hfI : ∀ j ∈ u, w j ≠ 0 → f j ∈ I) :
    StepOn T (fun t => g t * h t) (s.disjSum u) (Sum.elim e f)
      (Sum.elim (fun i => d i * h (e i)) fun j => g (f j) * w j) := by
  obtain ⟨a, hg⟩ := hg
  obtain ⟨b, hh⟩ := hh
  refine ⟨a * b, fun t ht => ?_⟩
  have key : g t * h t = (a + stepSum s e d t) * (b + stepSum u f w t) := by
    rcases hT t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hg t h1, hh t h2]
    · rw [← hg t h1, h2, zero_mul, zero_mul]
    · rw [← hh t h1, h2, mul_zero, mul_zero]
  have e1 : stepSum s e (fun i => d i * h (e i)) t =
      stepSum s e (fun i => d i * stepSum u f w (e i)) t + b * stepSum s e d t := by
    rw [← stepSum_add_const_mul]
    refine stepSum_congr (fun i hi => ?_) t
    by_cases hd : d i = 0
    · simp [hd]
    · rw [hh _ (hlive i hi hd)]
      ring
  have e2 : stepSum u f (fun j => g (f j) * w j) t =
      stepSum u f (fun j => w j * stepSum s e d (f j)) t + a * stepSum u f w t := by
    rw [← stepSum_add_const_mul]
    refine stepSum_congr (fun j hj => ?_) t
    by_cases hw : w j = 0
    · simp [hw]
    · rw [hg _ (hfI j hj hw)]
      ring
  have hsplit : stepSum (s.disjSum u) (Sum.elim e f)
      (Sum.elim (fun i => d i * h (e i)) fun j => g (f j) * w j) t =
      stepSum s e (fun i => d i * h (e i)) t + stepSum u f (fun j => g (f j) * w j) t := by
    simp only [stepSum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    rfl
  simp only [key, hsplit, e1, e2]
  linear_combination stepSum_mul s e d u f w hne t

/-- On a subset of an interval only the jumps inside the interval count. -/
theorem StepOn.restrict {I T : Set ℝ} {g : ℝ → ℝ} {s : Finset ι} {e d : ι → ℝ}
    (hg : StepOn I g s e d) {x y : ℝ} (hT : T ⊆ I) (hT' : T ⊆ Icc x y)
    (hne : ∀ t ∈ T, ∀ i ∈ s, d i ≠ 0 → e i ≠ t) :
    StepOn T g (s.filter fun i => e i ∈ Ioo x y) e d := by
  obtain ⟨c, hg⟩ := hg
  refine ⟨c + ∑ i ∈ s, if e i ≤ x then d i else 0, fun t ht => ?_⟩
  obtain ⟨htx, hty⟩ := hT' ht
  rw [hg t (hT ht), stepSum, stepSum, Finset.sum_filter, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (c + ·) (Finset.sum_congr rfl fun i hi => ?_)
  by_cases hd : d i = 0
  · simp [hd]
  have h := hne t ht i hi hd
  by_cases h1 : e i ≤ x
  · simp [h1, h1.trans htx, h1.not_gt]
  · by_cases h2 : e i ≤ t
    · simp [h1, h2, not_le.1 h1, (lt_of_le_of_ne h2 h).trans_le hty]
    · simp [h1, h2]

/-- The step of the indicator of the positive values of an affine function. -/
theorem stepOn_affine_pos (α β : ℝ) :
    StepOn {t | β = 0 ∨ -α / β ≠ t} (fun t => if 0 < α + β * t then (1 : ℝ) else 0)
      (Finset.univ : Finset Unit) (fun _ => -α / β) (fun _ => Real.sign β) := by
  rcases lt_trichotomy β 0 with hb | rfl | hb
  · refine ⟨1, fun t ht => ?_⟩
    have hne : -α / β ≠ t := ht.resolve_left hb.ne
    simp only [stepSum, Finset.univ_unique, Finset.sum_singleton, Real.sign_of_neg hb]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h.le, if_neg (by rw [div_lt_iff_of_neg hb] at h; linarith)]; norm_num
    · rw [if_neg (not_le.2 h), if_pos (by rw [lt_div_iff_of_neg hb] at h; linarith)]; norm_num
  · exact ⟨if 0 < α then 1 else 0, fun t _ => by simp [stepSum]⟩
  · refine ⟨0, fun t ht => ?_⟩
    have hne : -α / β ≠ t := ht.resolve_left hb.ne'
    simp only [stepSum, Finset.univ_unique, Finset.sum_singleton, Real.sign_of_pos hb]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h.le, if_pos (by rw [div_lt_iff₀ hb] at h; linarith)]; norm_num
    · rw [if_neg (not_le.2 h), if_neg (by rw [lt_div_iff₀ hb] at h; linarith)]; norm_num

/-! ### Rates -/

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- On `[a, b]` the function `h` varies by the integral of `G` over the times `τ` in between. -/
structure HasRate (μ : Measure X) (a b : ℝ) (h : ℝ → ℝ) (τ G : X → ℝ) : Prop where
  measurable : Measurable τ
  integrable : Integrable G μ
  sub_eq : ∀ x y, a ≤ x → x ≤ y → y ≤ b → h y - h x = ∫ z, (τ ⁻¹' Ioc x y).indicator G z ∂μ

/-- The integral of the weight over the times between `z` and `t`, counted with sign. -/
def primitive (μ : Measure X) (τ G : X → ℝ) (z t : ℝ) : ℝ :=
  (∫ w, (τ ⁻¹' Ioc z t).indicator G w ∂μ) - ∫ w, (τ ⁻¹' Ioc t z).indicator G w ∂μ

theorem primitive_self (μ : Measure X) (τ G : X → ℝ) (z : ℝ) : primitive μ τ G z z = 0 :=
  sub_self _

/-- The primitive has the rate. -/
theorem hasRate_primitive {μ : Measure X} {τ G : X → ℝ} (hτ : Measurable τ) (hG : Integrable G μ)
    (z a b : ℝ) : HasRate μ a b (primitive μ τ G z) τ G := by
  refine ⟨hτ, hG, fun x y _ hxy _ => ?_⟩
  have hi : ∀ p q, Integrable ((τ ⁻¹' Ioc p q).indicator G) μ :=
    fun p q => hG.indicator (hτ measurableSet_Ioc)
  have hs : ∀ p q, Integrable
      (fun w => (τ ⁻¹' Ioc p q).indicator G w - (τ ⁻¹' Ioc q p).indicator G w) μ :=
    fun p q => (hi p q).sub (hi q p)
  simp only [primitive]
  rw [← integral_sub (hi _ _) (hi _ _), ← integral_sub (hi _ _) (hi _ _),
    ← integral_sub (hs z y) (hs z x)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [indicator, mem_preimage, mem_Ioc]
  split_ifs <;> grind

/-- **The product of a step function and a function with a rate.** -/
theorem StepOn.mul_rate {μ : Measure X} {a b : ℝ} {g h : ℝ → ℝ} {τ G : X → ℝ} {T : Set ℝ}
    {s : Finset ι} {e d : ι → ℝ} (hg : StepOn T g s e d) (hh : HasRate μ a b h τ G)
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) (hx : x ∈ T) (hy : y ∈ T)
    (hne : ∀ᵐ z ∂μ, τ z ∈ Ioc x y → G z = 0 ∨
      τ z ∈ T ∧ ∀ j ∈ s, d j ≠ 0 → e j ≠ τ z) :
    Integrable (fun z => (τ ⁻¹' Ioc x y).indicator (fun z => g (τ z) * G z) z) μ ∧
      g y * h y - g x * h x = (∑ j ∈ s, if e j ∈ Ioc x y then d j * h (e j) else 0) +
        ∫ z, (τ ⁻¹' Ioc x y).indicator (fun z => g (τ z) * G z) z ∂μ := by
  obtain ⟨c, hg⟩ := hg
  have hm : ∀ p q, MeasurableSet (τ ⁻¹' Ioc p q) := fun p q => hh.measurable measurableSet_Ioc
  have hgx := hg x hx
  have hgy := hg y hy
  have hF : Integrable (fun z => g x * (τ ⁻¹' Ioc x y).indicator G z +
      ∑ j ∈ s, if e j ∈ Ioc x y then d j * (τ ⁻¹' Ioc (e j) y).indicator G z else 0) μ := by
    refine ((hh.integrable.indicator (hm _ _)).const_mul _).add (integrable_finsetSum _ fun j _ => ?_)
    split_ifs
    · exact (hh.integrable.indicator (hm _ _)).const_mul _
    · exact integrable_zero _ _ _
  have hae : (fun z => (τ ⁻¹' Ioc x y).indicator (fun z => g (τ z) * G z) z) =ᵐ[μ]
      fun z => g x * (τ ⁻¹' Ioc x y).indicator G z +
        ∑ j ∈ s, if e j ∈ Ioc x y then d j * (τ ⁻¹' Ioc (e j) y).indicator G z else 0 := by
    filter_upwards [hne] with z hz
    by_cases hτ : τ z ∈ Ioc x y
    · rcases hz hτ with hz | ⟨hzT, hz⟩
      · simp [indicator, hz]
      simp only [indicator, mem_preimage, hτ, if_true]
      rw [hg _ hzT, hgx, stepSum, stepSum, add_mul, add_mul,
        Finset.sum_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
      by_cases hd : d j = 0
      · simp [hd]
      have h1 := hz j hj hd
      rcases le_or_gt (e j) x with hl | hl
      · rw [if_pos (hl.trans hτ.1.le), if_pos hl, if_neg fun hjj => (absurd hjj.1 (not_lt.2 hl) : False)]
        simp
      · rw [if_neg (not_le.2 hl), zero_mul, zero_add]
        rcases lt_or_gt_of_ne h1 with hl' | hl'
        · rw [if_pos hl'.le, if_pos ⟨hl, hl'.le.trans hτ.2⟩, if_pos ⟨hl', hτ.2⟩]
        · rw [if_neg (not_le.2 hl'), zero_mul]
          simp [not_lt.2 hl'.le]
    · simp only [indicator, mem_preimage, hτ, if_false, mul_zero, zero_add]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      split_ifs with h1 h2
      · exact absurd ⟨h1.1.trans h2.1, h2.2⟩ hτ
      · simp
      · rfl
  refine ⟨hF.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add ((hh.integrable.indicator (hm _ _)).const_mul _)
    (integrable_finsetSum _ fun j _ => by
      split_ifs
      · exact (hh.integrable.indicator (hm _ _)).const_mul _
      · exact integrable_zero _ _ _), integral_const_mul, ← hh.sub_eq x y hax hxy hyb,
    integral_finsetSum _ fun j _ => by
      split_ifs
      · exact (hh.integrable.indicator (hm _ _)).const_mul _
      · exact integrable_zero _ _ _]
  have hsum : ∀ j ∈ s, (∫ z, if e j ∈ Ioc x y then d j * (τ ⁻¹' Ioc (e j) y).indicator G z
      else 0 ∂μ) = if e j ∈ Ioc x y then d j * (h y - h (e j)) else 0 := fun j _ => by
    split_ifs with hj
    · rw [integral_const_mul, ← hh.sub_eq _ _ (hax.trans hj.1.le) hj.2 hyb]
    · simp
  rw [Finset.sum_congr rfl hsum]
  have hd : g y - g x = ∑ j ∈ s, if e j ∈ Ioc x y then d j else 0 := by
    rw [hgx, hgy, stepSum, stepSum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : e j ≤ x
    · simp [h1, h1.trans hxy, not_lt.2 h1]
    · simp [h1, lt_of_not_ge h1, mem_Ioc]
  have : g y * h y - g x * h x = (g y - g x) * h y + g x * (h y - h x) := by ring
  rw [this, hd, Finset.sum_mul]
  conv_rhs => rw [← add_assoc, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- **The product of two functions with rates** whose times are almost never equal. -/
theorem HasRate.mul {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν] {a b : ℝ}
    {f h : ℝ → ℝ} {σ F : X → ℝ} {τ G : Y → ℝ} (hf : HasRate μ a b f σ F)
    (hh : HasRate ν a b h τ G) (hne : ∀ᵐ q ∂μ.prod ν, F q.1 * G q.2 = 0 ∨ σ q.1 ≠ τ q.2)
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    Integrable (fun z => (σ ⁻¹' Ioc x y).indicator (fun z => F z * h (σ z)) z) μ ∧
    Integrable (fun z => (τ ⁻¹' Ioc x y).indicator (fun z => f (τ z) * G z) z) ν ∧
      f y * h y - f x * h x =
        (∫ z, (σ ⁻¹' Ioc x y).indicator (fun z => F z * h (σ z)) z ∂μ) +
          ∫ z, (τ ⁻¹' Ioc x y).indicator (fun z => f (τ z) * G z) z ∂ν := by
  set P : X × Y → ℝ := fun q => (σ ⁻¹' Ioc x y).indicator F q.1 *
    (τ ⁻¹' Ioc x y).indicator G q.2 with hP
  have hPi : Integrable P (μ.prod ν) :=
    (hf.integrable.indicator (hf.measurable measurableSet_Ioc)).mul_prod
      (hh.integrable.indicator (hh.measurable measurableSet_Ioc))
  set A : Set (X × Y) := {q | σ q.1 < τ q.2}
  have hA : MeasurableSet A :=
    measurableSet_lt (hf.measurable.comp measurable_fst) (hh.measurable.comp measurable_snd)
  have h1 : ∀ z, (σ ⁻¹' Ioc x y).indicator (fun z => F z * h (σ z)) z =
      (σ ⁻¹' Ioc x y).indicator F z * h y - ∫ w, A.indicator P (z, w) ∂ν := fun z => by
    by_cases hz : σ z ∈ Ioc x y
    · have e := hh.sub_eq (σ z) y (hax.trans hz.1.le) hz.2 hyb
      have e' : ∫ w, A.indicator P (z, w) ∂ν = F z * (h y - h (σ z)) := by
        rw [e, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        by_cases hw : σ z < τ w
        · by_cases hwy : τ w ≤ y <;>
            simp [A, P, indicator, hz.1, hz.2, hw, hwy, hz.1.trans hw]
        · simp [A, indicator, hw]
      rw [e', indicator_of_mem (by exact hz), indicator_of_mem (by exact hz)]
      ring
    · have e0 : (fun w => A.indicator P (z, w)) = 0 := funext fun w =>
        indicator_apply_eq_zero.2 fun _ => by
          simp [P, indicator_of_notMem (show z ∉ σ ⁻¹' Ioc x y from hz)]
      simp [indicator_of_notMem (show z ∉ σ ⁻¹' Ioc x y from hz), e0]
  have h2 : ∀ w, (τ ⁻¹' Ioc x y).indicator (fun w => f (τ w) * G w) w =
      f x * (τ ⁻¹' Ioc x y).indicator G w +
        ∫ z, {q : X × Y | σ q.1 ≤ τ q.2}.indicator P (z, w) ∂μ := fun w => by
    by_cases hw : τ w ∈ Ioc x y
    · have e := hf.sub_eq x (τ w) hax hw.1.le (hw.2.trans hyb)
      have e' : ∫ z, {q : X × Y | σ q.1 ≤ τ q.2}.indicator P (z, w) ∂μ =
          (f (τ w) - f x) * G w := by
        rw [e, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : σ z ≤ τ w
        · by_cases hzx : x < σ z <;>
            simp [P, indicator, hw.1, hw.2, hz, hzx, hz.trans hw.2]
        · simp [indicator, hz]
      rw [e', indicator_of_mem (by exact hw), indicator_of_mem (by exact hw)]
      ring
    · have e0 : (fun z => {q : X × Y | σ q.1 ≤ τ q.2}.indicator P (z, w)) = 0 :=
        funext fun z => indicator_apply_eq_zero.2 fun _ => by
          simp [P, indicator_of_notMem (show w ∉ τ ⁻¹' Ioc x y from hw)]
      simp [indicator_of_notMem (show w ∉ τ ⁻¹' Ioc x y from hw), e0]
  have i1 : Integrable (fun z => ∫ w, A.indicator P (z, w) ∂ν) μ :=
    (hPi.indicator hA).integral_prod_left
  have hA' : MeasurableSet {q : X × Y | σ q.1 ≤ τ q.2} :=
    measurableSet_le (hf.measurable.comp measurable_fst) (hh.measurable.comp measurable_snd)
  have i2 : Integrable (fun w => ∫ z, {q : X × Y | σ q.1 ≤ τ q.2}.indicator P (z, w) ∂μ) ν :=
    (hPi.indicator hA').integral_prod_right
  have j1 := (hf.integrable.indicator (hf.measurable (measurableSet_Ioc (a := x) (b := y))))
  have j2 := (hh.integrable.indicator (hh.measurable (measurableSet_Ioc (a := x) (b := y))))
  refine ⟨((j1.mul_const (h y)).sub i1).congr (ae_of_all _ fun z => (h1 z).symm),
    ((j2.const_mul (f x)).add i2).congr (ae_of_all _ fun w => (h2 w).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ h1), integral_congr_ae (ae_of_all _ h2),
    integral_sub (j1.mul_const _) i1, integral_add (j2.const_mul _) i2, integral_mul_const,
    integral_const_mul, ← hf.sub_eq x y hax hxy hyb, ← hh.sub_eq x y hax hxy hyb,
    integral_integral (f := fun z w => A.indicator P (z, w)) (hPi.indicator hA), integral_integral_symm (f := fun w z => {q : X × Y | σ q.1 ≤ τ q.2}.indicator P (z, w))
      (hPi.indicator hA').swap]
  have he : ∫ q, A.indicator P q ∂μ.prod ν =
      ∫ q, {q : X × Y | σ q.1 ≤ τ q.2}.indicator P q ∂μ.prod ν := by
    refine integral_congr_ae ?_
    filter_upwards [hne] with q hq
    rcases hq with hq | hq
    · have : P q = 0 := by
        simp only [P, indicator]
        split_ifs <;> simp_all
      simp [indicator, this]
    · simp only [A, indicator, mem_ofPred_eq]
      by_cases hlt : σ q.1 < τ q.2
      · rw [if_pos hlt, if_pos hlt.le]
      · rw [if_neg hlt, if_neg fun h => hlt (lt_of_le_of_ne h hq)]
  simp only [he]
  ring

end Jacobi.Strands.Sweep

end
