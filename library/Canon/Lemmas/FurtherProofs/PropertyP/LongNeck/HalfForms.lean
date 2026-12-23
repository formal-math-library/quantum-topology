/-
Forms on a manifold with a long neck, carried to its halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic

/-!
# Forms on the halves of a long neck

A form on a manifold with a long neck, cut off behind the middle of the neck, is a form on the
manifold with an infinite end of which a half is a part.

## Main definitions

* `FurtherProofs.PropertyP.toHalf j s T f`: the function carried to a half.

## Main results

* `FurtherProofs.PropertyP.IsNeckHalf.isConnection_toHalf`: connections.
* `FurtherProofs.PropertyP.orderSize_eq_of_identification`: the sizes of derivatives agree.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The cut-off behind the middle of the neck. -/
def halfCut (t : ℝ) : ℝ := Real.smoothTransition (3 - 2 * t)

theorem contDiff_halfCut : ContDiff ℝ ∞ halfCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem halfCut_eq_one {t : ℝ} (h : t ≤ 1) : halfCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem halfCut_eq_zero {t : ℝ} (h : 3 / 2 ≤ t) : halfCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem abs_halfCut_le (t : ℝ) : |halfCut t| ≤ 1 :=
  abs_le.2 ⟨(neg_one_lt_zero.le).trans (Real.smoothTransition.nonneg _),
    Real.smoothTransition.le_one _⟩

/-- The cut-off has bounded slope. -/
theorem exists_abs_deriv_halfCut_le : ∃ D : ℝ≥0, ∀ t, |deriv halfCut t| ≤ D := by
  have h0 : ∀ t ∉ Icc (1 : ℝ) (3 / 2), deriv halfCut t = 0 := fun t ht => by
    rcases lt_or_ge t 1 with h1 | h1
    · have h2 : halfCut =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds h1] with s hs using halfCut_eq_one (le_of_lt hs)
      exact h2.deriv_eq.trans (deriv_const _ _)
    · have h2 : 3 / 2 < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
      have h3 : halfCut =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h2] with s hs using halfCut_eq_zero (le_of_lt hs)
      exact h3.deriv_eq.trans (deriv_const _ _)
  obtain ⟨C, hC⟩ := (contDiff_halfCut.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc h0)
  exact ⟨C.toNNReal, fun t => (hC t).trans (Real.le_coe_toNNReal C)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V} {x : L}

/-- The function `f` carried to a half and cut off behind the middle of the neck. -/
def toHalf (j : OpenPartialHomeomorph L M) (s : L → ℝ) (T : ℝ) (f : M → V) (x : L) : V :=
  halfCut (s x - T) • f (j x)

theorem toHalf_eq (hx : s x ≤ T + 1) : toHalf j s T f x = f (j x) := by
  rw [toHalf, halfCut_eq_one (by linarith), one_smul]

namespace IsNeckHalf

variable (h : IsNeckHalf G e' e j s σ T) (hs : IsNeckTimeFunction G e' s) (hT : 2 ≤ T)
include h hs hT

/-- **Smooth functions are carried to smooth functions.** -/
theorem contMDiff_toHalf (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    ContMDiff I 𝓘(ℝ, V) ∞ (toHalf j s T f) := by
  intro x
  rcases lt_or_ge (s x) (2 * T) with hx | hx
  · exact (contDiff_halfCut.comp_contMDiff (hs.contMDiff.sub contMDiff_const)).contMDiffAt.smul
      (hf.contMDiffAt.comp x (h.identification.contMDiffOn.contMDiffAt
        (j.open_source.mem_nhds (h.source_eq ▸ hx))))
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hs.contMDiff.continuous).mem_nhds
      (show T + 3 / 2 < s x by linarith)] with z hz
    have hz' : T + 3 / 2 < s z := hz
    rw [toHalf, halfCut_eq_zero (by linarith), zero_smul]

/-- Sections are carried to sections. -/
theorem isTwisted_toHalf {q : G → ℍ[ℝ]} {f : M → ℍ[ℝ]} (hf : IsTwisted q f) :
    IsTwisted q (toHalf j s T f) := fun g x => by
  rcases lt_or_ge (s x) (2 * T) with hx | hx
  · rw [toHalf, toHalf, hs.smul, h.map_smul g x hx, hf, mul_smul_comm, smul_mul_assoc]
  · rw [toHalf, toHalf, hs.smul, halfCut_eq_zero (by linarith), zero_smul, zero_smul, mul_zero,
      zero_mul]

/-- **Connections are carried to connections.** -/
theorem isConnection_toHalf {κ : Type*} {q : G → ℍ[ℝ]} {A : κ → M → ℍ[ℝ]}
    (hA : IsConnection I q A) : IsConnection I q fun i => toHalf j s T (A i) := fun i =>
  ⟨h.contMDiff_toHalf hs hT (hA i).1, fun x => by
    show (halfCut (s x - T) • A i (j x)).re = 0
    rw [Quaternion.re_smul, (hA i).2.1, smul_zero], h.isTwisted_toHalf hs hT (hA i).2.2⟩

end IsNeckHalf

/-- Derivatives of functions which are identified agree. -/
theorem frameDeriv_eq_of_identification (hj : IsFrameIdentification e' e j)
    {U : Set L} (hU : IsOpen U) (hUj : U ⊆ j.source) {g : L → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hfg : ∀ z ∈ U, g z = f (j z)) (hx : x ∈ U) (i : ι) :
    frameDeriv e' i g x = frameDeriv e i f (j x) := by
  have h1 : g =ᶠ[𝓝 x] f ∘ j := by
    filter_upwards [hU.mem_nhds hx] with w hw using hfg w hw
  rw [← hj.frameDeriv_comp (hUj hx) i (hf.mdifferentiableAt (by simp))]
  unfold frameDeriv
  rw [h1.mfderiv_eq]
  rfl

/-- **Derivatives of forms which are carried to a half.** -/
theorem IsNeckHalf.jetSize_toHalf_le [Fintype ι] (h : IsNeckHalf G e' e j s σ T)
    (hs : IsNeckTimeFunction G e' s) (hT : 2 ≤ T) {D : ℝ≥0} (hD : ∀ t, |deriv halfCut t| ≤ D)
    {a : ι → M → ℍ[ℝ]} (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (x : L) :
    jetSize e' (fun i => toHalf j s T (a i)) x ≤
      ((1 + Fintype.card ι * D : ℝ≥0) : ℝ≥0∞) * j.source.indicator (jetSize e a ∘ j) x := by
  rcases lt_or_ge (s x) (2 * T) with hx | hx
  · have hxj : x ∈ j.source := by rwa [h.source_eq]
    have hsx := hs.contMDiff.mdifferentiableAt (x := x) (by simp)
    have hc : ∀ t, ‖halfCut t‖ₑ ≤ 1 := fun t => by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact abs_halfCut_le t
    have hd : ∀ k, ‖frameDeriv e' k (fun z => halfCut (s z - T)) x‖ₑ ≤ D := fun k => by
      rw [frameDeriv_comp_real (p := fun t => halfCut (t - T)) (contDiff_halfCut.differentiable
        (by simp) |>.comp (differentiable_id.sub_const T) |>.differentiableAt) hsx,
        deriv_comp_sub_const, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, norm_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (norm_nonneg _)
        (hs.abs_frameDeriv_le k x)).trans (hD _))
    have h1 : ∀ i, ‖toHalf j s T (a i) x‖ₑ ≤ ‖a i (j x)‖ₑ := fun i => by
      rw [toHalf, enorm_smul]
      exact mul_le_of_le_one_left' (hc _)
    have h2 : ∀ k i, ‖frameDeriv e' k (toHalf j s T (a i)) x‖ₑ ≤
        ‖frameDeriv e k (a i) (j x)‖ₑ + D * ‖a i (j x)‖ₑ := fun k i => by
      have hai := (ha i).mdifferentiableAt (x := j x) (by simp)
      have h3 : frameDeriv e' k (toHalf j s T (a i)) x =
          halfCut (s x - T) • frameDeriv e' k (a i ∘ j) x +
            frameDeriv e' k (fun z => halfCut (s z - T)) x • a i (j x) :=
        frameDeriv_fun_smul e' k ((contDiff_halfCut.comp_contMDiff
          (hs.contMDiff.sub contMDiff_const)).mdifferentiableAt (by simp))
          (hai.comp x (h.identification.mdifferentiableAt hxj))
      rw [h3, h.identification.frameDeriv_comp hxj k hai]
      refine (enorm_add_le _ _).trans ?_
      rw [enorm_smul, enorm_smul]
      exact add_le_add (mul_le_of_le_one_left' (hc _)) (mul_le_mul_left (hd k) _)
    rw [indicator_of_mem hxj]
    calc jetSize e' (fun i => toHalf j s T (a i)) x
        ≤ formSize a (j x) + ∑ k, (formSize (fun i => frameDeriv e k (a i)) (j x) +
            D * formSize a (j x)) := add_le_add (Finset.sum_le_sum fun i _ => h1 i)
          (Finset.sum_le_sum fun k _ => (Finset.sum_le_sum fun i _ => h2 k i).trans_eq (by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rfl))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← add_assoc,
          ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul, ENNReal.coe_mul, ENNReal.coe_natCast,
          mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right le_self_add _) _)
  · have h1 : ∀ i, toHalf j s T (a i) =ᶠ[𝓝 x] fun _ => 0 := fun i => by
      filter_upwards [(isOpen_lt continuous_const hs.contMDiff.continuous).mem_nhds
        (show T + 3 / 2 < s x by linarith)] with z hz
      have hz' : T + 3 / 2 < s z := hz
      rw [toHalf, halfCut_eq_zero (by linarith), zero_smul]
    have h2 : ∀ k i, frameDeriv e' k (toHalf j s T (a i)) x = 0 := fun k i => by
      unfold frameDeriv
      rw [(h1 i).mfderiv_eq, mfderiv_const]
      rfl
    refine (le_of_eq ?_).trans (zero_le)
    simp [jetSize, formSize, h2, fun i => (h1 i).self_of_nhds]

variable [IsManifold I ∞ M] [Fintype ι]

/-- **The sizes of the derivatives of forms which are identified agree.** -/
theorem orderSize_eq_of_identification {κ : Type*} [Fintype κ] (hj : IsFrameIdentification e' e j)
    (he : IsLocalFrameOn I E ∞ e univ) {U : Set L} (hU : IsOpen U) (hUj : U ⊆ j.source) (m : ℕ)
    {a : κ → M → ℍ[ℝ]} {b : κ → L → ℍ[ℝ]} (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (hab : ∀ i, ∀ z ∈ U, b i z = a i (j z)) (hx : x ∈ U) :
    orderSize e' m b x = orderSize e m a (j x) := by
  induction m generalizing a b x with
  | zero => exact Finset.sum_congr rfl fun i _ => by rw [hab i x hx]
  | succ m ih =>
    exact congrArg₂ (· + ·) (ih ha hab hx) (Finset.sum_congr rfl fun i _ =>
      ih (fun l => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (ha l))
        (fun l z hz => frameDeriv_eq_of_identification hj hU hUj (ha l) (hab l) hz i) hx)

end FurtherProofs.PropertyP
