/-
Norms of functions on parts of framed manifolds, with derivatives in square mean.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Sobolev norms on parts of a framed manifold

The norm of order `k` of a function over a part of a framed manifold adds up the norms in `L²` of
its iterated derivatives along the frame.

## Main definition

* `FurtherProofs.MonopoleKnot.sobolevSize e K k f`: the norm.

## Main results

* `FurtherProofs.MonopoleKnot.sobolevSize_lt_top`: the norm of a smooth function over a compact
  set is finite.
* `FurtherProofs.MonopoleKnot.exists_sobolevSize_apply_le`: smooth coefficients are bounded.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The norms in `L²` over `K` of the derivatives of `f` along the frame up to the order `k`. -/
def sobolevSize (e : ι → (x : M) → TangentSpace I x) (K : Set M) : ℕ → (M → V) → ℝ≥0∞
  | 0, f => eLpNorm f 2 ((frameVolume e).restrict K)
  | k + 1, f => sobolevSize e K k f + ∑ i, sobolevSize e K k (frameDeriv e i f)

variable {e : ι → (x : M) → TangentSpace I x} {K L : Set M} {k : ℕ} {f g : M → V}

/-- The norm of order zero. -/
theorem sobolevSize_zero (f : M → V) :
    sobolevSize e K 0 f = eLpNorm f 2 ((frameVolume e).restrict K) := rfl

/-- The norm of the next order. -/
theorem sobolevSize_succ (k : ℕ) (f : M → V) :
    sobolevSize e K (k + 1) f =
      sobolevSize e K k f + ∑ i, sobolevSize e K k (frameDeriv e i f) := rfl

/-- The norms increase with the order. -/
theorem sobolevSize_le_succ : sobolevSize e K k f ≤ sobolevSize e K (k + 1) f := le_self_add

/-- A derivative costs one order. -/
theorem sobolevSize_frameDeriv_le (i : ι) :
    sobolevSize e K k (frameDeriv e i f) ≤ sobolevSize e K (k + 1) f :=
  (Finset.single_le_sum (f := fun i ↦ sobolevSize e K k (frameDeriv e i f))
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans le_add_self

/-- The norms increase with the set. -/
theorem sobolevSize_mono (h : K ⊆ L) : sobolevSize e K k f ≤ sobolevSize e L k f := by
  induction k generalizing f with
  | zero => exact eLpNorm_mono_measure f (Measure.restrict_mono h le_rfl)
  | succ k ih => exact add_le_add ih (Finset.sum_le_sum fun i _ ↦ ih)

/-- The norm over an open set depends only on the function there. -/
theorem sobolevSize_congr {U : Set M} (hU : IsOpen U) (h : EqOn f g U) :
    sobolevSize e U k f = sobolevSize e U k g := by
  induction k generalizing f g with
  | zero => exact eLpNorm_congr_ae ((ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ h))
  | succ k ih =>
    refine congrArg₂ (· + ·) (ih h) (Finset.sum_congr rfl fun i _ ↦ ih fun x hx ↦ ?_)
    exact congrArg (fun L : TangentSpace I x →L[ℝ] V ↦ L (e i x))
      (h.eventuallyEq_of_mem (hU.mem_nhds hx)).mfderiv_eq

/-- The norm of zero. -/
theorem sobolevSize_fun_zero : sobolevSize e K k (fun _ ↦ (0 : V)) = 0 := by
  induction k with
  | zero => exact eLpNorm_zero'
  | succ k ih =>
    have h (i : ι) : frameDeriv e i (fun _ : M ↦ (0 : V)) = fun _ ↦ 0 :=
      funext fun x ↦ frameDeriv_fun_const e i 0 x
    simp [sobolevSize_succ, h, ih]

variable [T2Space M] [FiniteDimensional ℝ V]

/-- The norm of a smooth function over a compact set is finite. -/
theorem sobolevSize_lt_top (he : IsLocalFrameOn I E ∞ e univ) (hK : IsCompact K)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) : sobolevSize e K k f < ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume he
  induction k generalizing f with
  | zero =>
    have : IsFiniteMeasure ((frameVolume e).restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact (MemLp.of_bound hf.continuous.aestronglyMeasurable C
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hC))).2
  | succ k ih =>
    exact ENNReal.add_lt_top.2 ⟨ih hf, ENNReal.sum_lt_top.2 fun i _ ↦
      ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf)⟩

omit [T2Space M] in
/-- The norm of a sum. -/
theorem sobolevSize_add_le (he : IsLocalFrameOn I E ∞ e univ) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) :
    sobolevSize e K k (fun x ↦ f x + g x) ≤ sobolevSize e K k f + sobolevSize e K k g := by
  induction k generalizing f g with
  | zero =>
    exact eLpNorm_add_le hf.continuous.aestronglyMeasurable hg.continuous.aestronglyMeasurable
      one_le_two
  | succ k ih =>
    have hd {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) (i : ι) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
    have h (i : ι) : frameDeriv e i (fun x ↦ f x + g x) =
        fun x ↦ frameDeriv e i f x + frameDeriv e i g x := funext fun x ↦
      frameDeriv_fun_add e i (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    simp only [sobolevSize_succ, h]
    refine (add_le_add (ih hf hg) (Finset.sum_le_sum fun i _ ↦ ih (hd hf i) (hd hg i))).trans_eq ?_
    rw [Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

omit [T2Space M] in
/-- The norm of a finite sum. -/
theorem sobolevSize_sum_le (he : IsLocalFrameOn I E ∞ e univ) {κ : Type*} (t : Finset κ)
    {g : κ → M → V} (hg : ∀ j, ContMDiff I 𝓘(ℝ, V) ∞ (g j)) :
    sobolevSize e K k (fun x ↦ ∑ j ∈ t, g j x) ≤ ∑ j ∈ t, sobolevSize e K k (g j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using sobolevSize_fun_zero.le
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (sobolevSize_add_le he (hg j) (contMDiff_finsetSum fun j _ ↦ hg j)).trans
      (add_le_add le_rfl ih)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
/-- Smooth coefficients are bounded in every norm over a compact set. -/
theorem exists_sobolevSize_apply_le (he : IsLocalFrameOn I E ∞ e univ) (hK : IsCompact K)
    {A : M → V →L[ℝ] W} (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ A) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      sobolevSize e K k (fun x ↦ A x (f x)) ≤ C * sobolevSize e K k f := by
  induction k generalizing A with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA.continuous.continuousOn
    refine ⟨C.toNNReal, fun f hf ↦ eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx ↦ ?_)) 2⟩
    exact ((A x).le_opNNNorm _).trans (mul_le_mul_left (NNReal.le_toNNReal_of_coe_le (hC x hx)) _)
  | succ k ih =>
    have hd (i : ι) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hA
    obtain ⟨C, hC⟩ := ih hA
    choose D hD using fun i ↦ ih (hd i)
    refine ⟨C + ∑ i, (D i + C), fun f hf ↦ ?_⟩
    have hf' (i : ι) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
    have h (i : ι) : frameDeriv e i (fun x ↦ A x (f x)) =
        fun x ↦ frameDeriv e i A x (f x) + A x (frameDeriv e i f x) := funext fun x ↦
      frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
        (hA.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [sobolevSize_succ]
    simp only [h]
    push_cast
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ((hC f hf).trans (mul_le_mul_right sobolevSize_le_succ _))
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [add_mul]
    refine (sobolevSize_add_le he (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hd i) hf)
      (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hA (hf' i))).trans (add_le_add ?_ ?_)
    · exact (hD i f hf).trans (mul_le_mul_right sobolevSize_le_succ _)
    · exact (hC _ (hf' i)).trans (mul_le_mul_right (sobolevSize_frameDeriv_le i) _)

end FurtherProofs.MonopoleKnot
