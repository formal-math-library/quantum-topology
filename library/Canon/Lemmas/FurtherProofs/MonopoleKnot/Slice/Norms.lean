/-
The derivative of a tame perturbation is bounded in all Sobolev norms of a slice.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameJet
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Sobolev norms on a slice

The derivative of a tame perturbation at a smooth pair is bounded from `L²_j` to `L²_j` on the
closed three-manifold, for every `j`: this is the bound on the cylinder for paths that do not depend
on the time.  The norms of the definition are compared with the jet norms of functions along the
frame.

## Main results

* `FurtherProofs.MonopoleKnot.exists_fieldNorm_fieldDerivative_le`: the derivative.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (jetNorm jetNorm_mono jetNorm_nonneg meanNorm meanNorm_sq)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  [MeasurableSpace Y] [BorelSpace Y]

/-- The norm of a path that does not depend on the time. -/
theorem pathNormNat_const (k : ℕ) (x : MonopoleFloer.Field Y) :
    pathNormNat e k (fun _ => x) = fieldNorm e k x := by
  have h0 : ∀ m, fieldNorm e m (0 : MonopoleFloer.Field Y) = 0 := fun m => by
    have h1 : ∀ l y, derivNormSq e l (0 : Y → ℍ[ℝ]) y = 0 := fun l y => derivNormSq_const_zero l y
    have h2 : ∀ l y, derivNormSq e l (fun _ : Y => (0 : ℝ)) y = 0 := fun l y =>
      derivNormSq_const_zero l y
    simp [fieldNorm, h1, h2]
  have h1 : ∀ j t, timeDeriv (j + 1) (fun _ : ℝ => x) t = 0 := fun j t =>
    Prod.ext (funext fun y => by simp [timeDeriv, iteratedDeriv_const])
      (funext fun y => by simp [timeDeriv, iteratedDeriv_const])
  have h2 : ∀ t, timeDeriv 0 (fun _ : ℝ => x) t = x := fun t => by simp [timeDeriv]
  rw [pathNormNat, Finset.sum_range_succ']
  simp [h0, h1, h2, Real.sqrt_sq (show 0 ≤ fieldNorm e k x from Real.sqrt_nonneg _)]

section Jets

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V} {h : MonopoleFloer.Field Y}

include he

/-- The sums of squares of the derivatives of a smooth function are integrable. -/
theorem integrable_derivNormSq (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (l : ℕ) :
    Integrable (derivNormSq e l f) (frameVolume e) :=
  integrable_frameVolume he ((continuous_derivNormSq he l (P := ℝ) (F := fun _ => f)
    (hf.comp contMDiff_snd)).comp (Continuous.prodMk_right (0 : ℝ)))

/-- The derivatives of order `l` in square mean are bounded by the jet norm. -/
theorem integral_derivNormSq_le (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (l : ℕ) :
    ∫ y, derivNormSq e l f y ∂frameVolume e ≤ jetNorm e l f ^ 2 := by
  induction l generalizing f with
  | zero => exact (meanNorm_sq he hf.continuous).ge
  | succ l ih =>
    have hd : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (frameDeriv e i f) := fun i =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
    have h0 : ∀ i, 0 ≤ jetNorm e l (frameDeriv e i f) := fun i => jetNorm_nonneg l _
    have h1 : 0 ≤ meanNorm e f := ENNReal.toReal_nonneg
    simp only [derivNormSq, jetNorm]
    rw [integral_finsetSum _ fun i _ => integrable_derivNormSq he (hd i) l]
    refine (Finset.sum_le_sum fun i _ => ih (hd i)).trans ?_
    simp only [Fin.sum_univ_three]
    nlinarith [h0 0, h0 1, h0 2, mul_nonneg (h0 0) (h0 1), mul_nonneg (h0 0) (h0 2),
      mul_nonneg (h0 1) (h0 2), mul_nonneg h1 (h0 0), mul_nonneg h1 (h0 1), mul_nonneg h1 (h0 2)]

/-- The jet norm is bounded by the derivatives in square mean. -/
theorem jetNorm_sq_le (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (m : ℕ) :
    jetNorm e m f ^ 2 ≤
      4 ^ m * ∑ l ∈ Finset.range (m + 1), ∫ y, derivNormSq e l f y ∂frameVolume e := by
  induction m generalizing f with
  | zero => simpa [jetNorm, derivNormSq] using (meanNorm_sq he hf.continuous).le
  | succ m ih =>
    have hd : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (frameDeriv e i f) := fun i =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
    have h1 : ∑ i, jetNorm e m (frameDeriv e i f) ^ 2 ≤ 4 ^ m *
        ∑ l ∈ Finset.range (m + 1), ∫ y, derivNormSq e (l + 1) f y ∂frameVolume e := by
      refine (Finset.sum_le_sum fun i _ => ih (hd i)).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      simp only [derivNormSq]
      exact (integral_finsetSum _ fun i _ => integrable_derivNormSq he (hd i) l).symm
    have h2 : meanNorm e f ^ 2 = ∫ y, derivNormSq e 0 f y ∂frameVolume e :=
      meanNorm_sq he hf.continuous
    have h3 : 0 ≤ ∫ y, derivNormSq e 0 f y ∂frameVolume e :=
      integral_nonneg fun y => derivNormSq_nonneg _ _ _
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    rw [Finset.sum_range_succ', pow_succ' (4 : ℝ), jetNorm]
    simp only [Fin.sum_univ_three] at h1 ⊢
    nlinarith [sq_nonneg (meanNorm e f - jetNorm e m (frameDeriv e 0 f)),
      sq_nonneg (meanNorm e f - jetNorm e m (frameDeriv e 1 f)),
      sq_nonneg (meanNorm e f - jetNorm e m (frameDeriv e 2 f)),
      sq_nonneg (jetNorm e m (frameDeriv e 0 f) - jetNorm e m (frameDeriv e 1 f)),
      sq_nonneg (jetNorm e m (frameDeriv e 0 f) - jetNorm e m (frameDeriv e 2 f)),
      sq_nonneg (jetNorm e m (frameDeriv e 1 f) - jetNorm e m (frameDeriv e 2 f)),
      mul_le_mul_of_nonneg_right h4 h3]

/-- The square of the norm of a smooth pair as a sum over the components. -/
theorem fieldNorm_sq_eq (hh : IsSmoothField h) (k : ℕ) : fieldNorm e k h ^ 2 =
    ∑ l ∈ Finset.range (k + 1), ∫ y, derivNormSq e l h.2 y ∂frameVolume e +
      ∑ i, ∑ l ∈ Finset.range (k + 1),
        ∫ y, derivNormSq e l (fun p => h.1 p i) y ∂frameVolume e := by
  have h1 : ∀ l i, Integrable (derivNormSq e l fun p => h.1 p i) (frameVolume e) := fun l i =>
    integrable_derivNormSq he (contMDiff_pi_space.1 hh.1 i) l
  rw [fieldNorm, Real.sq_sqrt (Finset.sum_nonneg fun l _ => integral_nonneg fun y =>
    add_nonneg (derivNormSq_nonneg _ _ _) (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _)),
    Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_add (integrable_derivNormSq he hh.2 l) (integrable_finsetSum _ fun i _ => h1 l i),
    integral_finsetSum _ fun i _ => h1 l i]

/-- The jet norms of the components of a smooth pair. -/
theorem jetNorm_component_le (hh : IsSmoothField h) (k : ℕ) :
    jetNorm e k h.2 ≤ 2 ^ k * fieldNorm e k h ∧
      ∀ i, jetNorm e k (fun p => h.1 p i) ≤ 2 ^ k * fieldNorm e k h := by
  have h0 : 0 ≤ fieldNorm e k h := Real.sqrt_nonneg _
  have h1 := fieldNorm_sq_eq he hh k
  have h2 : ∀ i, 0 ≤ ∑ l ∈ Finset.range (k + 1), ∫ y, derivNormSq e l (fun p => h.1 p i) y
      ∂frameVolume e := fun i => Finset.sum_nonneg fun l _ => integral_nonneg fun y =>
    derivNormSq_nonneg _ _ _
  have h3 : 0 ≤ ∑ l ∈ Finset.range (k + 1), ∫ y, derivNormSq e l h.2 y ∂frameVolume e :=
    Finset.sum_nonneg fun l _ => integral_nonneg fun y => derivNormSq_nonneg _ _ _
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨(sq_le_sq₀ (jetNorm_nonneg _ _) (by positivity)).1 ?_, fun i =>
    (sq_le_sq₀ (jetNorm_nonneg _ _) (by positivity)).1 ?_⟩
  · refine (jetNorm_sq_le he hh.2 k).trans ?_
    rw [mul_pow, ← h4, h1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h2 i))
      (by positivity)
  · refine (jetNorm_sq_le he (contMDiff_pi_space.1 hh.1 i) k).trans ?_
    rw [mul_pow, ← h4, h1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le h3
      (Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.range (k + 1),
        ∫ y, derivNormSq e l (fun p => h.1 p i) y ∂frameVolume e) (fun i _ => h2 i)
          (Finset.mem_univ i))) (by positivity)

/-- The norm of a smooth pair is bounded by the jet norms of the components. -/
theorem fieldNorm_le_jetNorm (hh : IsSmoothField h) (k : ℕ) : fieldNorm e k h ≤
    (k + 1) * (jetNorm e k h.2 + ∑ i, jetNorm e k fun p => h.1 p i) := by
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ∑ l ∈ Finset.range (k + 1), ∫ y, derivNormSq e l f y
        ∂frameVolume e ≤ (k + 1) * jetNorm e k f ^ 2 := fun {V} _ _ {f} hf => by
    refine (Finset.sum_le_sum fun l hl => (integral_derivNormSq_le he hf l).trans
      (pow_le_pow_left₀ (jetNorm_nonneg _ _) (jetNorm_mono
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) f) 2)).trans_eq ?_
    simp
  have h0 : 0 ≤ jetNorm e k h.2 := jetNorm_nonneg _ _
  have h1 : ∀ i, 0 ≤ jetNorm e k fun p => h.1 p i := fun i => jetNorm_nonneg _ _
  have h2 : 0 ≤ jetNorm e k h.2 + ∑ i, jetNorm e k fun p => h.1 p i :=
    add_nonneg h0 (Finset.sum_nonneg fun i _ => h1 i)
  have h3 : jetNorm e k h.2 ^ 2 + ∑ i, jetNorm e k (fun p => h.1 p i) ^ 2 ≤
      (jetNorm e k h.2 + ∑ i, jetNorm e k fun p => h.1 p i) ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [mul_nonneg (h1 0) (h1 1), mul_nonneg (h1 0) (h1 2), mul_nonneg (h1 1) (h1 2),
      mul_nonneg h0 (h1 0), mul_nonneg h0 (h1 1), mul_nonneg h0 (h1 2)]
  refine (sq_le_sq₀ (show 0 ≤ fieldNorm e k h from Real.sqrt_nonneg _) (by positivity)).1 ?_
  rw [fieldNorm_sq_eq he hh, mul_pow]
  refine (add_le_add (key hh.2) (Finset.sum_le_sum fun i _ =>
    key (contMDiff_pi_space.1 hh.1 i))).trans ?_
  rw [← Finset.mul_sum, ← mul_add]
  have h4 : (1 : ℝ) ≤ k + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ k + 1),
    mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (k + 1) *
      (jetNorm e k h.2 + ∑ i, jetNorm e k fun p => h.1 p i) ^ 2)]

end Jets

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [CompactSpace Y] [T2Space Y]

/-- **The derivative of a tame perturbation is bounded in all Sobolev norms.** -/
theorem exists_fieldNorm_fieldDerivative_le (hq : IsTame he u q) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (j : ℕ) : ∃ C : ℝ, ∀ h, IsSmoothField h →
      fieldNorm e j (fieldDerivative q ![h] x) ≤ C * fieldNorm e j h := by
  obtain ⟨C, hC⟩ := (hq.derivative_sobolev (max 2 j) (le_max_left _ _) j (le_max_right _ _) 0).1
    (fun _ => x) (isSmoothFamily_const hx)
  refine ⟨C, fun h hh => ?_⟩
  have h1 := hC ![fun _ => h] (fun i => by
    fin_cases i
    exact isSmoothFamily_const hh)
  have h2 : slicewiseDerivative q ![fun _ => h] (fun _ => x) =
      fun _ => fieldDerivative q ![h] x := by
    funext t
    simp only [slicewiseDerivative]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [h2, pathNormNat_const] at h1
  simpa [pathNormNat_const] using h1

end FurtherProofs.MonopoleKnot
