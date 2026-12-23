/-
Two one-forms that agree on a set, glued near it by a logarithmic cut-off.
-/
import Canon.Lemmas.Analysis.LogCutoff
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.TorusDuality

/-!
# Gluing one-forms

Let the one-forms `l` and `m` agree at the zeros of a function `q`, to the order of the root of `q`.
Then `l` can be changed near these zeros to `m`, with a logarithmic cut-off, such that the exterior
derivative of the new form is, up to a small error, between those of `l` and `m`.

## Main results

* `FurtherProofs.TautFoliation.exists_glue`
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Logarithmic cut-offs of all sizes, with the same proportions. -/
theorem exists_logCutoff_forall {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ σ > 0, ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ s, w s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ δ * σ, w s = 1) ∧ (∀ s, σ ≤ s → w s = 0) ∧ ∀ s, 0 ≤ s → |s * deriv w s| ≤ η := by
  obtain ⟨δ, w, h0, h1, hw, hw1, h2, h3, h4⟩ := exists_logCutoff hη one_pos
  refine ⟨δ, ⟨h0, h1⟩, fun σ hσ => ⟨fun s => w (s / σ), hw.comp (contDiff_id.div_const σ),
    fun s => hw1 _, fun s hs => h2 _ ((div_le_iff₀ hσ).2 hs),
    fun s hs => h3 _ ((one_le_div hσ).2 hs), fun s hs => ?_⟩⟩
  have h5 : deriv (fun s => w (s / σ)) s = deriv w (s / σ) / σ := by
    have := ((hw.differentiable (by simp) (s / σ)).hasDerivAt).comp s
      ((hasDerivAt_id s).div_const σ)
    exact this.deriv.trans (mul_one_div _ _)
  obtain ⟨h6, h7⟩ := h4 (s / σ) (by positivity)
  rw [h5, show s * (deriv w (s / σ) / σ) = s / σ * deriv w (s / σ) by ring]
  exact abs_le.2 ⟨h6, h7.trans hη.le⟩

/-- On the support of the cut-off `χ` the one-forms `l` and `m` agree at the zeros of `q`, to the
order of the root of `q`.  The tangent vectors are measured by `N`. -/
structure IsGluing (N : (x : M) → TangentSpace I x → ℝ) (C : ℝ)
    (l m : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (q χ : M → ℝ) : Prop where
  isSmoothForm_left : Manifold.IsSmoothForm I l
  isSmoothForm_right : Manifold.IsSmoothForm I m
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ q
  contMDiff_cutoff : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ
  nonneg : ∀ x, 0 ≤ q x
  cutoff_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  norm_nonneg : ∀ x v, 0 ≤ N x v
  abs_sub_le : ∀ x ∈ tsupport χ, ∀ v, |m x ![v] - l x ![v]| ≤ C * √(q x) * N x v
  abs_differential_le : ∀ x ∈ tsupport χ, ∀ v,
    |Manifold.differential I q x ![v]| ≤ C * √(q x) * N x v
  abs_differential_cutoff_le : ∀ x ∈ tsupport χ, ∀ v, |Manifold.differential I χ x ![v]| ≤ C * N x v

/-- **Gluing two one-forms that agree on a set.**  With a logarithmic cut-off `w` of the function
`q` the form `l` is changed to `m` near the zeros of `q`.  The new form is close to `l`, and its
exterior derivative is close to a combination of those of `l` and `m`.  The sizes only depend on the
constant in the assumption. -/
theorem exists_glue {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Ioc 0 δ,
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ s, w s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ δ * σ, w s = 1) ∧
      (∀ s, σ ≤ s → w s = 0) ∧ ∀ (N : (x : M) → TangentSpace I x → ℝ)
      (l m : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (q χ : M → ℝ), IsGluing N C l m q χ →
      (∀ x v, |w (q x) * χ x * (m x ![v] - l x ![v])| ≤ ε * N x v) ∧
      ∀ x v v', |Manifold.extDeriv I (fun x => l x + (w (q x) * χ x) • (m x - l x)) x ![v, v'] -
        (Manifold.extDeriv I l x ![v, v'] + w (q x) * χ x *
          (Manifold.extDeriv I m x ![v, v'] - Manifold.extDeriv I l x ![v, v']))| ≤
            ε * N x v * N x v' := by
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (4 * (C ^ 2 + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηε : η * (4 * (C ^ 2 + 1)) = ε := by rw [hη]; field_simp
  obtain ⟨δ, ⟨hδ0, hδ1⟩, h⟩ := exists_logCutoff_forall hη0
  refine ⟨min δ (η ^ 2), ⟨by positivity, (min_le_left _ _).trans_lt hδ1⟩, fun σ hσ => ?_⟩
  obtain ⟨w, hw, hw1, h1, h2, h3⟩ := h σ hσ.1
  refine ⟨w, hw, hw1, fun s hs => h1 s (hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    hσ.1.le)), h2, fun N l m q χ hg => ?_⟩
  have hσ2 : √σ ≤ η := by
    rw [← Real.sqrt_sq hη0.le]
    exact Real.sqrt_le_sqrt (hσ.2.trans (min_le_right _ _))
  -- the cut-off vanishes where `q` is large
  have h4 : ∀ x, w (q x) * √(q x) ≤ η := fun x => by
    rcases le_or_gt σ (q x) with h5 | h5
    · rw [h2 _ h5, zero_mul]
      exact hη0.le
    · exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hw1 _).2).trans
        ((Real.sqrt_le_sqrt h5.le).trans hσ2)
  have h5 : ∀ x v, |w (q x) * χ x * (m x ![v] - l x ![v])| ≤ C * η * N x v := fun x v => by
    by_cases hx : x ∈ tsupport χ
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (hw1 _).1 (hg.cutoff_mem x).1)]
      calc _ ≤ w (q x) * (C * √(q x) * N x v) := mul_le_mul
            (mul_le_of_le_one_right (hw1 _).1 (hg.cutoff_mem x).2) (hg.abs_sub_le x hx v)
            (abs_nonneg _) (hw1 _).1
        _ = C * (w (q x) * √(q x)) * N x v := by ring
        _ ≤ _ := by
          have := hg.norm_nonneg x v
          gcongr
          exact h4 x
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hC hη0.le) (hg.norm_nonneg x v)
  refine ⟨fun x v => (h5 x v).trans (mul_le_mul_of_nonneg_right ?_ (hg.norm_nonneg x v)),
    fun x v v' => ?_⟩
  · nlinarith [sq_nonneg (C - 1)]
  -- the derivative of the cut-off
  have hwq : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => w (q x) := hw.contMDiff.comp hg.contMDiff
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => w (q x) * χ x := hwq.mul hg.contMDiff_cutoff
  have h6 : ∀ v, Manifold.differential I (fun x => w (q x) * χ x) x ![v] =
      w (q x) * Manifold.differential I χ x ![v] +
        χ x * (deriv w (q x) * Manifold.differential I q x ![v]) := fun v => by
    have hq := hg.contMDiff.mdifferentiable (by simp) x
    have h7 := (HasMFDerivAt.comp x ((hw.differentiable (by simp) (q x)).hasDerivAt.hasFDerivAt
      |>.hasMFDerivAt) hq.hasMFDerivAt).mfderiv
    have h8 : Manifold.differential I (fun x => w (q x)) x ![v] =
        deriv w (q x) * Manifold.differential I q x ![v] := by
      rw [Manifold.differential_apply (hwq.mdifferentiable (by simp) x),
        Manifold.differential_apply hq]
      exact (DFunLike.congr_fun h7 v).trans (mul_comm (G := ℝ) _ _)
    rw [Manifold.differential_mul (hwq.mdifferentiable (by simp))
      (hg.contMDiff_cutoff.mdifferentiable (by simp)), ← h8]
    rfl
  have h7 : Manifold.extDeriv I (fun x => l x + (w (q x) * χ x) • (m x - l x)) =
      Manifold.extDeriv I l + (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ)
        (Manifold.differential I fun x => w (q x) * χ x) (m - l) +
          fun x => (w (q x) * χ x) • Manifold.extDeriv I (m - l) x) := by
    have h8 := hg.isSmoothForm_right.sub hg.isSmoothForm_left
    rw [← Manifold.extDeriv_fun_smul hu h8]
    exact Manifold.extDeriv_add hg.isSmoothForm_left (h8.fun_smul hu)
  have h8 : Manifold.extDeriv I m = Manifold.extDeriv I l + Manifold.extDeriv I (m - l) := by
    rw [← Manifold.extDeriv_add hg.isSmoothForm_left
      (hg.isSmoothForm_right.sub hg.isSmoothForm_left), add_sub_cancel]
  have h9 : Manifold.extDeriv I (fun x => l x + (w (q x) * χ x) • (m x - l x)) x ![v, v'] -
      (Manifold.extDeriv I l x ![v, v'] + w (q x) * χ x *
        (Manifold.extDeriv I m x ![v, v'] - Manifold.extDeriv I l x ![v, v'])) =
      Manifold.differential I (fun x => w (q x) * χ x) x ![v] * (m x ![v'] - l x ![v']) -
        Manifold.differential I (fun x => w (q x) * χ x) x ![v'] * (m x ![v] - l x ![v]) := by
    rw [h7, h8]
    have h10 := Manifold.wedgeOne_apply_one (I := I) (ContinuousLinearMap.mul ℝ ℝ)
      (Manifold.differential I fun x => w (q x) * χ x) (m - l) x v v'
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, h10, smul_eq_mul]
    simp
  rw [h9]
  by_cases hx : x ∈ tsupport χ
  · -- on the support of the cut-off
    have h10 : ∀ v v', |Manifold.differential I (fun x => w (q x) * χ x) x ![v] *
        (m x ![v'] - l x ![v'])| ≤ 2 * C ^ 2 * η * N x v * N x v' := fun v v' => by
      have hv := hg.norm_nonneg x v
      have hv' := hg.norm_nonneg x v'
      have hq := Real.sqrt_nonneg (q x)
      have h11 : |Manifold.differential I (fun x => w (q x) * χ x) x ![v]| ≤
          w (q x) * (C * N x v) + |deriv w (q x)| * (C * √(q x) * N x v) := by
        rw [h6]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (hw1 _).1]
          exact mul_le_mul_of_nonneg_left (hg.abs_differential_cutoff_le x hx v) (hw1 _).1
        · rw [abs_mul, abs_mul, abs_of_nonneg (hg.cutoff_mem x).1]
          exact (mul_le_of_le_one_left (by positivity) (hg.cutoff_mem x).2).trans
            (mul_le_mul_of_nonneg_left (hg.abs_differential_le x hx v) (abs_nonneg _))
      have h12 : |deriv w (q x)| * (√(q x) * √(q x)) ≤ η := by
        have := h3 _ (hg.nonneg x)
        rw [abs_mul, abs_of_nonneg (hg.nonneg x), mul_comm] at this
        rwa [Real.mul_self_sqrt (hg.nonneg x)]
      rw [abs_mul]
      refine (mul_le_mul h11 (hg.abs_sub_le x hx v') (abs_nonneg _)
        ((abs_nonneg _).trans h11)).trans ?_
      calc _ = C ^ 2 * (w (q x) * √(q x) + |deriv w (q x)| * (√(q x) * √(q x))) *
            (N x v * N x v') := by ring
        _ ≤ C ^ 2 * (η + η) * (N x v * N x v') := by
          gcongr
          exact h4 x
        _ = _ := by ring
    refine (abs_sub _ _).trans ((add_le_add (h10 v v') (h10 v' v)).trans ?_)
    have h11 := mul_nonneg (hg.norm_nonneg x v) (hg.norm_nonneg x v')
    rw [← hηε]
    nlinarith [mul_nonneg hη0.le h11]
  · -- off the support
    have h10 : ∀ v, Manifold.differential I (fun x => w (q x) * χ x) x ![v] = 0 := fun v => by
      have h11 : (fun x => w (q x) * χ x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        rw [hy, Pi.zero_apply, mul_zero]
      rw [Manifold.differential_apply (hu.mdifferentiable (by simp) x), h11.mfderiv_eq,
        mfderiv_const]
      rfl
    rw [h10, h10, zero_mul, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hε.le (hg.norm_nonneg x v)) (hg.norm_nonneg x v')

end FurtherProofs.TautFoliation
