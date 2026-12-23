/-
Paths of monopole fields that come to rest, with all derivatives in the direction of the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Limit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm

/-!
# Limits of paths in the norms of the cylinder

A path of smooth pairs whose velocity decays exponentially, in all Sobolev norms of the pieces of
length one of the cylinder, tends to a smooth pair at the same rate in all these norms.

## Main results

* `FurtherProofs.MonopoleKnot.pathNormNat_reverse`: the norms of a path run backwards.
* `FurtherProofs.MonopoleKnot.exists_pathNormNat_sub_le_mul`: the rate of convergence.
* `FurtherProofs.MonopoleKnot.exists_pathNormNat_sub_le_exp`: the limit at `∞`.
* `FurtherProofs.MonopoleKnot.exists_pathNormNat_sub_le_exp'`: the limit at `-∞`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A continuous function which decays exponentially from some time on does so from any time on. -/
private theorem exists_le_exp {f : ℝ → ℝ} (hf : Continuous f) {C T δ : ℝ}
    (h : ∀ t ≥ T, f t ≤ C * Real.exp (-δ * t)) (a : ℝ) :
    ∃ C : ℝ, ∀ t ≥ a, f t ≤ C * Real.exp (-δ * t) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := T)).bddAbove_image
    (f := fun t => f t * Real.exp (δ * t)) (by fun_prop)
  refine ⟨max C M, fun t ht => ?_⟩
  rcases le_total T t with h1 | h1
  · exact (h t h1).trans (by gcongr; exact le_max_left _ _)
  · have h2 : f t * Real.exp (δ * t) ≤ max C M :=
      (hM ⟨t, ⟨ht, h1⟩, rfl⟩).trans (le_max_right _ _)
    rwa [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The norm of a path is bounded by those of its slices and of its velocity. -/
theorem pathNormNat_succ_le_add (k : ℕ) (z : ℝ → MonopoleFloer.Field Y) {B : ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, fieldNorm e (k + 1) (z s) ≤ B) :
    pathNormNat e (k + 1) z ≤ B + pathNormNat e k (timeDeriv 1 z) := by
  have h0 : ∀ k x, 0 ≤ fieldNorm e k x := fun k x => Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := (h0 _ _).trans (hB 0 (by simp))
  have h1 : ∫ t in Icc (0 : ℝ) 1, fieldNorm e (k + 1) (z t) ^ 2 ≤ B ^ 2 := by
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1)
      (f := fun t => fieldNorm e (k + 1) (z t) ^ 2) (C := B ^ 2) (by simp) fun t ht => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (h0 _ _) (hB t ht) 2
    simpa using (le_abs_self _).trans h2
  have h2 : 0 ≤ ∑ j ∈ Finset.range (k + 1), ∫ t in Icc (0 : ℝ) 1,
      fieldNorm e (k - j) (timeDeriv j (timeDeriv 1 z) t) ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨add_nonneg hB0 (Real.sqrt_nonneg _), ?_⟩
  rw [Finset.sum_range_succ', add_sq, pathNormNat, Real.sq_sqrt h2]
  simp only [timeDeriv_succ', Nat.add_sub_add_right, Nat.sub_zero]
  have h3 : timeDeriv 0 z = z := by
    funext t
    simp [timeDeriv]
  rw [h3]
  have h4 := mul_nonneg hB0 (Real.sqrt_nonneg (∑ j ∈ Finset.range (k + 1),
    ∫ t in Icc (0 : ℝ) 1, fieldNorm e (k - j) (timeDeriv (j + 1) z t) ^ 2))
  linarith

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- **A path run backwards** has the same norms. -/
theorem pathNormNat_reverse (k : ℕ) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    pathNormNat e k (fun s => z (1 - s)) = pathNormNat e k z := by
  have h1 : ∀ j t, timeDeriv j (fun s => z (1 - s)) t = (-1 : ℝ) ^ j • timeDeriv j z (1 - t) :=
    fun j t => Prod.ext
      (funext fun y => congrFun (iteratedDeriv_comp_const_sub j (fun s => (z s).1 y) 1) t)
      (funext fun y => congrFun (iteratedDeriv_comp_const_sub j (fun s => (z s).2 y) 1) t)
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
  simp only [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h2 := fun t => isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz j) t
  simp only [fieldNorm_smul he _ (h2 _), abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun t => fieldNorm e (k - j) (timeDeriv j z t) ^ 2) (a := 0) (b := 1) 1

variable [T2Space Y]

/-- **The rate of convergence** of a path is that of its velocity, with a constant which does not
depend on the path. -/
theorem exists_pathNormNat_sub_le_mul (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ A : ℝ,
    ∀ (z : ℝ → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y) (C T : ℝ), IsSmoothFamily z →
      IsSmoothField x → TendsToField e atTop z x → (∀ t ≥ T,
        pathNormNat e (k + 2) (fun s => timeDeriv 1 z (t + s)) ≤ C * Real.exp (-δ * t)) →
      ∀ t ≥ T, pathNormNat e k (fun s => z (t + s) - x) ≤ A * C * Real.exp (-δ * t) := by
  obtain ⟨A, hA, h1⟩ := exists_fieldNorm_le_pathNormNat he (k + 1)
  refine ⟨A / δ + 1, fun z x C T hz hx hlim h t ht => ?_⟩
  have hs := isSmoothField_slice hz
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  have hshift {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) (t : ℝ) :
      IsSmoothFamily fun s => w (t + s) := isSmoothFamily_comp hw (contDiff_const.add contDiff_id)
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans (h T le_rfl))
    (Real.exp_pos _)
  have h2 (r : ℝ) (hr : T ≤ r) :
      fieldNorm e (k + 1) (timeDeriv 1 z r) ≤ A * C * Real.exp (-δ * r) := by
    have h3 := h1 _ (hshift hv r) 0 (by simp)
    rw [add_zero] at h3
    rw [mul_assoc]
    exact h3.trans (mul_le_mul_of_nonneg_left (h r hr) hA)
  have h3 (s : ℝ) (hs' : T ≤ s) :
      fieldNorm e (k + 1) (z s - x) ≤ A * C / δ * Real.exp (-δ * s) := by
    refine ge_of_tendsto (by simpa only [add_zero] using
      ((tendsToField_iff he hs hx).1 hlim (k + 1)).const_add (A * C / δ * _)) ?_
    filter_upwards [eventually_ge_atTop s] with r hr
    refine (fieldNorm_sub_le he (hs s) (hs r) hx _).trans (add_le_add_left ?_ _)
    rw [fieldNorm_sub_comm he (hs _) (hs _)]
    exact fieldNorm_sub_le_exp he hz hδ (by positivity) hr fun r hr => h2 r (hs'.trans hr.1)
  have h4 : timeDeriv 1 (fun s => z (t + s) - x) = fun s => timeDeriv 1 z (t + s) := by
    funext s
    simp only [timeDeriv_one]
    exact Prod.ext
      (funext fun y => (deriv_sub_const _).trans (deriv_comp_const_add (fun s => (z s).1 y) t s))
      (funext fun y => (deriv_sub_const _).trans (deriv_comp_const_add (fun s => (z s).2 y) t s))
  have hw : IsSmoothFamily fun s => z (t + s) - x :=
    ⟨(hshift hz t).1.sub (isSmoothFamily_const hx).1,
      (hshift hz t).2.sub (isSmoothFamily_const hx).2⟩
  refine (pathNormNat_succ_le he hw k).1.trans ((pathNormNat_succ_le_add k _
    (B := A * C / δ * Real.exp (-δ * t)) fun s hs => ?_).trans ?_)
  · refine (h3 (t + s) (by linarith [hs.1])).trans ?_
    have h5 : -δ * (t + s) ≤ -δ * t := by nlinarith [hs.1]
    gcongr
  · rw [h4]
    refine (add_le_add le_rfl (((pathNormNat_succ_le he (hshift hv t) k).1.trans
      (pathNormNat_succ_le he (hshift hv t) (k + 1)).1).trans (h t ht))).trans_eq ?_
    ring

variable {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {δ : ℝ} (hδ : 0 < δ)
include hz hδ

/-- **The limit at `∞`** of a path whose velocity decays exponentially. -/
theorem exists_pathNormNat_sub_le_exp (h : ∀ k, ∃ C T : ℝ, ∀ t ≥ T,
      pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤ C * Real.exp (-δ * t)) :
    ∃ x, IsSmoothField x ∧ TendsToField e atTop z x ∧ ∀ (k : ℕ) (a : ℝ), ∃ C : ℝ, ∀ t ≥ a,
      pathNormNat e k (fun s => z (t + s) - x) ≤ C * Real.exp (-δ * t) := by
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  obtain ⟨x, hx, hlim, -⟩ := exists_fieldNorm_sub_le_exp he hz hδ fun k => by
    obtain ⟨A, hA, h2⟩ := exists_fieldNorm_le_pathNormNat he k
    obtain ⟨C, T, h3⟩ := h (k + 1)
    refine ⟨A * C, T, fun t ht => ?_⟩
    have h4 := h2 (fun s => timeDeriv 1 z (t + s))
      (isSmoothFamily_comp hv (contDiff_const.add contDiff_id)) 0 (by simp)
    rw [add_zero] at h4
    rw [mul_assoc]
    exact h4.trans (mul_le_mul_of_nonneg_left (h3 t ht) hA)
  refine ⟨x, hx, hlim, fun k a => ?_⟩
  obtain ⟨A, hA⟩ := exists_pathNormNat_sub_le_mul he k hδ
  obtain ⟨C, T, hC⟩ := h (k + 2)
  refine exists_le_exp (continuous_pathNormNat_family he ?_ k) (hA z x C T hz hx hlim hC) a
  have h2 : IsSmoothFamily fun p : ℝ × ℝ => z (p.1 + p.2) :=
    isSmoothFamily_comp hz (contDiff_fst.add contDiff_snd)
  have h3 := isSmoothFamily_const (P := ℝ × ℝ) hx
  exact ⟨h2.1.sub h3.1, h2.2.sub h3.2⟩

/-- **The limit at `-∞`** of a path whose velocity decays exponentially. -/
theorem exists_pathNormNat_sub_le_exp' (h : ∀ k, ∃ C T : ℝ, ∀ t ≤ T,
      pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤ C * Real.exp (δ * t)) :
    ∃ x, IsSmoothField x ∧ TendsToField e atBot z x ∧ ∀ (k : ℕ) (b : ℝ), ∃ C : ℝ, ∀ t ≤ b,
      pathNormNat e k (fun s => z (t + s) - x) ≤ C * Real.exp (δ * t) := by
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  have hshift : ∀ {w : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily w → ∀ t,
      IsSmoothFamily fun s => w (t + s) := fun hw t =>
    isSmoothFamily_comp hw (contDiff_const.add contDiff_id)
  have hr : IsSmoothFamily fun t => z (-t) := isSmoothFamily_comp hz contDiff_neg
  have h1 : ∀ t, timeDeriv 1 (fun t => z (-t)) t = -timeDeriv 1 z (-t) := fun t => by
    simp only [timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_comp_neg (fun s => (z s).1 y) t)
      (funext fun y => deriv_comp_neg (fun s => (z s).2 y) t)
  obtain ⟨x, hx, hlim, h2⟩ := exists_pathNormNat_sub_le_exp he hr hδ fun k => by
    obtain ⟨C, T, hC⟩ := h k
    refine ⟨C * Real.exp (-δ), -T, fun t ht => ?_⟩
    have h3 : (fun s => timeDeriv 1 (fun t => z (-t)) (t + s)) =
        (-1 : ℝ) • fun s => timeDeriv 1 z (-t - 1 + (1 - s)) := funext fun s => by
      rw [h1, Pi.smul_apply, neg_one_smul]
      ring_nf
    have h4 := hshift hv (-t - 1)
    have h5 : IsSmoothFamily fun s => timeDeriv 1 z (-t - 1 + (1 - s)) :=
      isSmoothFamily_comp h4 (contDiff_const.sub contDiff_id)
    rw [h3, pathNormNat_smul he k h5, abs_neg, abs_one, one_mul, pathNormNat_reverse he k h4]
    refine (hC _ (by linarith)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  refine ⟨x, hx, ?_, fun k b => ?_⟩
  · refine (tendsToField_iff he (isSmoothField_slice hz) hx).2 fun k => ?_
    refine (((tendsToField_iff he (isSmoothField_slice hr) hx).1 hlim k).comp
      tendsto_neg_atBot_atTop).congr fun t => ?_
    rw [Function.comp_apply, neg_neg]
  · obtain ⟨C, hC⟩ := h2 k (-b - 1)
    refine ⟨C * Real.exp δ, fun t ht => ?_⟩
    have h3 := hshift hr (-t - 1)
    have h4 := pathNormNat_reverse he k (z := fun s => z (-(-t - 1 + s)) - x)
      ⟨h3.1.sub (isSmoothFamily_const hx).1, h3.2.sub (isSmoothFamily_const hx).2⟩
    have h5 : ∀ s, -(-t - 1 + (1 - s)) = t + s := fun s => by ring
    simp only [h5] at h4
    rw [h4]
    refine (hC (-t - 1) (by linarith)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf

end FurtherProofs.MonopoleKnot
