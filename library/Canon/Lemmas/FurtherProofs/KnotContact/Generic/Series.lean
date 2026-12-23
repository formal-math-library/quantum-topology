/-
Series with absolutely summable coefficients of functions with bounded derivatives.
-/
import Canon.Lemmas.Analysis.SeriesWithinConvex
import Canon.Lemmas.FloerAnalysis.REG.EdgeFamily
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Series of functions with bounded derivatives

On an open set a series of smooth functions with summable bounds for all derivatives is
differentiated term by term.

## Main results

* `KnotContact.hasFTaylorSeriesUpToOn_tsum`: the derivatives of a series.
* `KnotContact.exists_norm_iteratedFDerivWithin_tsum_le`: the derivatives of the sums with
  absolutely summable coefficients.
-/

open Set Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace KnotContact

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {s : Set E}

/-- **Series are differentiated term by term** on open sets, if the derivatives of each order have
summable bounds. -/
theorem hasFTaylorSeriesUpToOn_tsum {f : ι → E → F} {v : ℕ → ι → ℝ} (hs : IsOpen s)
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) s) (hv : ∀ n, Summable (v n))
    (hb : ∀ n j, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n (f j) s x‖ ≤ v n j) :
    HasFTaylorSeriesUpToOn ∞ (fun x => ∑' j, f j x)
      (fun x n => ∑' j, iteratedFDerivWithin ℝ n (f j) s x) s := by
  have hu : UniqueDiffOn ℝ s := hs.uniqueDiffOn
  have hsum : ∀ n, ∀ x ∈ s, Summable fun j => iteratedFDerivWithin ℝ n (f j) s x :=
    fun n x hx => .of_norm_bounded (hv n) fun j => hb n j x hx
  constructor
  · intro x hx
    refine ((continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.map_tsum (f := fun j =>
      iteratedFDerivWithin ℝ 0 (f j) s x)).trans ?_
    exact tsum_congr fun _ => rfl
  · intro n _ x hx
    obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 hs x hx
    have h := hasFDerivWithinAt_tsum_of_convex (convex_ball x ε) (hv (n + 1))
      (f := fun j => iteratedFDerivWithin ℝ n (f j) s)
      (f' := fun j y => (iteratedFDerivWithin ℝ (n + 1) (f j) s y).curryLeft)
      (fun j y hy => (((hf j).ftaylorSeriesWithin hu).fderivWithin n
        (mod_cast ENat.natCast_lt_top n) y (hball hy)).mono hball)
      (fun j y hy => (ContinuousMultilinearMap.curryLeft_norm _).trans_le (hb _ j y (hball hy)))
      (fun y hy => hsum n y (hball hy)) (mem_ball_self hε)
    exact ((h.hasFDerivAt (ball_mem_nhds x hε)).hasFDerivWithinAt).congr_fderiv
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E)
        F).toContinuousLinearEquiv.map_tsum (f := fun j =>
          iteratedFDerivWithin ℝ (n + 1) (f j) s x)).symm
  · intro n _
    exact continuousOn_tsum (fun j => (hf j).continuousOn_iteratedFDerivWithin (mod_cast
      le_top) hu) (hv n) (hb n)

theorem summable_norm_lp (t : lp (fun _ : ι => ℝ) 1) : Summable fun i => ‖t i‖ := by
  simpa using (lp.memℓp t).summable (by simp)

theorem tsum_norm_lp (t : lp (fun _ : ι => ℝ) 1) : ∑' i, ‖t i‖ = ‖t‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp

/-- The sums of functions with bounded derivatives have bounded derivatives, and the bounds are the
same for all the series of a family. -/
theorem exists_forall_norm_iteratedFDerivWithin_tsum_le {κ : Type*} {μ : κ → ι → E → F}
    (h : FloerAnalysis.HasUniformDerivBounds ⊤ (fun a : κ × ι => μ a.1 a.2) s)
    (hs : IsOpen s) (k : ℕ) : ∃ C : ℝ, ∀ (c : κ) (t : lp (fun _ : ι => ℝ) 1),
      ContDiffOn ℝ ∞ (fun x => ∑' i, t i • μ c i x) s ∧
        ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (fun x => ∑' i, t i • μ c i x) s x‖ ≤ C * ‖t‖ := by
  choose C hC using fun k : ℕ => h.2 k le_top
  refine ⟨C k, fun c t => ?_⟩
  have hb (n : ℕ) (j : ι) (x : E) (hx : x ∈ s) :
      ‖iteratedFDerivWithin ℝ n (t j • μ c j) s x‖ ≤ C n * ‖t j‖ := by
    rw [iteratedFDerivWithin_const_smul_apply (((h.1 (c, j)) x hx).of_le (mod_cast le_top))
      hs.uniqueDiffOn hx, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC n (c, j) x hx) (norm_nonneg _)
  have h1 := hasFTaylorSeriesUpToOn_tsum hs (fun j => (h.1 (c, j)).const_smul (t j))
    (fun n => (summable_norm_lp t).mul_left (C n)) hb
  refine ⟨h1.contDiffOn, fun x hx => ?_⟩
  rw [← h1.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast le_top) hs.uniqueDiffOn hx,
    ← tsum_norm_lp, ← tsum_mul_left]
  exact tsum_of_norm_bounded ((summable_norm_lp t).mul_left (C k)).hasSum fun j => hb k j x hx

variable {μ : ι → E → F}

/-- The sums of functions with bounded derivatives have bounded derivatives. -/
theorem exists_norm_iteratedFDerivWithin_tsum_le (h : FloerAnalysis.HasUniformDerivBounds ⊤ μ s)
    (hs : IsOpen s) (k : ℕ) : ∃ C : ℝ, ∀ t : lp (fun _ : ι => ℝ) 1,
      ContDiffOn ℝ ∞ (fun x => ∑' i, t i • μ i x) s ∧
        ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (fun x => ∑' i, t i • μ i x) s x‖ ≤ C * ‖t‖ :=
  (exists_forall_norm_iteratedFDerivWithin_tsum_le (μ := fun _ : Unit => μ)
    (h.comp_index Prod.snd) hs k).imp fun _ hC => hC ()

end KnotContact

end
