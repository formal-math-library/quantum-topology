/-
Derivatives of functions that decay exponentially.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Derivatives of functions that decay exponentially

A function that is small and has a bounded second derivative has a small derivative.  So all
derivatives of a family of functions decay exponentially if the functions do and the derivatives are
bounded.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_iteratedFDeriv_le_exp`: the theorem.
-/

open Set Filter
open scoped Topology ContDiff

namespace FurtherProofs.InstantonKnot

/-- The derivative at the centre of a ball is small if the function is small on the ball and the
derivative changes little. -/
theorem norm_fderiv_le_of_closedBall {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : E → W} {x : E} {r a b : ℝ} (hr : 0 < r)
    (hg : ∀ y ∈ Metric.closedBall x r, DifferentiableAt ℝ g y)
    (ha : ∀ y ∈ Metric.closedBall x r, ‖g y‖ ≤ a)
    (hb : ∀ y ∈ Metric.closedBall x r, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ b) :
    ‖fderiv ℝ g x‖ ≤ 2 * a / r + b := by
  have hx := Metric.mem_closedBall_self (x := x) hr.le
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (add_nonneg (div_nonneg (mul_nonneg zero_le_two
    ((norm_nonneg _).trans (ha x hx))) hr.le) ((norm_nonneg _).trans (hb x hx))) fun e he => ?_
  have hy : x + r • e ∈ Metric.closedBall x r := by
    simp [norm_smul, he, abs_of_pos hr]
  have h1 := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le' hg hb hx hy
  rw [add_sub_cancel_left, map_smul, norm_smul, he, mul_one, Real.norm_of_nonneg hr.le] at h1
  have h2 : r * ‖fderiv ℝ g x e‖ ≤ 2 * a + b * r := by
    calc r * ‖fderiv ℝ g x e‖ = ‖r • fderiv ℝ g x e‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ = ‖g (x + r • e) - g x - (g (x + r • e) - g x - r • fderiv ℝ g x e)‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖g (x + r • e)‖ + ‖g x‖ + b * r :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) h1)
      _ ≤ 2 * a + b * r := by linarith [ha _ hx, ha _ hy]
  rw [div_add' _ _ _ hr.ne', le_div_iff₀ hr]
  linarith

/-- **Derivatives of functions that decay exponentially**: if the functions `f i` of a family decay
exponentially with the time `τ i`, and all their derivatives are bounded, then all derivatives decay
exponentially. -/
theorem exists_norm_iteratedFDeriv_le_exp {ι E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Set E}
    (hV : IsOpen V) {l : Filter ι} {f : ι → E → W} {τ : ι → ℝ} (hτ : ∀ᶠ i in l, 0 ≤ τ i)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) V)
    (hb : ∀ K ⊆ V, IsCompact K → ∀ m : ℕ, ∃ C, ∀ᶠ i in l, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C)
    (hd : ∀ K ⊆ V, IsCompact K → ∃ C, ∃ δ > 0, ∀ᶠ i in l, ∀ x ∈ K,
      ‖f i x‖ ≤ C * Real.exp (-δ * τ i))
    {K : Set E} (hKV : K ⊆ V) (hK : IsCompact K) (m : ℕ) :
    ∃ C, ∃ δ > 0, ∀ᶠ i in l, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C * Real.exp (-δ * τ i) := by
  induction m generalizing K with
  | zero => simpa using hd K hKV hK
  | succ m ih =>
    obtain ⟨r₀, hr₀, hrV⟩ := hK.exists_cthickening_subset_open hV hKV
    obtain ⟨C, δ, hδ, hC⟩ := ih hrV hK.cthickening
    obtain ⟨M, hM⟩ := hb _ hrV hK.cthickening (m + 2)
    refine ⟨2 * C / r₀ + M * r₀, δ / 2, half_pos hδ, ?_⟩
    filter_upwards [hτ, hf, hC, hM] with i hτ hf hC hM x hx
    set q := Real.exp (-(δ / 2) * τ i) with hq
    have hq1 : q ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (half_pos hδ).le) hτ)
    have hr : 0 < r₀ * q := by positivity
    have hball : Metric.closedBall x (r₀ * q) ⊆ Metric.cthickening r₀ K :=
      (Metric.closedBall_subset_closedBall (mul_le_of_le_one_right hr₀.le hq1)).trans
        (Metric.closedBall_subset_cthickening hx r₀)
    have hdiff (j : ℕ) : ∀ y ∈ Metric.closedBall x (r₀ * q),
        DifferentiableAt ℝ (iteratedFDeriv ℝ j (f i)) y := fun y hy =>
      (hf.contDiffAt (hV.mem_nhds (hrV (hball hy)))).differentiableAt_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top j)
    have hxb := Metric.mem_closedBall_self (x := x) hr.le
    rw [← norm_fderiv_iteratedFDeriv]
    refine (norm_fderiv_le_of_closedBall (a := C * Real.exp (-δ * τ i)) (b := M * (r₀ * q)) hr
      (hdiff m) (fun y hy => hC y (hball hy)) fun y hy => ?_).trans_eq ?_
    · rw [← dist_eq_norm, fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply,
        LinearIsometryEquiv.dist_map, dist_eq_norm]
      refine ((convex_closedBall x (r₀ * q)).norm_image_sub_le_of_norm_fderiv_le (hdiff (m + 1))
        (fun z hz => norm_fderiv_iteratedFDeriv.trans_le (hM z (hball hz))) hxb hy).trans ?_
      gcongr
      · exact (norm_nonneg _).trans (hM x (hball hxb))
      · exact mem_closedBall_iff_norm.1 hy
    · rw [show -δ * τ i = -(δ / 2) * τ i + -(δ / 2) * τ i by ring, Real.exp_add, ← hq]
      have := (Real.exp_pos (-(δ / 2) * τ i)).ne'
      field_simp

end FurtherProofs.InstantonKnot
