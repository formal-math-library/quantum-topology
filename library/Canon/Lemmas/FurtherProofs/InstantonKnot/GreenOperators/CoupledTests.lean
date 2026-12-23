/-
Coupled operators over a line on test functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Cores
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines

/-!
# Coupled operators on test functions

Two operators `1 + b R` over a line are coupled by bounded operators between their spaces of paths.
The coupled operator is known on pairs of test functions.  The second operator may have a further
unknown, which belongs to a clock.  The sign of this unknown is known for the solution that the
coupling asks for, if the coupled equations with the clock are bounded below.

## Main definition

* `FurtherProofs.InstantonKnot.crossMap N M`: the operator `(f, g) ↦ (M g, N f)`.

## Main results

* `FurtherProofs.InstantonKnot.IsKnownOn.coupled`: **coupled operators** on test functions.
* `FurtherProofs.InstantonKnot.IsKnownOn.clock_pos`: the sign of the clock.
-/

open Filter MeasureTheory Set
open scoped Topology
open AffineMap (lineMap lineMap_apply_module')

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ ι κ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {R₁ T₁ A₁ : PathOperator H₁}
  {R₂ T₂ A₂ : PathOperator H₂} {x ℓ : ι → SquarePaths H₁} {y m : κ → SquarePaths H₂}

/-- The operator `(f, g) ↦ (M g, N f)` on pairs of paths. -/
def crossMap (N : SquarePaths H₁ →L[ℝ] SquarePaths H₂) (M : SquarePaths H₂ →L[ℝ] SquarePaths H₁) :
    PathOperator (WithLp 2 (H₁ × H₂)) :=
  (lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L
    ((M ∘L .snd ℝ _ _).prod (N ∘L .fst ℝ _ _)) ∘L (lpProd H₁ H₂ volume).toContinuousLinearMap

variable {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {M M' : SquarePaths H₂ →L[ℝ] SquarePaths H₁}

theorem crossMap_apply (f : SquarePaths H₁ × SquarePaths H₂) :
    crossMap N M ((lpProd H₁ H₂ volume).symm f) = (lpProd H₁ H₂ volume).symm (M f.2, N f.1) := by
  simp [crossMap]

/-- Couplings on a segment. -/
theorem lineMap_crossMap (T R : PathOperator (WithLp 2 (H₁ × H₂))) (z : ℝ) :
    lineMap (T + crossMap N M ∘L R) (T + crossMap N' M' ∘L R) z =
      T + crossMap (lineMap N N' z) (lineMap M M' z) ∘L R := by
  refine ContinuousLinearMap.ext fun f => (lpProd H₁ H₂ volume).injective (Prod.ext ?_ ?_) <;>
    simp only [lineMap_apply_module', crossMap, add_apply, sub_apply, smul_apply, map_add, map_sub,
      map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub] <;> module

/-- **Coupled operators** on test functions. -/
theorem IsKnownOn.coupled (h₁ : IsKnownOn R₁ T₁ 0 x ℓ) (h₂ : IsKnownOn R₂ T₂ 0 y m)
    (N : SquarePaths H₁ →L[ℝ] SquarePaths H₂) (M : SquarePaths H₂ →L[ℝ] SquarePaths H₁) :
    IsKnownOn (greenSum R₁ R₂) (greenSum T₁ T₂ + crossMap N M ∘L greenSum R₁ R₂) 0
      (fun i : ι × κ => (lpProd H₁ H₂ volume).symm (x i.1, y i.2))
      fun i => (lpProd H₁ H₂ volume).symm (ℓ i.1 + M (y i.2), m i.2 + N (x i.1)) := by
  have h3 := (h₁.sum h₂ le_rfl).add_comp (crossMap N M)
  simp only [crossMap_apply, ← map_add, Prod.mk_add_mk] at h3
  exact h3

/-- The norms of pairs of paths. -/
private theorem norm_lpProd_symm_le (f : SquarePaths H₁ × SquarePaths H₂) :
    ‖(lpProd H₁ H₂ volume).symm f‖ ≤ ‖f.1‖ + ‖f.2‖ ∧
      ‖f.1‖ + ‖f.2‖ ≤ 2 * ‖(lpProd H₁ H₂ volume).symm f‖ := by
  have h1 := norm_sq_lpProd_symm f
  have h2 := norm_nonneg f.1
  have h3 := norm_nonneg f.2
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (‖f.1‖ - ‖f.2‖)]) (by positivity) |>.2⟩

/-- **Coupled operators are bounded below** if they are so on test functions. -/
theorem IsKnownOn.isBelow_coupled (h₁ : IsKnownOn R₁ T₁ 0 x ℓ) (h₂ : IsKnownOn R₂ T₂ 0 y m)
    (hT₁ : T₁ = .id ℝ _ + A₁ ∘L R₁) (hT₂ : T₂ = .id ℝ _ + A₂ ∘L R₂) {c : ℝ} (hc : 0 < c)
    (h : ∀ i k, c * (‖x i‖ + ‖y k‖) ≤ ‖ℓ i + M (y k)‖ + ‖m k + N (x i)‖) :
    IsBelow (greenSum T₁ T₂ + crossMap N M ∘L greenSum R₁ R₂) := by
  refine (h₁.coupled h₂ N M).isBelow (A := greenSum A₁ A₂ + crossMap N M) ?_ (c := c / 2)
    (fun i => ?_) (half_pos hc)
  · refine ContinuousLinearMap.ext fun f => (lpProd H₁ H₂ volume).injective (Prod.ext ?_ ?_) <;>
      simp only [hT₁, hT₂, lpProd_greenSum, add_apply, map_add, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd, ContinuousLinearMap.id_apply,
        Prod.fst_add, Prod.snd_add] <;> abel
  · have h3 := norm_lpProd_symm_le (x i.1, y i.2)
    have h4 := norm_lpProd_symm_le (ℓ i.1 + M (y i.2), m i.2 + N (x i.1))
    have h5 := mul_le_mul_of_nonneg_left h3.1 hc.le
    linarith [h i.1 i.2]

/-- **The sign of the clock.**  The coupled equations may have a further unknown `r` with the column
`q`.  They are bounded below for all small couplings if `r` has the sign of the clock `θ`.  Then the
solution with `r` that the coupling asks for has `r > 0`. -/
theorem IsKnownOn.clock_pos (h₁ : IsKnownOn R₁ T₁ 0 x ℓ) (h₂ : IsKnownOn R₂ T₂ 0 y m)
    {θ : SquarePaths H₁ →L[ℝ] ℝ} {q : SquarePaths H₂} {C : ℝ}
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ i k (r : ℝ), 0 ≤ r * θ (x i) → s * (‖x i‖ + ‖y k‖) ≤
      C * (‖ℓ i + s • M (y k)‖ + ‖m k + s • N (x i) + r • q‖)) {e : SquarePaths H₁}
    {f : SquarePaths H₂} {r : ℝ} (he : T₁ e = 0) (hθ : 0 < θ (R₁ e))
    (hf : T₂ f + r • q = N (R₁ e)) : 0 < r := by
  obtain ⟨u, hu, h3⟩ := h₁
  obtain ⟨v, hv, h4⟩ := h₂
  have h5 (i : ι) : T₁ (u i) = ℓ i := by simpa [sub_eq_zero] using (h3 i).2
  have h6 (k : κ) : T₂ (v k) = m k := by simpa [sub_eq_zero] using (h4 k).2
  by_contra! hr
  -- the inequality for all unknowns
  have h7 (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (g : SquarePaths H₂) : s * (‖R₁ e‖ + ‖R₂ g‖) ≤
      C * (‖T₁ e + s • M (R₂ g)‖ + ‖T₂ g + s • N (R₁ e) + (-(s * r)) • q‖) := by
    refine hv.induction_on (p := fun g => s * (‖R₁ e‖ + ‖R₂ g‖) ≤
      C * (‖T₁ e + s • M (R₂ g)‖ + ‖T₂ g + s • N (R₁ e) + (-(s * r)) • q‖)) g
      (isClosed_le (by fun_prop) (by fun_prop)) fun k => ?_
    have h8 : IsOpen {g | 0 < θ (R₁ g)} := isOpen_lt continuous_const (by fun_prop)
    have h9 : IsClosed {g | s * (‖R₁ g‖ + ‖R₂ (v k)‖) ≤
        C * (‖T₁ g + s • M (R₂ (v k))‖ + ‖T₂ (v k) + s • N (R₁ g) + (-(s * r)) • q‖)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine h9.closure_subset_iff.2 ?_ (hu.open_subset_closure_inter h8 hθ)
    rintro _ ⟨hi, i, rfl⟩
    rw [mem_ofPred_eq, (h3 i).1, (h4 k).1, h5, h6]
    refine h s hs i k _ (mul_nonneg (by nlinarith [hs.1]) ?_)
    rw [← (h3 i).1]
    exact hi.le
  have h8 (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : ‖R₁ e‖ ≤ s * (C * ‖M (R₂ f)‖) := by
    have h9 := h7 s hs (-(s • f))
    have h10 : T₂ (-(s • f)) + s • N (R₁ e) + (-(s * r)) • q = 0 := by
      rw [← hf, map_neg, map_smul]
      module
    rw [h10, he, zero_add, norm_zero, add_zero, map_neg, map_smul, map_neg, map_smul, smul_neg,
      norm_neg, norm_neg, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hs.1.le] at h9
    refine le_of_mul_le_mul_left ?_ hs.1
    nlinarith [norm_nonneg (R₂ f), hs.1, mul_nonneg (sq_nonneg s) (norm_nonneg (R₂ f))]
  have h9 : ‖R₁ e‖ ≤ 0 := by
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun s => s * (C * ‖M (R₂ f)‖)) ?_ ?_
    · have h9 : Continuous fun s => s * (C * ‖M (R₂ f)‖) := by fun_prop
      exact (h9.tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs using h8 s hs
  rw [norm_le_zero_iff.1 h9, map_zero] at hθ
  exact hθ.false

end FurtherProofs.InstantonKnot
