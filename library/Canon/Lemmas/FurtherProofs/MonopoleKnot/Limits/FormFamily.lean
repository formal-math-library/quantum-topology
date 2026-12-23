/-
Sequences of moving one-forms as tame families of perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.CovariantNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.PathDerivative

/-!
# Sequences of one-forms that move

One-forms that depend on the time, vanish for all early and late times and tend to zero with all
derivatives are a tame family of perturbations, as they do not depend on the pair.

## Main results

* `FurtherProofs.MonopoleKnot.isTameFamily_form_of_tendsToPath`: the family is tame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Module Filter MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {θ : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2)
  {S : ℝ} (hθS : ∀ n t, S ≤ |t| → θ n t = 0)
  (hθ0 : TendsToPath e univ (fun n t => (θ n t, 0)) 0)
include hθ hθS hθ0

include he in
/-- The forms and their first derivatives are bounded. -/
private theorem exists_norm_slabField_le : ∃ B : ℝ, ∀ n p,
    ‖slabField 0 (fun t => (θ n t, 0)) p‖ ≤ B ∧
      ∀ k, ‖frameDeriv (cylinderFrame e) k (slabField 0 fun t => (θ n t, 0)) p‖ ≤ B := by
  have hc := isLocalFrameOn_cylinderFrame he
  let F (n : ℕ) : ℝ × Y → PairSpace := slabField 0 fun t => (θ n t, 0)
  have hF (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (F n) :=
    contMDiff_slabField contMDiff_const ⟨hθ n, contMDiff_const⟩
  have hK : IsCompact (Icc (-S) S ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := exists_supSize_le hc hK (L := Icc (-S - 1) (S + 1) ×ˢ univ) (by
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact prod_mono_left (Icc_subset_Ioo (by linarith) (by linarith))) 1 PairSpace
  have h0 : slabField 0 (0 : ℝ → MonopoleFloer.Field Y) = 0 := funext fun p =>
    WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [slabField]) rfl)
  have h1 : Tendsto (fun n => supSize (cylinderFrame e) (Icc (-S) S ×ˢ univ) 1 (F n)) atTop
      (𝓝 0) := by
    refine tendsto_zero_of_le_mul (ENNReal.coe_ne_top (r := C))
      (hθ0 (-S - 1) trivial (S + 1) trivial (1 + finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3))))
        (.of_forall fun n => ?_)
    rw [h0, sub_zero]
    exact hC _ (hF n)
  obtain ⟨B, hB⟩ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).bddAbove_range
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg.trans (hB ⟨0, rfl⟩)
  refine ⟨B, fun n p => ?_⟩
  by_cases hp : |p.1| ≤ S
  · have hpK : p ∈ Icc (-S) S ×ˢ (univ : Set Y) := ⟨abs_le.1 hp, trivial⟩
    have h2 {x : PairSpace}
        (hx : ‖x‖ₑ ≤ supSize (cylinderFrame e) (Icc (-S) S ×ˢ univ) 1 (F n)) : ‖x‖ ≤ B := by
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal (supSize_lt_top hc hK (hF n)).ne] at hx
      exact (ENNReal.ofReal_le_ofReal_iff hB0).1 (hx.trans (ENNReal.ofReal_le_ofReal (hB ⟨n, rfl⟩)))
    exact ⟨h2 (enorm_le_supSize hpK), fun k =>
      h2 ((enorm_le_supSize (k := 0) hpK).trans (supSize_frameDeriv_le k))⟩
  · have h2 : F n =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(continuous_fst.abs.isOpen_preimage _ isOpen_Ioi).mem_nhds (not_le.1 hp)]
        with q hq
      have h3 : F n q = slabField 0 (0 : ℝ → MonopoleFloer.Field Y) q := by
        simp [F, slabField, hθS n q.1 (le_of_lt hq)]
      rw [h3, h0]
      rfl
    refine ⟨(congrArg norm h2.self_of_nhds).trans_le (norm_zero.trans_le hB0), fun k => ?_⟩
    have h3 : frameDeriv (cylinderFrame e) k (F n) p = 0 := by
      rw [frameDeriv, h2.mfderiv_eq]
      exact frameDeriv_fun_const (cylinderFrame e) k (0 : PairSpace) p
    exact (congrArg norm h3).trans_le (norm_zero.trans_le hB0)

/-- **Sequences of one-forms that move** and tend to zero are tame families. -/
theorem isTameFamily_form_of_tendsToPath : IsTameFamily he u ⊤ fun n t _ => (θ n t, 0) := by
  have hs (n : ℕ) : IsSmoothFamily (Y := Y) fun t => (θ n t, 0) := ⟨hθ n, contMDiff_const⟩
  have h0 : IsSmoothFamily (0 : ℝ → MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨B, hB⟩ := exists_norm_slabField_le (he := he) hθ hθS hθ0
  have hB2 {x : PairSpace} (hx : ‖x‖ ≤ B) : ‖x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  refine ⟨fun n _ _ => hs n, fun n t g _ x _ => ?_,
    ⟨√(∫ _, B ^ 2 ∂frameVolume e), fun n t x _ => ?_⟩, fun R =>
      ⟨cylinderIntegral e fun _ => 5 * B ^ 2, fun n s c z _ hz _ => ?_⟩,
    fun j s l z _ _ hl _ _ => TendsToPath.tendsto_pathNormNat_sub he (fun n => hs (l n)) h0
      ((hθ0.comp hl).mono (subset_univ _)) j⟩
  · exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  · refine (Real.le_sqrt_of_sq_le ((fieldNorm_zero_sq _).trans_le (integral_mono
      (integrable_frameVolume he ?_) (integrable_frameVolume he continuous_const)
        fun y => ?_))).trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by simp))
    · have := (hθ n).continuous
      fun_prop
    · refine le_trans (le_of_eq ?_) (hB2 (hB n (t, y)).1)
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      simp [slabField, Fin.sum_univ_succ]
  · have hv := isSmoothFamily_shift (hs n) s
    refine (covariantNormSq_eq (c := c) (a := fun t => (z t).1) hv
      (A := fun p => (slabField c z p).fst) (fun _ _ => rfl) fun _ _ _ => rfl).trans_le ?_
    have h1 (p : ℝ × Y) (k : Fin 4) : frameDeriv (cylinderFrame e) k
        (slabField 0 fun t => (θ n (t + s), 0)) p + slabTwist he u (slabField c z p).fst p.2
          (slabField 0 (fun t => (θ n (t + s), 0)) p) k =
        frameDeriv (cylinderFrame e) k (slabField 0 fun t => (θ n t, 0)) (p.1 + s, p.2) := by
      rw [← frameDeriv_comp_add s (contMDiff_slabField contMDiff_const (hs n))]
      refine (congrArg (_ + ·) (?_ : _ = (0 : PairSpace))).trans (add_zero _)
      simp [slabTwist, slabField]
    simp only [h1]
    have h2 : Continuous fun p : ℝ × Y => (p.1 + s, p.2) := by fun_prop
    have h3 := contMDiff_slabField (c := 0) contMDiff_const (hs n)
    refine cylinderIntegral_mono he (((contMDiff_slabField contMDiff_const hv).continuous.norm.pow
      2).add (continuous_finsetSum _ fun k _ => ((contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame he) k)
          h3).continuous.comp h2).norm.pow 2)) continuous_const fun p => ?_
    refine (add_le_add (hB2 (hB n (p.1 + s, p.2)).1) (Finset.sum_le_sum fun k _ =>
      hB2 ((hB n (p.1 + s, p.2)).2 k))).trans_eq ?_
    simp
    ring

end FurtherProofs.MonopoleKnot
