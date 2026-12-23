/-
The time on the product of the line with a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime

/-!
# The time on the product of the line with a closed manifold

On the product of the line with a closed three-manifold, with a frame which is turned by rotations,
the function `√(1 + τ ^ 2)` of the time `τ` is an exhaustion of bounded slope.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isExhaustion`
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e univ τ R j)
include h

theorem contMDiff_time : ContMDiff I 𝓘(ℝ) ∞ τ := by
  have h1 : j.target = univ := by simp [h.target_eq]
  have h2 := h.contMDiffOn_symm
  rw [h1, contMDiffOn_univ] at h2
  exact (contMDiff_fst.comp h2).congr fun x => (h.symm_fst (mem_univ (τ x))).symm

/-- The derivatives of functions of the time along the frame. -/
theorem frameDeriv_comp_time {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × N) (k : Fin 4) :
    frameDeriv e k (fun x => φ (τ x)) (j p) = deriv φ p.1 * R p.2 0 k := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun p : ℝ × N => φ p.1) p :=
    (hφ.contMDiff.comp contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have h0 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => φ (τ x)) (j p) :=
    (hφ.contMDiff.comp h.contMDiff_time).mdifferentiableAt (by simp)
  rw [← h.frameDeriv_comp (mem_univ p.1) h0]
  simp only [h.height _ (mem_univ _)]
  have h2 : frameDeriv (turnedFrame f R) k (fun p => φ p.1) p =
      ∑ i, R p.2 i k * frameDeriv (cylinderFrame f) i (fun p => φ p.1) p := by
    unfold frameDeriv turnedFrame
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [h2, Fin.sum_univ_succ, frameDeriv_cylinderFrame_zero h1, mul_comm, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [frameDeriv_cylinderFrame_succ h1]
  exact mul_eq_zero_of_right _ (frameDeriv_fun_const f i (φ p.1) p.2)

/-- **The time gives an exhaustion of bounded slope.** -/
theorem isExhaustion [CompactSpace N] : IsExhaustion e fun x => √(1 + τ x ^ 2) := by
  have h1 : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have h2 : ContDiff ℝ ∞ fun t : ℝ => √(1 + t ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => (h1 t).ne'
  refine ⟨h2.contMDiff.comp h.contMDiff_time, fun r => ?_, 1, fun x k => ?_⟩
  · have h3 : IsCompact (j '' (Icc (-r) r ×ˢ (univ : Set N))) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (j.continuousOn.mono fun p _ => h.mem_source (mem_univ _))
    refine h3.of_isClosed_subset (isClosed_le (h2.contMDiff.comp h.contMDiff_time).continuous
      continuous_const) fun x hx => ?_
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    refine ⟨(τ x, y), ⟨abs_le.1 ((Real.abs_le_sqrt ?_).trans hx), mem_univ _⟩, hy⟩
    linarith
  · obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    have h3 := entry_norm_bound_of_unitary
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 k
    rw [← hy, h.frameDeriv_comp_time h2, abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) h3
    have h4 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (2 * τ x / (2 * √(1 + τ x ^ 2))) (τ x) := by
      simpa using ((hasDerivAt_pow 2 (τ x)).const_add 1).sqrt (h1 _).ne'
    rw [h4.deriv, mul_div_mul_left _ _ two_ne_zero, abs_div, abs_of_pos (Real.sqrt_pos.2 (h1 _))]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

end IsProductPart

end FurtherProofs.PropertyP
