/-
Constant paths of flat connections as solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineRigidity
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count

/-!
# Constant solutions

## Main result

* `FurtherProofs.PropertyP.IsProductPart.mem_solutionsNear`: constant paths of flat connections
  are solutions.
-/

open scoped ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : InstantonFloer.Closed.OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]} {S : SliceTerm f.isFrame q} {ρ : ℝ → ℝ}
  {P : Perturbation (I := I) e q}

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- Constant paths are bounded. -/
theorem IsProductPart.exists_norm_le_of_sliceForm_eq (h : IsProductPart G f.toFun e univ τ R j)
    (hB : ∀ i, Continuous (B i)) (h0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0)
    (hA₀B : ∀ t, sliceForm R j A₀ t = B) : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun y => ∑ i, ‖B i y‖ ^ 2)
    (continuous_finsetSum _ fun i _ => (hB i).norm.pow 2).continuousOn
  refine ⟨√K, fun i x => (PiLp.norm_apply_le (toForm A₀ x) i).trans (Real.le_sqrt_of_sq_le ?_)⟩
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  have h1 : ∀ i : Fin 3, productForm R j A₀ i.succ (τ x, y) = B i y := fun i =>
    congrFun (congrFun (hA₀B (τ x)) i) y
  rw [← hy, h.norm_toForm, Fin.sum_univ_succ, h0, norm_zero, zero_pow two_ne_zero, zero_add]
  simp only [h1]
  exact (le_abs_self _).trans (hK y (mem_univ y))

/-- **A constant path of flat connections** on which the slice term vanishes is a solution. -/
theorem IsProductPart.mem_solutionsNear (h : IsProductPart G f.toFun e univ τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hA₀ : IsConnection I q A₀)
    (h0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hB : ∀ t, sliceForm R j A₀ t = B)
    (hB0 : ∀ i k y, curvature f.isFrame B i k y = 0) (hP : P.IsProductTerm S R j ρ)
    (hS : S.toFun B = 0) : A₀ ∈ solutionsNear he P A₀ := by
  have h1 := h.energyDensity_eq_zero (he := he) ht ht' hA₀ h0 hB hB0
  refine ⟨⟨hA₀, fun i x => ?_, h1 ▸ integrable_zero _ _ _⟩, .refl A₀⟩
  have h2 : P.toFun A₀ i x = 0 := by
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    refine congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y) (w := fun k => P.toFun A₀ k x)
      fun i => ?_) i
    have h3 := hP.toFun_eq (τ x) i y hA₀
    rw [hy, hB, hS] at h3
    exact h3.trans (smul_zero _)
  have h3 := energyDensity_eq he A₀ x
  have h4 := abs_chargeDensity_le he A₀ x
  rw [h1, Pi.zero_apply] at h3 h4
  rw [abs_nonpos_iff.1 h4, mul_zero, add_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => sq_nonneg _] at h3
  rw [h2, add_zero]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h3 i (Finset.mem_univ i)))

end FurtherProofs.PropertyP
