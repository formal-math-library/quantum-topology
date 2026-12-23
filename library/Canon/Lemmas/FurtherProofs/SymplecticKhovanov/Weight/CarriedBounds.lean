/-
Constants of the structures that a flow carries along.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CarriedFamily

/-!
# Bounds of structures carried by a flow

A flow that preserves the Kähler form is the restriction of a smooth map of the space around.  On a
bounded set the structures that it carries along in the time one have the constants of the given
ones, up to one factor.

## Main result

* `SeidelSmith.IsSymplecticFlow.exists_norm_carriedFamily_le`: the factor.
-/

open Set Metric EmbeddedKahler HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith.IsSymplecticFlow

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E} {F : ℝ → M → M}
  (hF : IsSymplecticFlow (d := d) ι F)
  (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) {Φ : ℝ × E → E} (hΦ : ContDiff ℝ ∞ Φ)
  (hFΦ : ∀ t x, ι (F t x) = Φ (t, ι x))
include hF hι hΦ hFΦ

/-- The derivative of the flow, seen in the space around. -/
theorem derivAt_flowDeriv (t : ℝ) (x : M) (v : Fin d → ℂ) :
    derivAt ι (F t x) (flowDeriv F t x v) = fderiv ℝ Φ (t, ι x) (0, derivAt ι x v) := by
  have h1 := ((hι (F t x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    ((hF.contMDiff_apply t x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((hΦ.differentiable (by simp) (t, ι x)).hasFDerivAt.comp (ι x)
    (hasFDerivAt_prodMk_right t (ι x))).hasMFDerivAt.comp x
      ((hι x).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show ι ∘ F t = (Φ ∘ fun p => (t, p)) ∘ ι from funext (hFΦ t)] at h1
  exact ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_unique h1 h2) v

/-- **Structures carried by the flow** have uniform constants on bounded sets. -/
theorem exists_norm_carriedFamily_le [FiniteDimensional ℂ E] (R : ℝ) :
    ∃ A ≥ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {c s : ℝ}, 0 ≤ c →
      (∀ (x : M) (v : Fin d → ℂ), ‖derivAt ι x (K s x v)‖ ≤ c * ‖derivAt ι x v‖ ∧
        ‖derivAt ι x v‖ ^ 2 ≤ c * symplecticForm (derivAt ι x v) (derivAt ι x (K s x v))) →
      ∀ x, ‖ι x‖ ≤ R → ∀ v : Fin d → ℂ,
        ‖derivAt ι x (carriedFamily F (fun _ => t) (fun _ => K) 0 s x v)‖ ≤
          A * c * ‖derivAt ι x v‖ ∧
        ‖derivAt ι x v‖ ^ 2 ≤ A * c * symplecticForm (derivAt ι x v)
          (derivAt ι x (carriedFamily F (fun _ => t) (fun _ => K) 0 s x v)) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hS := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : E) R)
  have hg : Continuous fun q : ℝ × E => (-q.1, Φ q) := by
    have := hΦ.continuous
    fun_prop
  obtain ⟨L, hL⟩ := (hS.union (hS.image hg)).exists_bound_of_continuousOn
    (hΦ.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 (L ^ 2), le_max_left _ _, fun t ht K c s hc hK x hx v => ?_⟩
  set y := F (-t) x
  let w : Fin d → ℂ := flowDeriv F (-t) x v
  have hx' : (-t, ι x) ∈ Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : E) R :=
    ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, mem_closedBall_zero_iff.2 hx⟩
  have hL1 := hL _ (.inl hx')
  have hL2 := hL (t, ι y) (.inr ⟨_, hx', Prod.ext (neg_neg t) (hFΦ (-t) x).symm⟩)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL1
  have b1 : ‖derivAt ι y w‖ ≤ L * ‖derivAt ι x v‖ := by
    rw [hF.derivAt_flowDeriv hι hΦ hFΦ]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hL1 _).trans_eq ?_
    simp [Prod.norm_def]
  have b2 (u : Fin d → ℂ) : ‖derivAt ι x (flowDeriv F t y u)‖ ≤ L * ‖derivAt ι y u‖ := by
    have h := hF.derivAt_flowDeriv hι hΦ hFΦ t y u
    rw [hF.apply_neg] at h
    rw [h]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hL2 _).trans_eq ?_
    simp [Prod.norm_def]
  have hv : flowDeriv F t y w = v := ContinuousLinearMap.ext_iff.1 (hF.flowDeriv_mul t x) v
  obtain ⟨h1, h2⟩ := hK y w
  have h3 : symplecticForm (derivAt ι x v) (derivAt ι x (flowDeriv F t y (K s y w))) =
      symplecticForm (derivAt ι y w) (derivAt ι y (K s y w)) := by
    have h := hF.inducedForm_eq t y w (K s y w)
    rw [hF.apply_neg, hv] at h
    exact h
  constructor
  · calc _ ≤ L * (c * (L * ‖derivAt ι x v‖)) := (b2 _).trans (by gcongr; exact h1.trans (by gcongr))
      _ = L ^ 2 * c * ‖derivAt ι x v‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have h4 := b2 w
    rw [hv] at h4
    calc _ ≤ (L * ‖derivAt ι y w‖) ^ 2 := by gcongr
      _ ≤ L ^ 2 * (c * symplecticForm (derivAt ι y w) (derivAt ι y (K s y w))) := by
        rw [mul_pow]
        gcongr
      _ ≤ max 1 (L ^ 2) * (c * symplecticForm (derivAt ι y w) (derivAt ι y (K s y w))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) ((sq_nonneg _).trans h2)
      _ = _ := by rw [← h3, mul_assoc]; rfl

end SeidelSmith.IsSymplecticFlow
