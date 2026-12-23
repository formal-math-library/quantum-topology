/-
The orbits of a positive multiple of a field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Change of time

On a closed manifold a positive multiple of a field has the same orbits, run through with another
speed.  So it has the same limits along orbits and the same crossings with a cut.

## Main results

* `HandleCalculus.Cerf.exists_timeChange`: the change of time along an orbit;
* `HandleCalculus.Cerf.tendsto_atTop_iff_of_timeChange`: the limits are the same.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {X Y : M → EuclideanSpace ℝ (Fin 4)}
  {φ ψ : ℝ → M → M} {ρ : M → ℝ}

/-- Along each orbit a positive multiple of a field runs with another speed. -/
theorem exists_timeChange (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hρ : Continuous ρ) (hρ0 : ∀ x, 0 < ρ x) (hmul : ∀ x, Y x = ρ x • X x) (x : M) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ∀ s, ψ s x = φ (τ s) x := by
  obtain ⟨C, hC⟩ := (isCompact_range hρ).bddAbove
  have hC' : ∀ y, ρ y ≤ max C 1 := fun y => (hC (mem_range_self y)).trans (le_max_left _ _)
  have hC0 : 0 < max C 1 := lt_max_of_lt_right one_pos
  set f : ℝ → ℝ := fun t => (ρ (φ t x))⁻¹ with hfdef
  have hf : Continuous f :=
    (hρ.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))).inv₀ fun t => (hρ0 _).ne'
  set S : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, f u
  have hS : ∀ t, HasDerivAt S (f t) t := fun t => hf.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hmono : StrictMono S := strictMono_of_hasDerivAt_pos hS fun t => inv_pos.2 (hρ0 _)
  have hlow : Monotone fun t => S t - (max C 1)⁻¹ * t := by
    refine monotone_of_hasDerivAt_nonneg
      (fun t => (hS t).sub (((hasDerivAt_id t).const_mul (max C 1)⁻¹))) fun t => ?_
    show 0 ≤ (ρ (φ t x))⁻¹ - (max C 1)⁻¹ * 1
    rw [mul_one, sub_nonneg]
    exact inv_anti₀ (hρ0 _) (hC' _)
  have hS0 : S 0 = 0 := intervalIntegral.integral_same
  have hcont : Continuous S := continuous_iff_continuousAt.2 fun t => (hS t).continuousAt
  have htop : Tendsto S atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hlow ht
      simp only [hS0, mul_zero, sub_zero, id_eq] at this ⊢
      linarith) (tendsto_id.const_mul_atTop (inv_pos.2 hC0))
  have hbot : Tendsto S atBot atBot :=
    tendsto_atBot_mono' atBot (by
      filter_upwards [eventually_le_atBot 0] with t ht
      have := hlow ht
      simp only [hS0, mul_zero, sub_zero, id_eq] at this ⊢
      linarith) (tendsto_id.const_mul_atBot (inv_pos.2 hC0))
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective S hmono (hcont.surjective htop hbot)
  have he : ∀ t, e t = S t := fun _ => rfl
  refine ⟨e.symm, e.injective (by rw [e.apply_symm_apply, he, hS0]), fun s => ?_⟩
  have hd : ∀ s, HasDerivAt e.symm (ρ (φ (e.symm s) x)) s := fun s => by
    have h : HasDerivAt e (f (e.symm s)) (e.symm s) := hS _
    have hr := h.of_local_left_inverse e.symm.continuous.continuousAt
      (inv_ne_zero (hρ0 _).ne') (Eventually.of_forall fun y => e.apply_symm_apply y)
    simpa [hfdef] using hr
  refine congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (γ' := fun t => φ (e.symm t) x) (hY.of_le (by simp)) (hψ.isIntegralCurve x) (fun t => ?_) ?_) s
  · refine ((hφ.isIntegralCurve x (e.symm t)).comp t
      (hasMFDerivAt_iff_hasFDerivAt.2 (hd t).hasFDerivAt)).congr_mfderiv ?_
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ (e.symm t) x))).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ρ (φ (e.symm t) x))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (Y (φ (e.symm t) x))
    ext
    simp [hmul, smul_smul, mul_comm]
  · show ψ 0 x = φ (e.symm 0) x
    rw [show e.symm 0 = 0 from e.injective (by rw [e.apply_symm_apply, he, hS0]), hψ.map_zero,
      hφ.map_zero]

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [TopologicalSpace M] in
/-- Forward limits along an orbit do not depend on the speed. -/
theorem tendsto_atTop_iff_of_timeChange {τ : ℝ ≃o ℝ} {x : M} {l : Filter M}
    (h : ∀ s, ψ s x = φ (τ s) x) :
    Tendsto (fun t => ψ t x) atTop l ↔ Tendsto (fun t => φ t x) atTop l := by
  refine ⟨fun hl => ?_, fun hl => (hl.comp τ.tendsto_atTop).congr fun t => (h t).symm⟩
  refine (hl.comp τ.symm.tendsto_atTop).congr fun t => ?_
  simp [h]

end HandleCalculus.Cerf

end
