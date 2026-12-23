/-
The tube of great circles is an immersion with a uniform constant.
-/
import Canon.Lemmas.InstantonFloer.TubeCylinder

/-!
# The tube of great circles shortens no vector too much

## Main results

* `IsCompact.eventually_norm_le`: the injective linear maps of a continuous family over a compact
  set shorten no vector by more than a constant factor.
* `SingularInstanton.exists_norm_le_fderiv_tubeCurve`: nor do the derivatives of the tube of great
  circles on the solid torus.
-/

open scoped Quaternion ContDiff
open Filter Metric

/-- The injective linear maps of a continuous family over a compact set shorten no vector by more
than a constant factor. -/
theorem IsCompact.eventually_norm_le {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ProperSpace E] {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {L : X → E →L[ℝ] E'} (hL : Continuous L)
    (hi : ∀ x ∈ K, Function.Injective (L x)) :
    ∀ᶠ s in atTop, ∀ x ∈ K, ∀ v, ‖v‖ ≤ s * ‖L x v‖ := by
  obtain ⟨c, hc, hcL⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' (a := 0)
    (f := fun z => ‖L z.1 z.2‖)
    ((hL.comp continuous_fst).clm_apply continuous_snd).norm.continuousOn fun z hz =>
      norm_pos_iff.2 fun h0 => ne_zero_of_mem_unit_sphere ⟨z.2, hz.2⟩
        (hi z.1 hz.1 (h0.trans (map_zero _).symm))
  filter_upwards [eventually_ge_atTop c⁻¹] with s hs x hx v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := hcL (x, ‖v‖⁻¹ • v) ⟨hx, by simp [norm_smul, hv0.ne']⟩
  simp only [map_smul, norm_smul, norm_inv, norm_norm] at h1
  calc ‖v‖ = c⁻¹ * (‖v‖ * c) := by field_simp
    _ ≤ c⁻¹ * ‖L x v‖ := by
      gcongr
      rwa [← le_inv_mul_iff₀ hv0]
    _ ≤ s * ‖L x v‖ := by gcongr

namespace SingularInstanton

/-- The derivatives of the tube of great circles, run through in either direction with at least the
usual speed, shorten no vector by more than a constant factor. -/
theorem exists_norm_le_fderiv_tubeCurve : ∃ s : ℝ, 2 ≤ s ∧
    ∀ (a : ℝ) (p v : ℝ × EuclideanSpace ℝ (Fin 2)), 1 ≤ |a| → ‖p.2‖ ≤ 1 → ‖v‖ ≤
      s * ‖fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve 0 (a * p.1) p.2) p v‖ := by
  set T := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve 0 p.1 p.2 with hT
  have hd : ContDiff ℝ ∞ T := contDiff_tubeCurve 0
  obtain ⟨s, hs, h2⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).eventually_norm_le
      (hd.continuous_fderiv (by simp)) fun p _ => injective_fderiv_tubeCurve 0 p).and
        (eventually_ge_atTop 2) |>.exists
  refine ⟨s, h2, fun a p v ha hp => ?_⟩
  have h1 : Function.Periodic (fun τ => fderiv ℝ T (τ, p.2)) (2 * Real.pi) := fun τ => by
    have h := fderiv_comp_add_right (𝕜 := ℝ) (x := (τ, p.2)) (f := T) (2 * Real.pi, 0)
    rw [Prod.mk_add_mk, add_zero] at h
    exact h.symm.trans (by simp [hT, tubeCurve])
  obtain ⟨τ, hτ, e⟩ := h1.exists_mem_Ico₀ (by positivity) (a * p.1)
  have h3 : fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve 0 (a * p.1) p.2) p v =
      fderiv ℝ T (a * p.1, p.2) (a * v.1, v.2) := by
    have h := (hd.differentiable (by simp) (a * p.1, p.2)).hasFDerivAt.comp p
      (((a • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt (x := p))
    exact congrArg (fun D => D v) h.fderiv
  calc ‖v‖ ≤ ‖(a * v.1, v.2)‖ := by
        rw [Prod.norm_def, Prod.norm_def, norm_mul]
        exact max_le_max_right _ (le_mul_of_one_le_left (norm_nonneg _) ha)
    _ ≤ s * ‖fderiv ℝ T (τ, p.2) (a * v.1, v.2)‖ :=
        hs (τ, p.2) ⟨Set.Ico_subset_Icc_self hτ, mem_closedBall_zero_iff.2 hp⟩ _
    _ = _ := by rw [h3, e]

end SingularInstanton
