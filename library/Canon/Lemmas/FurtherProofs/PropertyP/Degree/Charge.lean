/-
The charge of a connection on a manifold with translations and rotations as a number of zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.FlatLimits
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Sweep
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CoverVolume

/-!
# The charge and the moved sums of transports

Let a connection have flat limits, for which a sum of transports does not vanish on the fibre over
one.  Then its charge is the number of the translates of the connection, with points of this fibre,
for which the sum vanishes.  These are zeros of the moved sum of transports on a covering with two
sheets.

## Main result

* `FurtherProofs.PropertyP.IsPlaneMotion.two_mul_charge`: the charge as a number of zeros.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]} {x₀ : M}
  {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}

/-- A connection which is flat near the ends has finite energy. -/
theorem IsConnection.integrable_energyDensity [IsManifold I ∞ M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SigmaCompactSpace M] [T2Space M] {he : IsLocalFrameOn I E ∞ e univ} (hA : IsConnection I q A)
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0) :
    Integrable (energyDensity he A) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨K, hK, hK0⟩ := mem_cocompact.1 hflat
  refine hA.continuous_energyDensity.integrable_of_hasCompactSupport (.intro hK fun x hx => ?_)
  have h1 : ∀ i j, curvature he A i j x = 0 := hK0 hx
  simp [energyDensity, h1]

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)
include h

/-- The covering has two sheets. -/
theorem ncard_preimage_proj (x : M) : (h.rootData.proj ⁻¹' {x}).ncard = 2 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ρ x) two_pos
  let p : h.rootData.Cover := ⟨(x, fun _ => c), fun _ => hc⟩
  have h1 : h.rootData.proj ⁻¹' {x} = range fun g : Unit → ℤˣ => g • p := by
    ext p'
    exact (eq_comm (a := h.rootData.proj p')).trans (RootData.proj_eq_iff (p := p) (p' := p'))
  rw [h1, ← image_univ, ncard_image_of_injective _ fun g g' hg => ?_, ncard_univ]
  · simp
  · have h2 : (g'⁻¹ * g) • p = p := by
      rw [mul_smul, show g • p = g' • p from hg, ← mul_smul, inv_mul_cancel, one_smul]
    exact (inv_mul_eq_one.1 (RootData.eq_one_of_smul_eq h2)).symm

/-- The time and the height. -/
theorem re_height (p : h.rootData.Cover) :
    (h.height p).re = Real.log ‖ρ (h.rootData.proj p)‖ / (2 * Real.pi) := by
  have h1 : h.rootData.root () p ^ 2 = ρ (h.rootData.proj p) := RootData.root_sq () p
  rw [height, Complex.div_ofReal_re, Complex.log_re, ← h1, norm_pow, Real.log_pow]
  have := Real.pi_pos
  field_simp
  simp

variable [IsManifold I ∞ M] [I.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

/-- **The charge as a number of zeros** of the moved sum of transports. -/
theorem two_mul_charge (he : IsLocalFrameOn I E ∞ e univ) (hw : IsTransportWeight γ w)
    (ht : IsTwist e q) {B : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hE : Integrable (energyDensity he B) (frameVolume e))
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0)
    (hlim : ∀ i, Tendsto (fun x => B i x - A i x) (cocompact M) (𝓝 0))
    (h2 : ∀ i, MemLp (fun x => B i x - A i x) 2 (frameVolume e))
    (h4 : ∀ i, MemLp (fun x => B i x - A i x) 4 (frameVolume e))
    (hne : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ w (fun i x => A i (μ t x)) y ≠ 0)
    (hr : ∀ p, IsRegularAt I (fun p => movedSum q γ w μ B (h.height p) (h.rootData.proj p)) p) :
    2 * charge he B =
      -∑ᶠ p ∈ {p | movedSum q γ w μ B (h.height p) (h.rootData.proj p) = 0},
        (SignType.sign (quaternionBasis.det fun l => frameDeriv (h.rootData.liftFrame e) l
          (fun p => movedSum q γ w μ B (h.height p) (h.rootData.proj p)) p) : ℝ) := by
  borelize h.rootData.Cover
  set e' := h.rootData.liftFrame e
  have he' : IsLocalFrameOn I E ∞ e' univ := h.rootData.isLocalFrameOn_liftFrame he
  have hπ := RootData.isLocalDiffeomorph_proj (a := h.rootData) I ∞
  have hf : ∀ p i, mfderiv I I h.rootData.proj p (e' i p) = e i (h.rootData.proj p) := fun p i =>
    RootData.mfderiv_proj_liftFrame i p
  have hc := h.ncard_preimage_proj
  have hcurv : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → ∀ i j p,
      curvature he' (fun i p => A i (h.rootData.proj p)) i j p =
        curvature he A i j (h.rootData.proj p) := fun hA i j p =>
    curvature_eq_of_mfderiv he he' hπ.contMDiff hf
      (fun i => (hA i).1.mdifferentiable (by simp) _) i j
  have hmap := map_frameVolume_eq_nsmul hπ hf two_pos hc
  have hm : Measurable h.rootData.proj := hπ.contMDiff.continuous.measurable
  have hcharge : charge he' (fun i p => B i (h.rootData.proj p)) = 2 * charge he B := by
    have h1 := integral_comp_covering hπ hf two_pos hc
      (continuous_chargeDensity he fun i => (hB i).1).aestronglyMeasurable
    simp only [charge, chargeDensity, hcurv hB] at h1 ⊢
    rw [h1]
    simp only [smul_eq_mul]
    push_cast
    ring
  have hLp : ∀ (p : ℝ≥0∞) (f : M → ℍ[ℝ]), MemLp f p (frameVolume e) →
      MemLp (fun x => f (h.rootData.proj x)) p (frameVolume e') := fun p f hf => by
    refine MemLp.comp_of_map (g := f) ?_ hm.aemeasurable
    rw [hmap]
    exact hf.smul_measure (by simp)
  -- far out
  obtain ⟨K, hK, hK0, hKγ⟩ := h.exists_isCompact_paths hw
  obtain ⟨R₁, hR₁⟩ := h.exists_forall_move (hK.union h.isCompact_place) hflat
  obtain ⟨R₂, hR₂⟩ := h.exists_norm_transportSum_sub_lt hw ht hA he hB hlim hflat hne
  let τ : M → ℝ := fun x => √(1 + Real.log ‖ρ x‖ ^ 2)
  have hτ : IsExhaustion e τ := h.isExhaustion he
  have hfar : ∀ p, 1 + 2 * Real.pi * max |R₁| |R₂| < τ (h.rootData.proj p) →
      R₁ < |(h.height p).re| ∧ R₂ < |(h.height p).re| := fun p hp => by
    have h1 : τ (h.rootData.proj p) ≤ 1 + |Real.log ‖ρ (h.rootData.proj p)‖| :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        nlinarith [sq_abs (Real.log ‖ρ (h.rootData.proj p)‖),
          abs_nonneg (Real.log ‖ρ (h.rootData.proj p)‖)]⟩
    have h3 : max |R₁| |R₂| < |(h.height p).re| := by
      rw [h.re_height, abs_div, abs_of_pos Real.two_pi_pos, lt_div_iff₀ Real.two_pi_pos]
      linarith
    exact ⟨((le_abs_self _).trans (le_max_left _ _)).trans_lt h3,
      ((le_abs_self _).trans (le_max_right _ _)).trans_lt h3⟩
  have hτ' : IsExhaustion e' fun p => τ (h.rootData.proj p) := by
    obtain ⟨C, hC⟩ := hτ.exists_bound
    refine ⟨hτ.contMDiff.comp hπ.contMDiff, fun R =>
      RootData.isCompact_preimage_proj (hτ.isCompact_le R), C, fun p i => ?_⟩
    rw [frameDeriv_comp_proj (hτ.contMDiff.mdifferentiable (by simp) _)]
    exact hC _ i
  rw [← hcharge]
  refine charge_eq_neg_finsum_of_defect he' hτ' (B := h.baseForm A he x₀)
    (C := fun i p => A i (h.rootData.proj p)) (T := 1 + 2 * Real.pi * max |R₁| |R₂|)
    (w := fun p => movedSum q γ w μ A (h.height p) (h.rootData.proj p))
    (fun i => (hB i).1.comp hπ.contMDiff) (fun i p => (hB i).2.1 _) ?_
    (h.contMDiff_baseForm he x₀ fun i => (hA i).1)
    (fun i p => re_formPullback (fun i => (hA i).2.1) _)
    (h.chargeDensity_baseForm he x₀ fun i => (hA i).1) (fun i => (hA i).1.comp hπ.contMDiff)
    (fun i p => (hA i).2.1 _) (fun p hp i j => ⟨?_, ?_⟩) (h.contMDiff_movedSum_height hw hA)
    (fun p hp => ?_) (h.contMDiff_movedSum_height hw hB) (fun p hp => ?_) hr
    (fun i => (hLp 2 _ (h2 i)).restrict _) fun i => (hLp 4 _ (h4 i)).restrict _
  · have h1 : energyDensity he' (fun i p => B i (h.rootData.proj p)) =
        energyDensity he B ∘ h.rootData.proj := funext fun p => by
      simp only [energyDensity, hcurv hB, Function.comp_apply]
    rw [h1]
    refine Integrable.comp_aemeasurable ?_ hm.aemeasurable
    rw [hmap]
    exact hE.smul_measure (by simp)
  · exact h.curvature_baseForm_eq_zero he x₀ (fun i => (hA i).1)
      (fun i j => hR₁ _ (hfar p hp).1 x₀ (.inl hK0) i j) i j
  · have h1 := hR₁ _ (hfar p hp).1 _ (.inr (h.place_height p)) i j
    rw [h.move_neg] at h1
    exact (hcurv hA i j p).trans h1
  · refine ⟨fun i => inner ℝ Complex.I (v i (h.rootData.proj p)), fun h0 => ?_,
      h.sum_inner_smul_defect hw hA ht he (fun k hk s hs => hR₁ _ (hfar p hp).1 _ (.inl
        (hKγ _ (h.place_height p) k (subset_tsupport _ hk) s hs))) Complex.I, ?_⟩
    · have h1 := h.sum_inner_placeRate Complex.I (h.rootData.proj p)
      have h2 : ∀ i, inner ℝ Complex.I (v i (h.rootData.proj p)) = 0 := congrFun h0
      simp only [h2, zero_smul, Finset.sum_const_zero] at h1
      exact Complex.I_ne_zero h1.symm
    · have h1 := (h.hasVelocityAt Complex.I (h.rootData.proj p)).deriv_comp
        (hτ.contMDiff.mdifferentiable (by simp) _)
      have h2 : (fun r : ℝ => τ (μ (r * Complex.I) (h.rootData.proj p))) =
          fun _ => τ (h.rootData.proj p) := funext fun r => by simp [τ, h.log_norm_place]
      rw [h2, deriv_const, Complex.ofReal_zero, zero_mul, h.zero] at h1
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1.symm
      rw [frameDeriv_comp_proj (hτ.contMDiff.mdifferentiable (by simp) _), smul_eq_mul]
  · exact hR₂ _ (hfar p hp).2 _ (h.place_height p)

end IsPlaneMotion

end FurtherProofs.PropertyP
