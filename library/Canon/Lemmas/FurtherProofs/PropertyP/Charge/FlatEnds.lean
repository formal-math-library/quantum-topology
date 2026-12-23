/-
The charge of a connection with flat limits as a number of zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Zeros
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.GaugeGerm
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary

/-!
# The charge of a connection with flat ends

Let a function to the quaternions without zeros near the ends bring a connection there to a flat
connection `B + a`, where `B` is flat on the ends and has charge zero.  If `a` vanishes on a vector
field along the slices, the interpolation between `B` and `B + a` has no charge either, and the
charge is minus the number of the zeros of the function, counted with signs.

The function need only be close near the ends to one which carries the flat limits of the connection
to `B` in the direction of such a field.

## Main results

* `FurtherProofs.PropertyP.charge_eq_neg_finsum`,
  `FurtherProofs.PropertyP.charge_eq_neg_finsum_of_defect`: the charge of a connection with flat
  ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module Metric

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Forms with a kernel**: a two-form in dimension four which vanishes on a vector has square
zero. -/
theorem sum_inner_eq_zero_of_sum_smul_eq_zero {F : Fin 4 → Fin 4 → ℍ[ℝ]}
    (hF : ∀ i j, F j i = -F i j) {c : Fin 4 → ℝ} (hc : c ≠ 0) (h : ∀ j, ∑ i, c i • F i j = 0) :
    ∑ i : Fin 3, inner ℝ (F 0 i.succ) (F (i + 1).succ (i + 2).succ) = 0 := by
  have hF0 : ∀ i, F i i = 0 := fun i => by
    have h : (2 : ℝ) • F i i = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero, ← hF]
    simpa using h
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have e : ∑ i : Fin 3, inner ℝ (F 0 i.succ) (F (i + 1).succ (i + 2).succ) =
      inner ℝ (F 0 1) (F 2 3) + inner ℝ (F 0 2) (F 3 1) + inner ℝ (F 0 3) (F 1 2) := by
    rw [Fin.sum_univ_three]
    rfl
  simp only [Fin.sum_univ_four, hF0, smul_zero, zero_add, add_zero, hF 1 3, hF 0 1, hF 0 2, hF 0 3,
    hF 1 2, hF 2 3, smul_neg] at h0 h1 h2 h3 e
  rw [e]
  refine (mul_eq_zero.1 ?_).resolve_left hk
  have i0 := fun v => congrArg (inner ℝ v) h0
  have i1 := fun v => congrArg (inner ℝ v) h1
  have i2 := fun v => congrArg (inner ℝ v) h2
  have i3 := fun v => congrArg (inner ℝ v) h3
  have j0 := i0 (F 2 3)
  have j1 := i1 (F 2 3)
  have j2 := i2 (F 1 3)
  have j3 := i3 (F 1 2)
  have k0 := i0 (F 1 3)
  have k1 := i0 (F 1 2)
  have k2 := i3 (F 0 2)
  have k3 := i2 (F 0 3)
  have l1 := i1 (F 0 3)
  have l2 := i3 (F 0 1)
  have l3 := i2 (F 0 1)
  have l4 := i1 (F 0 2)
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right, inner_zero_right,
    real_inner_comm (F 0 1) (F 0 2), real_inner_comm (F 0 1) (F 0 3), real_inner_comm (F 0 1) (F
    1 2), real_inner_comm (F 0 1) (F 1 3), real_inner_comm (F 0 1) (F 2 3), real_inner_comm (F 0
    2) (F 0 3), real_inner_comm (F 0 2) (F 1 2), real_inner_comm (F 0 2) (F 1 3),
    real_inner_comm (F 0 2) (F 2 3), real_inner_comm (F 0 3) (F 1 2), real_inner_comm (F 0 3) (F
    1 3), real_inner_comm (F 0 3) (F 2 3), real_inner_comm (F 1 2) (F 1 3), real_inner_comm (F 1
    2) (F 2 3), real_inner_comm (F 1 3) (F 2 3)] at j0 j1 j2 j3 k0 k1 k2 k3 l1 l2 l3 l4 ⊢
  fin_cases k
  · show c 0 * _ = 0
    linear_combination j1 - j2 + j3
  · show c 1 * _ = 0
    linear_combination -j0 - k2 + k3
  · show c 2 * _ = 0
    linear_combination k0 - l1 + l2
  · show c 3 * _ = 0
    linear_combination -k1 - l3 + l4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {v : M → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
  {B a : Fin 4 → M → ℍ[ℝ]} {g : M → ℝ}

/-- The curvature of a form between two flat ones. -/
theorem curvature_add_mul_of_flat {x : M} (hB : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (B i) x)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    {i j : Fin 4} (h0 : curvature he B i j x = 0) (h1 : curvature he (B + a) i j x = 0) :
    curvature he (fun i x => B i x + g x • a i x) i j x = (g x ^ 2 - g x) • ⁅a i x, a j x⁆ +
      (frameDeriv e i g x • a j x - frameDeriv e j g x • a i x) := by
  have hd : ∀ k l, frameDeriv e k (fun x => B l x + g x • a l x) x =
      frameDeriv e k (B l) x + (g x • frameDeriv e k (a l) x + frameDeriv e k g x • a l x) :=
    fun k l => by
      exact (frameDeriv_fun_add e k (hB l) (hg.smul (ha l))).trans
        (congrArg _ (frameDeriv_fun_smul e k hg (ha l)))
  have hd' : ∀ k l, frameDeriv e k (B l + a l) x =
      frameDeriv e k (B l) x + frameDeriv e k (a l) x :=
    fun k l => frameDeriv_fun_add e k (hB l) (ha l)
  simp only [curvature, extDeriv, hd, hd', Pi.add_apply, smul_add, Finset.sum_add_distrib,
    smul_comm _ (g x), ← Finset.smul_sum] at h0 h1 ⊢
  set D := frameDeriv e i (a j) x - frameDeriv e j (a i) x -
    ∑ k, structureFunction he i j k x • a k x with hD
  have h2 : D = -(⁅B i x, a j x⁆ + ⁅a i x, B j x⁆ + ⁅a i x, a j x⁆) := by
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ ((congrArg₂ (· - ·) h1 h0).trans (sub_zero 0))
    simp only [hD, Ring.lie_def, add_mul, mul_add]
    abel
  refine Eq.trans (b := g x • D + (g x • (⁅B i x, a j x⁆ + ⁅a i x, B j x⁆) +
    g x ^ 2 • ⁅a i x, a j x⁆) + (frameDeriv e i g x • a j x - frameDeriv e j g x • a i x)) ?_ ?_
  · refine (sub_zero _).symm.trans ((congrArg (_ - ·) h0.symm).trans ?_)
    simp only [hD, Ring.lie_def, add_mul, mul_add, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul, pow_two]
    abel
  · rw [h2]
    module

variable {A C : Fin 4 → M → ℍ[ℝ]} {w : M → ℍ[ℝ]} [FiniteDimensional ℝ E] [T2Space M]

/-- The transform by a normalised function, in terms of the defect of the function. -/
theorem gaugeTransform_normalize_sub (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w) {x : M} (hx : w x ≠ 0)
    {i : Fin 4} (hC : (C i x).re = 0) (hB : (B i x).re = 0) :
    gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) C i x - B i x =
      ((w x)⁻¹ * defect e C B w i x).im := by
  have h1 : gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) C i x =
      (w x)⁻¹ * C i x * w x + gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) 0 i x := by
    have h2 : ‖w x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp only [gaugeTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add]
    rw [smul_inv₀, inv_inv, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ h2, one_smul]
  have h3 : ((w x)⁻¹ * C i x * w x).re = 0 := by
    rw [mul_assoc, re_mul_comm, mul_assoc, mul_inv_cancel₀ hx, mul_one, hC]
  have h4 : ∀ y : ℍ[ℝ], y.re = 0 → y.im = y := fun y hy => by ext <;> simp [hy]
  rw [h1, gaugeTransform_normalize hw hx, defect, mul_sub, mul_add, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hx, one_mul, Quaternion.im_sub, Quaternion.im_add, h4 _ h3, h4 _ hB]
  abel

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] {τ : M → ℝ}

/-- **The charge counts zeros**, if the limits at the ends are flat. -/
theorem charge_eq_neg_finsum (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hBc : ∀ x, chargeDensity he B x = 0) {T : ℝ}
    (ha : ∀ i, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i) {x | T < τ x}) (ha0 : ∀ i x, (a i x).re = 0)
    (hflat : ∀ x, T < τ x → ∀ i j, curvature he B i j x = 0 ∧ curvature he (B + a) i j x = 0)
    (hc : ∀ x, T < τ x → ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ ∑ i, c i • a i x = 0 ∧
      ∑ i, c i * frameDeriv e i τ x = 0)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv0 : ∀ x, T < τ x → v x ≠ 0)
    (hr : ∀ x, IsRegularAt I v x)
    (h2 : ∀ i, MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x -
      (B i x + a i x)) 2 ((frameVolume e).restrict {x | T < τ x}))
    (h4 : ∀ i, MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x -
      (B i x + a i x)) 4 ((frameVolume e).restrict {x | T < τ x})) :
    charge he A = -∑ᶠ x ∈ {x | v x = 0},
      (SignType.sign (quaternionBasis.det fun l => frameDeriv e l v x) : ℝ) := by
  have hO : IsOpen {x | T < τ x} := isOpen_lt continuous_const hτ.contMDiff.continuous
  let g : M → ℝ := fun x => Real.smoothTransition (τ x - T - 1)
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := Real.smoothTransition.contDiff.comp_contMDiff
    ((hτ.contMDiff.sub contMDiff_const).sub contMDiff_const)
  have hg0 : ∀ x, τ x ≤ T + 1 → g x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hg1 : ∀ x, T + 2 ≤ τ x → g x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have haT : ∀ i x, T < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i) x := fun i x hx =>
    (ha i).contMDiffAt (hO.mem_nhds hx)
  let C : Fin 4 → M → ℍ[ℝ] := fun i x => B i x + g x • a i x
  have hC : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (C i) := fun i => (hB i).add <|
    contMDiff_of_tsupport fun x hx => by
      have h1 : T + 1 ≤ τ x := closure_minimal (fun y hy => by
        by_contra h
        exact hy (by simp [hg0 y (not_le.1 h).le]))
          (isClosed_le continuous_const hτ.contMDiff.continuous) hx
      exact hg.contMDiffAt.smul (haT i x (by linarith))
  have hCc : ∀ x, chargeDensity he C x = 0 := fun x => by
    rcases lt_or_ge (τ x) (T + 1) with hx | hx
    · refine ((density_congr he fun i => ?_).2).trans (hBc x)
      filter_upwards [(isOpen_lt hτ.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      simp [C, hg0 y (le_of_lt hy)]
    have hx' : T < τ x := by linarith
    obtain ⟨c, hc0, hca, hcτ⟩ := hc x hx'
    refine neg_eq_zero.2 (sum_inner_eq_zero_of_sum_smul_eq_zero
      (F := fun i j => curvature he C i j x) (fun i j => curvature_neg he C i j x) hc0 fun j => ?_)
    have h1 : ∀ i, curvature he C i j x = (g x ^ 2 - g x) • ⁅a i x, a j x⁆ +
        (frameDeriv e i g x • a j x - frameDeriv e j g x • a i x) := fun i =>
      curvature_add_mul_of_flat he (fun i => (hB i).mdifferentiableAt (by simp))
        (fun i => (haT i x hx').mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
        (hflat x hx' i j).1 (hflat x hx' i j).2
    have h2 : ∑ i, c i * frameDeriv e i g x = 0 := by
      have h4 : ∀ i, frameDeriv e i g x =
          deriv (fun t => Real.smoothTransition (t - T - 1)) (τ x) * frameDeriv e i τ x :=
        hτ.frameDeriv_comp ((Real.smoothTransition.contDiff (n := 1)).comp
          ((contDiff_id.sub contDiff_const).sub contDiff_const) |>.differentiable (by simp)) x
      simp only [h4, mul_left_comm (c _), ← Finset.mul_sum, hcτ, mul_zero]
    have h3 : ∑ i, c i • ⁅a i x, a j x⁆ = ⁅∑ i, c i • a i x, a j x⁆ := by
      simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib,
        smul_mul_assoc, mul_smul_comm]
    calc _ = (g x ^ 2 - g x) • ∑ i, c i • ⁅a i x, a j x⁆ +
          ((∑ i, c i * frameDeriv e i g x) • a j x - frameDeriv e j g x • ∑ i, c i • a i x) := by
          simp only [h1, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.smul_sum, Finset.sum_smul, mul_smul, smul_comm (c _)]
      _ = 0 := by
          rw [h3, hca, h2, Ring.lie_def]
          simp
  have hCE : Integrable (energyDensity he C) (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    refine (continuous_energyDensity he hC).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hτ.isCompact_le (T + 2)) fun x hx => ?_)
    rw [mem_ofPred_eq, not_le] at hx
    have h1 := (density_congr he (A := C) (B := B + a) (x := x) fun i => by
      filter_upwards [(isOpen_lt continuous_const hτ.contMDiff.continuous).mem_nhds hx] with y hy
      simp [C, hg1 y (le_of_lt hy)]).1
    rw [h1, energyDensity]
    simp [(hflat x (by linarith) _ _).2]
  have hmem : ∀ (p : ℝ≥0∞) i, MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x -
      (B i x + a i x)) p ((frameVolume e).restrict {x | T < τ x}) →
        MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x - C i x) p
          ((frameVolume e).restrict {x | τ x ≤ T + 2}ᶜ) := fun p i h => by
    have h1 : {x | τ x ≤ T + 2}ᶜ ⊆ {x | T < τ x} := fun x hx => by
      rw [mem_compl_iff, mem_ofPred_eq, not_le] at hx
      exact (by linarith : T < τ x)
    refine (memLp_congr_ae (ae_restrict_of_forall_mem
      (hτ.isCompact_le (T + 2)).measurableSet.compl fun x hx => ?_)).2
        (h.mono_measure (Measure.restrict_mono h1 le_rfl))
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hx
    simp [C, hg1 x hx.le]
  have h := charge_sub_charge_eq_finsum he hτ hA hA0 hC (fun i x => by simp [C, hB0, ha0]) hEA hCE
    hv (hτ.isCompact_le (T + 2)) (fun x hx => hv0 x (by simp at hx; linarith)) hr ?_ ?_
  · have h0 : charge he C = 0 := by simp [charge, hCc]
    rw [← h, h0]
    ring
  · exact fun i => hmem 2 i (h2 i)
  · exact fun i => hmem 4 i (h4 i)

/-- **The charge counts zeros** of a function which is near the ends close to one which carries a
flat connection `C` to `B` in one direction along the slices. -/
theorem charge_eq_neg_finsum_of_defect (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hBc : ∀ x, chargeDensity he B x = 0)
    (hC : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (C i)) (hC0 : ∀ i x, (C i x).re = 0) {T : ℝ}
    (hflat : ∀ x, T < τ x → ∀ i j, curvature he B i j x = 0 ∧ curvature he C i j x = 0)
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w) (hc : ∀ x, T < τ x → ∃ c : Fin 4 → ℝ, c ≠ 0 ∧
      ∑ i, c i • defect e C B w i x = 0 ∧ ∑ i, c i * frameDeriv e i τ x = 0)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvw : ∀ x, T < τ x → ‖v x - w x‖ < ‖w x‖)
    (hr : ∀ x, IsRegularAt I v x)
    (h2 : ∀ i, MemLp (fun x => A i x - C i x) 2 ((frameVolume e).restrict {x | T < τ x}))
    (h4 : ∀ i, MemLp (fun x => A i x - C i x) 4 ((frameVolume e).restrict {x | T < τ x})) :
    charge he A = -∑ᶠ x ∈ {x | v x = 0},
      (SignType.sign (quaternionBasis.det fun l => frameDeriv e l v x) : ℝ) := by
  have hτc := hτ.contMDiff.continuous
  let χ : M → ℝ := fun x => Real.smoothTransition (τ x - T - 1)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := Real.smoothTransition.contDiff.comp_contMDiff
    ((hτ.contMDiff.sub contMDiff_const).sub contMDiff_const)
  let v' : M → ℍ[ℝ] := fun x => v x + χ x • (w x - v x)
  have hv' : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v' := hv.add (hχ.smul (hw.sub hv))
  have hw0 : ∀ x, T < τ x → w x ≠ 0 := fun x hx h => by
    have := hvw x hx
    rw [h, norm_zero] at this
    exact absurd this (norm_nonneg _).not_gt
  have hv0 : ∀ x, T < τ x → v x ≠ 0 := fun x hx h => by
    have := hvw x hx
    rw [h, zero_sub, norm_neg] at this
    exact this.false
  have hv'0 : ∀ x, T < τ x → v' x ≠ 0 := fun x hx h => by
    have h1 : w x = (1 - χ x) • (w x - v x) := by
      rw [sub_smul, one_smul, ← sub_eq_zero, ← h]
      simp only [v']
      abel
    have h3 := Real.smoothTransition.nonneg (τ x - T - 1)
    have h4 := Real.smoothTransition.le_one (τ x - T - 1)
    have h5 := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h4), norm_sub_rev] at h5
    have h6 := hvw x hx
    nlinarith [norm_nonneg (v x - w x)]
  have hnear : ∀ x, τ x ≤ T → v' =ᶠ[𝓝 x] v := fun x hx => by
    filter_upwards [(isOpen_lt hτc continuous_const).mem_nhds (show τ x < T + 1 by linarith)]
      with y hy
    have h1 : χ y = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : τ y < T + 1 := hy
      linarith)
    simp [v', h1]
  have hfar : ∀ x, T + 2 < τ x → v' =ᶠ[𝓝 x] w := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hτc).mem_nhds hx] with y hy
    have h1 : χ y = 1 := Real.smoothTransition.one_of_one_le (by
      have : T + 2 < τ y := hy
      linarith)
    simp [v', h1]
  have hO : IsOpen {x | T < τ x} := isOpen_lt continuous_const hτc
  have hws : ∀ x, w x ≠ 0 → ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => ‖w y‖⁻¹ • w y) y ∧
      ‖‖w y‖⁻¹ • w y‖ = 1 := fun x hx => by
    have hW : IsOpen {y | w y ≠ 0} := isOpen_ne.preimage hw.continuous
    filter_upwards [hW.mem_nhds hx] with y hy using
      ⟨(contMDiffOn_normalize hw).contMDiffAt (hW.mem_nhds hy), norm_smul_inv_norm hy⟩
  have hBa : B + (fun i x => gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) C i x - B i x) =
      gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) C := by
    funext i x
    simp
  have hdiff : ∀ x, T + 2 < τ x → ∀ i, gaugeTransform e (fun y => ‖v' y‖⁻¹ • v' y) A i x -
      (B i x + (gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) C i x - B i x)) =
        (‖w x‖⁻¹ • w x)⁻¹ * (A i x - C i x) * (‖w x‖⁻¹ • w x) := fun x hx i => by
    have h1 : (fun y => ‖v' y‖⁻¹ • v' y) =ᶠ[𝓝 x] fun y => ‖w y‖⁻¹ • w y :=
      (hfar x hx).mono fun y hy => by simp only [hy]
    rw [(gaugeTransform_eventuallyEq h1 i).eq_of_nhds, add_sub_cancel]
    simp only [gaugeTransform, mul_sub, sub_mul]
    abel
  have hmem : ∀ (p : ℝ≥0∞) i, MemLp (fun x => A i x - C i x) p
      ((frameVolume e).restrict {x | T < τ x}) → MemLp (fun x =>
        gaugeTransform e (fun y => ‖v' y‖⁻¹ • v' y) A i x -
          (B i x + (gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) C i x - B i x))) p
            ((frameVolume e).restrict {x | T + 2 < τ x}) := fun p i h => by
    have hO' : IsOpen {x | T + 2 < τ x} := isOpen_lt continuous_const hτc
    have hsub : {x | T + 2 < τ x} ⊆ {x | T < τ x} := fun x hx => by
      have : T + 2 < τ x := hx
      exact (by linarith : T < τ x)
    have h1 : ContinuousOn (fun x => (‖w x‖⁻¹ • w x)⁻¹ * (A i x - C i x) * (‖w x‖⁻¹ • w x))
        {x | T + 2 < τ x} := fun x hx => by
      have h2 := ((hws x (hw0 x (hsub hx))).self_of_nhds.1).continuousAt
      exact (((h2.inv₀ (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hw0 x (hsub hx))))
        (hw0 x (hsub hx)))).mul ((hA i).continuous.sub (hC i).continuous).continuousAt).mul
          h2).continuousWithinAt
    refine ((h.mono_measure (Measure.restrict_mono hsub le_rfl)).of_le
      ((h1.aestronglyMeasurable hO'.measurableSet).congr ?_) ?_)
    · exact ae_restrict_of_forall_mem hO'.measurableSet fun x hx => (hdiff x hx i).symm
    · refine ae_restrict_of_forall_mem hO'.measurableSet fun x hx => ?_
      have h3 : ‖‖w x‖⁻¹ • w x‖ = 1 := norm_smul_inv_norm (hw0 x (hsub hx))
      rw [hdiff x hx i, norm_mul, norm_mul, norm_inv, h3, inv_one, one_mul, mul_one]
  have key := charge_eq_neg_finsum he hτ hA hA0 hEA hB hB0 hBc (T := T + 2)
    (a := fun i x => gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) C i x - B i x) (v := v')
    (fun i x hx => ((contMDiffAt_gaugeTransform he (hC i x) (hws x (hw0 x (by
      have : T + 2 < τ x := hx
      linarith)))).sub (hB i x)).contMDiffWithinAt) (fun i x => ?_) (fun x hx i j => ?_)
    (fun x hx => ?_) hv' (fun x hx => hv'0 x (by linarith)) (fun x => ?_) (fun i => hmem 2 i (h2 i))
    fun i => hmem 4 i (h4 i)
  · have h3 : {x | v' x = 0} = {x | v x = 0} := by
      ext x
      rcases le_or_gt (τ x) T with hx | hx
      · rw [mem_ofPred_eq, mem_ofPred_eq, (hnear x hx).eq_of_nhds]
      · exact iff_of_false (hv'0 x hx) (hv0 x hx)
    rw [key, h3]
    refine congrArg _ (finsum_mem_congr rfl fun x hx => ?_)
    have h5 := hnear x (not_lt.1 fun h => hv0 x h hx)
    simp only [frameDeriv, h5.mfderiv_eq]
    rfl
  · by_cases hx : w x = 0
    · simp [gaugeTransform, hx, hB0]
    · rw [gaugeTransform_normalize_sub hw hx (hC0 i x) (hB0 i x), Quaternion.re_im]
  · have hx' : T < τ x := by linarith
    refine ⟨(hflat x hx' i j).1, ?_⟩
    rw [hBa, curvature_gaugeTransform_of_eventually he hC (hws x (hw0 x hx')), (hflat x hx' i j).2,
      mul_zero, zero_mul]
  · have hx' : T < τ x := by linarith
    obtain ⟨c, hc0, hc1, hc2⟩ := hc x hx'
    refine ⟨c, hc0, ?_, hc2⟩
    simp only [gaugeTransform_normalize_sub hw (hw0 x hx') (hC0 _ x) (hB0 _ x),
      ← imaginaryPart_apply, ← map_smul, ← mul_smul_comm, ← map_sum, ← Finset.mul_sum, hc1,
      mul_zero, map_zero]
  · rcases le_or_gt (τ x) T with hx | hx
    · exact (hr x).congr (hnear x hx)
    · exact fun h => absurd h (hv'0 x hx)

end FurtherProofs.PropertyP
