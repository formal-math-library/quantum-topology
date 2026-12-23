/-
Twisted functions on product ends are bounded by their covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Invariant
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.ClosedGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.NearGap

/-!
# Gaps on product ends

On a product end let a connection be close to a model which has no parallel twisted functions on the
slices.  Then twisted functions are bounded by their covariant derivatives on each slice, so the
connection has a gap.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.frameDeriv_slice`: derivatives along the slices.
* `FurtherProofs.PropertyP.IsProductEnd.exists_hasGap`: the gap near the models.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e S τ R j) {t : ℝ} (hs : t ∈ S) {y : N}
include h hs

/-- **Derivatives along the slices.** -/
theorem frameDeriv_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V}
    (hg : MDifferentiableAt I 𝓘(ℝ, V) g (j (t, y))) (i : Fin 3) :
    frameDeriv f i (fun y => g (j (t, y))) y =
      ∑ k, R y i.succ k • frameDeriv e k g (j (t, y)) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) (fun p => g (j p)) (t, y) :=
    hg.comp (t, y) ((h.contMDiffAt (p := (t, y)) hs).mdifferentiableAt (by simp))
  have h2 := frameDeriv_cylinderFrame_succ (f := f) h1 i
  rw [← h2, frameDeriv, cylinderFrame_eq_sum h.turn_mem, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  exact congrArg (R y i.succ k • ·) (h.frameDeriv_comp (p := (t, y)) hs hg k)

/-- Covariant derivatives along the slices. -/
theorem covDeriv_slice (X : Fin 4 → M → ℍ[ℝ]) {g : M → ℍ[ℝ]}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g (j (t, y))) (i : Fin 3) :
    covDeriv f (fun i y => productForm R j X i.succ (t, y)) (fun y => g (j (t, y))) i y =
      formTurn (R y) (covForm e X g (j (t, y))) i.succ := by
  rw [covDeriv, h.frameDeriv_slice hs hg]
  show _ = ∑ k, R y i.succ k • covForm e X g (j (t, y)) k
  simp only [productForm, covForm_apply, smul_add, Finset.sum_add_distrib, Ring.lie_def, smul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

/-- Covariant derivatives along the slices with a form which is close to a transform. -/
theorem norm_covDeriv_slice_le {X A : Fin 4 → M → ℍ[ℝ]} {w φ : M → ℍ[ℝ]} {δ : ℝ}
    (hw : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w (j (t, y))) (hw1 : ‖w (j (t, y))‖ = 1)
    (hX : ‖toForm (gaugeTransform e w A - X) (j (t, y))‖ ≤ δ)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) φ (j (t, y))) (i : Fin 3) :
    ‖covDeriv f (fun i y => productForm R j X i.succ (t, y))
      (fun y => (w (j (t, y)))⁻¹ * φ (j (t, y)) * w (j (t, y))) i y‖ ≤
        ‖covForm e A φ (j (t, y))‖ + 2 * (δ * ‖φ (j (t, y))‖) := by
  set x := j (t, y)
  have hw0 : w x ≠ 0 := norm_ne_zero_iff.1 (by simp [hw1])
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (w y)⁻¹) x :=
    (hasFDerivAt_inv' (𝕜 := ℝ) hw0).differentiableAt.comp_mdifferentiableAt hw
  set ψ : M → ℍ[ℝ] := fun x => (w x)⁻¹ * φ x * w x
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (w y)⁻¹ * φ y) x :=
    (h1.hasMFDerivAt.mul' hφ.hasMFDerivAt).mdifferentiableAt
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x :=
    (h2.hasMFDerivAt.mul' hw.hasMFDerivAt).mdifferentiableAt
  have h4 : ‖covForm e (gaugeTransform e w A) ψ x‖ = ‖covForm e A φ x‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [ψ, covForm_gaugeTransform hw hw0 hφ, norm_mul, norm_inv, hw1, inv_one, one_mul,
      mul_one]
  have h5 : ‖ψ x‖ = ‖φ x‖ := by
    simp only [ψ, norm_mul, norm_inv, hw1, inv_one, one_mul, mul_one]
  have h6 := norm_covForm_sub_le e X (gaugeTransform e w A) ψ x
  have h7 := norm_sub_norm_le (covForm e X ψ x) (covForm e (gaugeTransform e w A) ψ x)
  rw [norm_sub_rev] at h7
  refine (congrArg norm (h.covDeriv_slice hs X h3 i)).trans_le ((PiLp.norm_apply_le _ _).trans ?_)
  rw [norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1]
  have h8 : ‖toForm (gaugeTransform e w A - X) x‖ * ‖ψ x‖ ≤ δ * ‖φ x‖ := by
    rw [h5]
    exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  linarith

end IsProductPart

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Twisted functions on a product end** are bounded by their covariant derivatives there, if the
connection is close to a model without parallel functions on the slices. -/
theorem IsProductEnd.exists_eLpNorm_restrict_le [Countable G] (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hτ : Measurable τ) {x : Fin 3 → N → ℍ[ℝ]} (hx : IsConnection J q x)
    (h0 : ∀ g, IsTwistedTest J q g → (∀ i y, covDeriv f x g i y = 0) → g = 0) :
    ∃ δ C : ℝ≥0, 0 < δ ∧ ∀ (A X : Fin 4 → M → ℍ[ℝ]) (w φ : M → ℍ[ℝ]) (t : ℝ), 0 ≤ t →
      IsConnection I q A → (∀ i s y, t < s → productForm R j X i.succ (s, y) = x i y) →
      IsTwisted q w →
      (∀ z, t < τ z → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w z ∧ ‖w z‖ = 1 ∧
        ‖toForm (gaugeTransform e w A - X) z‖ ≤ δ) →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ → (∀ z, (φ z).re = 0) → IsTwisted q φ →
        eLpNorm φ 2 ((frameVolume e).restrict {z | t < τ z}) ≤
          C * eLpNorm (covForm e A φ) 2 ((frameVolume e).restrict {z | t < τ z}) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_sum_covDeriv hf ht' hx h0
  set μ := frameVolume e
  set ν := frameVolume f
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, δ = (12 * (C + 1))⁻¹ := ⟨_, rfl⟩
  refine ⟨δ, 6 * C, hδ ▸ by positivity, fun A X w φ t ht0 hA hX hw hw1 hφ hφ0 hφq => ?_⟩
  have hcA := continuous_covForm he (fun i => (hA i).1.continuous) hφ
  have hslice : ∀ s ∈ Ioi t, ∫⁻ y, ‖φ (j (s, y))‖ₑ ^ 2 ∂ν ≤
      (6 * C : ℝ≥0) ^ 2 * ∫⁻ y, ‖covForm e A φ (j (s, y))‖ₑ ^ 2 ∂ν := fun s hs => by
    have hs0 : 0 < s := ht0.trans_lt hs
    have hτs : ∀ y, t < τ (j (s, y)) := fun y => by
      rw [h.height (s, y) hs0]
      exact hs
    have hjs : ContMDiff J I ∞ fun y => j (s, y) := fun y =>
      (h.contMDiffAt (p := (s, y)) hs0).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
    set ψ : N → ℍ[ℝ] := fun y => (w (j (s, y)))⁻¹ * φ (j (s, y)) * w (j (s, y)) with hψdef
    have hψn : ∀ y, ‖ψ y‖ = ‖φ (j (s, y))‖ := fun y => by
      simp only [hψdef, norm_mul, norm_inv, (hw1 _ (hτs y)).2.1, inv_one, one_mul, mul_one]
    have hws : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => w (j (s, y)) := fun y =>
      (hw1 _ (hτs y)).1.comp y (hjs y)
    have hw0 : ∀ y, w (j (s, y)) ≠ 0 := fun y => norm_ne_zero_iff.1 (by simp [(hw1 _ (hτs y)).2.1])
    have hψ : IsTwistedTest J q ψ := by
      refine ⟨contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff (ContMDiff.prodMk_space
        (fun y => contMDiffAt_inv (hws y) (hw0 y)) (hφ.comp hjs))).prodMk_space hws),
        HasCompactSupport.of_compactSpace ψ, fun y => ?_, fun g y => ?_⟩
      · rw [hψdef]
        simp only [re_mul_comm, mul_inv_cancel_left₀ (hw0 y), hφ0]
      · rw [hψdef]
        simp only [h.smul g s y hs0]
        exact ((hw.inv.mul ht.ne_zero hφq).mul ht.ne_zero hw) g (j (s, y))
    have hψc := hψ.contMDiff.continuous
    have hcs := hcA.comp hjs.continuous
    set c := eLpNorm (covForm e A φ ∘ fun y => j (s, y)) 2 ν with hc
    set p := eLpNorm ψ 2 ν with hp
    have hpt : p ≠ ⊤ := (hψc.memLp_of_hasCompactSupport hψ.hasCompactSupport).2.ne
    have h1 : ∀ i, eLpNorm (covDeriv f x ψ i) 2 ν ≤ c + (2 * δ : ℝ≥0) * p := fun i => by
      have h2 : ∀ y, ‖covDeriv f x ψ i y‖ ≤ ‖covForm e A φ (j (s, y))‖ + (2 * δ) * ‖ψ y‖ :=
        fun y => by
        have h3 := h.isProductPart.norm_covDeriv_slice_le (X := X) (y := y) hs0
          ((hw1 _ (hτs y)).1.mdifferentiableAt (by simp)) (hw1 _ (hτs y)).2.1 (hw1 _ (hτs y)).2.2
            (hφ.mdifferentiable (by simp) _) i
        simp only [hX _ s _ hs] at h3
        rw [hψn, mul_assoc]
        exact h3
      refine (eLpNorm_mono_real h2).trans ((eLpNorm_add_le hcs.norm.aestronglyMeasurable
        (hψc.norm.const_mul _).aestronglyMeasurable one_le_two).trans (add_le_add
          (eLpNorm_norm _).le ?_))
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := ψ) (c := 2 * δ)
        (ae_of_all _ fun y => le_of_eq ?_) 2).trans_eq (ENNReal.smul_def _ _)
      ext
      simp
    have h2 : p ≤ 3 * C * c + 2⁻¹ * p := by
      refine (hC ψ hψ).trans ((mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h1 i)).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        mul_add, mul_add]
      refine add_le_add (le_of_eq (by ring)) ?_
      have h3 : C * (3 * (2 * δ)) ≤ 2⁻¹ := by
        have h4 : δ * (12 * (C + 1)) = 1 := hδ ▸ inv_mul_cancel₀ (by positivity)
        rw [← NNReal.coe_le_coe]
        have h5 := congrArg NNReal.toReal h4
        push_cast at h5 ⊢
        linarith [δ.coe_nonneg]
      have h4 := mul_le_mul' (ENNReal.coe_le_coe.2 h3) (le_refl p)
      refine le_trans (le_of_eq ?_) (h4.trans_eq ?_)
      · push_cast
        ring
      · rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    have h3 : p ≤ (6 * C : ℝ≥0) * c := by
      have h4 : 2⁻¹ * p + 2⁻¹ * p ≤ 3 * C * c + 2⁻¹ * p := by
        rwa [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      have h5 := (ENNReal.add_le_add_iff_right (by finiteness)).1 h4
      calc p = 2 * (2⁻¹ * p) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * (3 * C * c) := mul_le_mul' le_rfl h5
        _ = _ := by
            push_cast
            ring
    have h4 := pow_le_pow_left' h3 2
    have h5 := eLpNorm_pow_eq_lintegral ψ ν 2
    have h6 := eLpNorm_pow_eq_lintegral (covForm e A φ ∘ fun y => j (s, y)) ν 2
    rw [Nat.cast_ofNat] at h5 h6
    rw [mul_pow, hp, hc, h5, h6] at h4
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) h4
    rw [← enorm_norm (φ _), ← enorm_norm (ψ y), hψn]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  have h5 := eLpNorm_pow_eq_lintegral φ (μ.restrict {z | t < τ z}) 2
  have h6 := eLpNorm_pow_eq_lintegral (covForm e A φ) (μ.restrict {z | t < τ z}) 2
  rw [Nat.cast_ofNat] at h5 h6
  simp only [mul_pow, h5, h6]
  have h7 := h.setLIntegral_eq hf he measurableSet_Ioi (Ioi_subset_Ioi ht0) hτ
    (hφ.continuous.enorm.measurable.pow_const 2)
  have h8 := h.setLIntegral_eq hf he measurableSet_Ioi (Ioi_subset_Ioi ht0) hτ
    (hcA.enorm.measurable.pow_const 2)
  refine h7.trans_le ((setLIntegral_mono' measurableSet_Ioi hslice).trans ?_)
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top), ← h8]
  exact le_rfl

/-- **Connections which are close to the models on a product end have a gap**, if the models have no
parallel functions on the slices. -/
theorem IsProductEnd.exists_hasGap [Finite G]
    [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] [Nonempty N] (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) z, τ (g • z) = τ z)
    {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} (h𝓑 : 𝓑.Finite)
    (hX : ∀ X ∈ 𝓑, ∃ x : Fin 3 → N → ℍ[ℝ], IsConnection J q x ∧
      (∀ g, IsTwistedTest J q g → (∀ i y, covDeriv f x g i y = 0) → g = 0) ∧
      ∀ i s y, 0 < s → productForm R j X i.succ (s, y) = x i y) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ, ∃ C : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A →
      IsQuiet he q τ 𝓑 A t δ → HasGap (I := I) e q A C := by
  have hτm := hτ.contMDiff.continuous.measurable
  choose! x hx h0 hXx using hX
  choose! δ C hδ hC using fun X (hX : X ∈ 𝓑) =>
    h.exists_eLpNorm_restrict_le hf he ht ht' hτm (hx X hX) (h0 X hX)
  obtain ⟨η, hη, hη0⟩ := (((Filter.eventually_all_finite h𝓑).2 fun X hX =>
    nhdsWithin_le_nhds (Iic_mem_nhds (hδ X hX))).and
      (self_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := Ioi 0))).exists
  refine ⟨η, hη0, fun t => ?_⟩
  obtain ⟨D, hD⟩ := hτ.exists_hasGap hτG he ht (t := max t 0)
    ⟨j (max t 0 + 2, Classical.arbitrary N), by
      rw [h.height _ (by positivity)]
      linarith⟩
  refine ⟨D * (1 + ∑ X ∈ h𝓑.toFinset, C X), fun A hA hq => hD A _ hA fun φ hφ => ?_⟩
  obtain ⟨X, hX, w, hw, hw1, -⟩ := hq.exists_near
  refine (hC X hX A X w φ (max t 0) (le_max_right _ _) hA (fun i s y hs =>
    hXx X hX i s y ((le_max_right _ _).trans_lt hs)) hw (fun z hz => ?_) hφ.contMDiff hφ.re_eq_zero
      hφ.isTwisted).trans (mul_le_mul' (ENNReal.coe_le_coe.2
      (Finset.single_le_sum (fun _ _ => zero_le) (h𝓑.mem_toFinset.2 hX)))
        (eLpNorm_mono_measure _ Measure.restrict_le_self))
  obtain ⟨h1, h2, h3⟩ := hw1 z ((le_max_left _ _).trans_lt hz)
  exact ⟨h1, h2, h3.trans (hη X hX)⟩

end FurtherProofs.PropertyP
