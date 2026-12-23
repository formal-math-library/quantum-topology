/-
Connections on the product of the line with a three-manifold which do not change with the time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TemporalPath
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Separation

/-!
# Constant paths of connections

If the mixed part of the curvature of a connection on the product of the line with a closed
three-manifold vanishes, the connections on the slices are gauge equivalent to each other.  If the
connection is near a constant path, it is gauge equivalent to this path.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isGaugeEquivalent_of_curvature_eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}

section Gauge

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {S : Set ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The norm of a form in the frame of the cylinder. -/
theorem IsProductPart.norm_toForm (h : IsProductPart G f e S τ R j) (A : Fin 4 → M → ℍ[ℝ])
    (p : ℝ × N) : ‖toForm A (j p)‖ ^ 2 = ∑ i, ‖productForm R j A i p‖ ^ 2 := by
  rw [← norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem p.2)).1,
    PiLp.norm_sq_eq_of_L2]
  rfl

variable (h : IsProductPart G f e univ τ R j)
include h

/-- Gauge transformations which are given on the slices. -/
theorem IsProductPart.mem_gaugeGroup {w : ℝ × N → ℍ[ℝ]}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ w) (hw1 : ∀ p, ‖w p‖ = 1)
    (hwt : ∀ (g : G) t y, w (t, g • y) * q g = q g * w (t, y)) :
    (fun x => w (j.symm x)) ∈ gaugeGroup I q := by
  have h1 : j.target = univ := by simp [h.target_eq]
  have h2 := h.contMDiffOn_symm
  rw [h1, contMDiffOn_univ] at h2
  refine ⟨hw.comp h2, fun x => hw1 _, fun g x => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  have h3 : ∀ p, j.symm (j p) = p := fun p => j.left_inv (h.mem_source (mem_univ _))
  rw [← hy, ← h.smul g _ y (mem_univ _)]
  simp only [h3, hwt]

end Gauge

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction G N] {o : Manifold.Orientation (𝓡 3) N} {f : InstantonFloer.Closed.OrientedFrame o}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [T2Space N] in
/-- Integrable functions have small means on some slices. -/
theorem IsProductPart.exists_lintegral_lt (h : IsProductPart G f.toFun e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) {F : M → ℝ≥0∞} (hF : Measurable F)
    (hF' : ∫⁻ x, F x ∂frameVolume e ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t, ∫⁻ y, F (j (t, y)) ∂frameVolume f.toFun < ε := by
  by_contra! h1
  refine hF' (top_unique ?_)
  have h2 := h.setLIntegral_eq f.isFrame he MeasurableSet.univ Subset.rfl
    h.contMDiff_time.continuous.measurable hF
  rw [preimage_univ, Measure.restrict_univ, Measure.restrict_univ] at h2
  rw [h2]
  refine le_trans ?_ (lintegral_mono h1)
  rw [lintegral_const, Real.volume_univ, ENNReal.mul_top hε.ne']

/-- **A connection without mixed curvature near a constant path** is gauge equivalent to it. -/
theorem IsProductPart.isGaugeEquivalent_of_curvature_eq_zero
    (h : IsProductPart G f.toFun e univ τ R j) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hA : IsConnection I q A)
    (hA₀ : IsConnection I q A₀) (h0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0)
    (hB : ∀ t, sliceForm R j A₀ t = B)
    (hF : ∀ (i : Fin 3) p,
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A) 0 i.succ p = 0)
    (hn : MemLp (toForm (A - A₀)) 2 (frameVolume e)) : IsGaugeEquivalent e q A A₀ := by
  have hs := h.isConnectionOver he ht ht' hA
  obtain ⟨u, hu, hug, hud, -, hud'⟩ := exists_temporalGauge (e := f) (q := q)
    (B := fun t => sliceForm R j A t) (γ := fun t y => productForm R j A 0 (t, y)) ht'.norm_eq_one
    (fun i p => h.contMDiffAt_productForm (mem_univ _) (fun k => (hA k).1) i.succ)
    (fun p => h.contMDiffAt_productForm (mem_univ _) (fun k => (hA k).1) 0)
    (fun t y => hs.re_eq_zero 0 _ (mem_univ _)) fun t g y => hs.smul 0 g t y (mem_univ _)
  have hconst : ∀ s t, gaugeTransform f.toFun (u s) (sliceForm R j A s) =
      gaugeTransform f.toFun (u t) (sliceForm R j A t) := fun s t => by
    funext i y
    refine is_const_of_deriv_eq_zero (f := fun s => gaugeTransform f.toFun (u s)
      (sliceForm R j A s) i y) (fun t => (hud' t i y).differentiableAt) (fun t => ?_) s t
    have h1 := hs.curvature_zero_succ f.isFrame isOpen_univ (mem_univ t) i y
    rw [hF] at h1
    exact (hud' t i y).deriv.trans ((congrArg (fun z => (u t y)⁻¹ * z * u t y) h1.symm).trans
      (by simp))
  -- the transforms which move the slice at the time `s` to all times
  have hw : ∀ s, ∃ U ∈ gaugeGroup I q, ∀ t y, U (j (t, y)) = u t y * (u s y)⁻¹ := fun s => by
    have h1 : (fun y => (u s y)⁻¹) ∈ gaugeGroup (𝓡 3) q := inv_mem_gaugeGroup (hug s)
    have h2 := fun t => mul_mem (hug t) h1
    exact ⟨_, h.mem_gaugeGroup (w := fun p => u p.1 p.2 * (u s p.2)⁻¹)
      (contDiff_mul.comp_contMDiff (hu.prodMk_space (h1.1.comp contMDiff_snd)))
      (fun p => (h2 p.1).2.1 p.2) fun g t y => (h2 t).2.2 g y, fun t y => by
        rw [j.left_inv (h.mem_source (mem_univ _))]⟩
  choose U hU hUj using hw
  have hsub : ∀ (C D : Fin 4 → M → ℍ[ℝ]) i p, productForm R j (C - D) i p =
      productForm R j C i p - productForm R j D i p := fun C D i p => by
    simp [productForm, smul_sub, Finset.sum_sub_distrib]
  have hgt : ∀ s t y, ‖toForm (gaugeTransform e (U s) A - A₀) (j (t, y))‖ₑ ≤
      ‖toForm (A - A₀) (j (s, y))‖ₑ := fun s t y => by
    have hd : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) (U s) := (hU s).1.mdifferentiable (by simp)
    have hd' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p => U s (j p)) (t, y) :=
      (hd _).comp (t, y) ((h.contMDiffAt (mem_univ _)).mdifferentiableAt (by simp))
    have h1 : productForm R j (gaugeTransform e (U s) A) 0 (t, y) = 0 := by
      rw [← h.gaugeTransform_productForm f.isFrame (mem_univ _) (hd _), gaugeTransform,
        frameDeriv_cylinderFrame_zero hd']
      simp only [hUj]
      rw [((hud t y).mul_const _).deriv]
      noncomm_ring
    have h2 : ∀ i : Fin 3, productForm R j (gaugeTransform e (U s) A) i.succ (t, y) =
        sliceForm R j A s i y := fun i => by
      have h3 := hug s
      have h4 : (fun y => (u s y)⁻¹) ∈ gaugeGroup (𝓡 3) q := inv_mem_gaugeGroup h3
      have h5 : (u s * fun y => (u s y)⁻¹) = 1 :=
        funext fun y => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup h3 y)
      have h6 : gaugeTransform f.toFun (u t * fun y => (u s y)⁻¹) (sliceForm R j A t) =
          sliceForm R j A s := by
        rw [gaugeTransform_mul ((hug t).1.mdifferentiable (by simp))
          (h4.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup (hug t)), hconst t s,
          ← gaugeTransform_mul (h3.1.mdifferentiable (by simp)) (h4.1.mdifferentiable (by simp))
            (ne_zero_of_mem_gaugeGroup h3), h5, gaugeTransform_one]
      rw [← h.gaugeTransform_productForm f.isFrame (mem_univ _) (hd _), gaugeTransform,
        frameDeriv_cylinderFrame_succ hd', ← h6]
      simp only [hUj]
      rfl
    rw [enorm_le_iff_norm_le, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h.norm_toForm,
      h.norm_toForm, Fin.sum_univ_succ, Fin.sum_univ_succ (n := 3)]
    have h3 : ∀ t (i : Fin 3), productForm R j A₀ i.succ (t, y) = B i y := fun t i =>
      congrFun (congrFun (hB t) i) y
    simp only [hsub, h1, h2, h3, h0, sub_zero, norm_zero]
    exact add_le_add (by simp) le_rfl
  -- slices which are close to the constant path
  have h2 {u : M → FormSpace} {μ : Measure M} :
      eLpNorm u 2 μ = (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    simp [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  have hfin : ∫⁻ x, ‖toForm (A - A₀) x‖ₑ ^ 2 ∂frameVolume e ≠ ⊤ := fun h3 => by
    refine hn.2.ne (h2.trans ?_)
    rw [h3, ENNReal.top_rpow_of_pos (by norm_num)]
  choose s hs' using fun n : ℕ => h.exists_lintegral_lt he
    ((hA.continuous_toForm_sub hA₀).enorm.measurable.pow_const 2) hfin
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  let K : CompactExhaustion M := default
  refine isGaugeEquivalent_of_tendsto he ht (fun i => (hA i).1) (fun i => (hA₀ i).1) K
    (u := fun n => U (s n)) (fun n x _ => ⟨(hU _).1.contMDiffAt.of_le (by simp), (hU _).2.1 x,
      fun g _ => (hU _).2.2 g x⟩) fun m => ?_
  obtain ⟨r, hr⟩ := (K.isCompact m).exists_bound_of_continuousOn
    (f := τ) h.contMDiff_time.continuous.continuousOn
  have h3 : ∀ n, eLpNorm (toForm (gaugeTransform e (U (s n)) A - A₀)) 2
      ((frameVolume e).restrict (K m)) ≤
        (volume (Icc (-r) r) * (n : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) := fun n => by
    rw [h2]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have h4 : Measurable fun x => ‖toForm (gaugeTransform e (U (s n)) A - A₀) x‖ₑ ^ 2 :=
      ((hA.gaugeTransform ht he (hU _)).continuous_toForm_sub hA₀).enorm.measurable.pow_const 2
    refine (lintegral_mono_set fun x hx => (abs_le.1 (hr x hx) : τ x ∈ Icc (-r) r)).trans ?_
    refine (h.setLIntegral_eq f.isFrame he measurableSet_Icc (subset_univ _)
      h.contMDiff_time.continuous.measurable h4).trans_le ?_
    refine (lintegral_mono fun t => (lintegral_mono fun y =>
      pow_le_pow_left₀ zero_le (hgt (s n) t y) 2).trans (hs' n).le).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) h3
  have h5 : Tendsto (fun n : ℕ => volume (Icc (-r) r) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    have h6 := ENNReal.Tendsto.const_mul (a := volume (Icc (-r) r))
      ENNReal.tendsto_inv_nat_nhds_zero (Or.inr measure_Icc_lt_top.ne)
    rwa [mul_zero] at h6
  have h6 := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp h5
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h6

end FurtherProofs.PropertyP
