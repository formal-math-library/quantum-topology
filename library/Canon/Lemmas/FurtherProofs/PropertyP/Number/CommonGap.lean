/-
The gap of connections of bounded energy on a product of the line and a manifold with circles.
-/
import Canon.Lemmas.Analysis.ShortArc
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TemporalPath
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CircleGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.ProductGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SobolevGap

/-!
# The common gap of connections of bounded energy

Let a framed four-manifold be the product of the line and a closed connected three-manifold with
circles.  A connection of bounded energy has small curvature on the slices at most times, so twisted
functions on these slices are bounded by their covariant derivatives.  The other times are close to
such ones, hence all connections with the same bound of the energy have a common gap.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_hasGap_of_circle`: the gap.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function on the line which is bounded at most times and varies slowly is bounded in the
mean. -/
private theorem lintegral_le_of_window {a D : ℝ → ℝ≥0∞} (hD : Measurable D) {S : Set ℝ}
    (hS : MeasurableSet S) {L : ℝ≥0} (hSL : volume Sᶜ + 1 ≤ L) {C : ℝ≥0}
    (hC : ∀ s ∈ S, a s ≤ C * D s)
    (h : ∀ t : ℝ, ∀ s ∈ Icc t (t + L), a t ≤ 2 * a s + 2 * (L * ∫⁻ r in Icc t (t + L), D r)) :
    ∫⁻ t, a t ≤ (2 * C + 2 * L ^ 2) * L * ∫⁻ t, D t := by
  have h1 : ∀ t, a t ≤ (2 * C + 2 * L ^ 2) * ∫⁻ r in Icc t (t + L), D r := fun t => by
    set Q := ∫⁻ r in Icc t (t + L), D r
    have hL : volume (Icc t (t + L)) = L := by simp
    have h2 : 1 ≤ volume (Icc t (t + L) ∩ S) := by
      have h3 := measure_inter_add_sdiff (μ := volume) (Icc t (t + (L : ℝ))) hS
      have h4 : volume (Icc t (t + (L : ℝ)) \ S) ≤ volume Sᶜ := measure_mono fun x hx => hx.2
      have h5 : volume Sᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_self_add.trans hSL)
      rw [hL] at h3
      refine (ENNReal.add_le_add_iff_left h5).1 (hSL.trans ?_)
      rw [← h3, add_comm]
      exact add_le_add_left h4 _
    calc a t ≤ a t * volume (Icc t (t + L) ∩ S) := le_mul_of_one_le_right' h2
      _ = ∫⁻ _ in Icc t (t + L) ∩ S, a t := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ s in Icc t (t + L) ∩ S, (2 * (C * D s) + 2 * (L * Q)) :=
        setLIntegral_mono' (measurableSet_Icc.inter hS) fun s hs =>
          (h t s hs.1).trans (add_le_add (mul_le_mul' le_rfl (hC s hs.2)) le_rfl)
      _ ≤ ∫⁻ s in Icc t (t + L), (2 * (C * D s) + 2 * (L * Q)) :=
        lintegral_mono_set inter_subset_left
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hL,
          lintegral_const_mul _ (hD.const_mul _), lintegral_const_mul _ hD]
        ring
  set K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 ∈ Icc p.1 (p.1 + L)}.indicator fun p => D p.2
  have hK : Measurable K := (hD.comp measurable_snd).indicator
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const _)))
  have h2 : ∀ t : ℝ, ∫⁻ r in Icc t (t + L), D r = ∫⁻ r, K (t, r) := fun t => by
    rw [← lintegral_indicator measurableSet_Icc]
    rfl
  have h3 : ∀ r : ℝ, ∫⁻ t, K (t, r) = L * D r := fun r => by
    have h4 : ∀ t, K (t, r) = (Icc (r - L) r).indicator (fun _ => D r) t := fun t => by
      have h5 : (t, r) ∈ {p : ℝ × ℝ | p.2 ∈ Icc p.1 (p.1 + L)} ↔ t ∈ Icc (r - L) r := by
        simp only [mem_ofPred_eq, mem_Icc, sub_le_iff_le_add]
        exact and_comm
      by_cases h6 : t ∈ Icc (r - (L : ℝ)) r
      · exact (indicator_of_mem (h5.2 h6) _).trans (indicator_of_mem h6 fun _ => D r).symm
      · exact (indicator_of_notMem (h5.not.2 h6) _).trans (indicator_of_notMem h6 fun _ => D r).symm
    simp only [h4]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, mul_comm]
    simp
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ (by finiteness), mul_assoc]
  simp only [h2]
  rw [lintegral_lintegral_swap (f := fun t r => K (t, r)) hK.aemeasurable]
  simp only [h3]
  rw [lintegral_const_mul _ hD]

/-- The length of a function changes at most as fast as its derivative allows. -/
private theorem norm_le_norm_add_integral {V : Type*} [NormedAddCommGroup V] {w : ℝ → V}
    {z : ℝ → ℝ} (hw : Differentiable ℝ fun r => ‖w r‖ ^ 2) (hz : Continuous z) (hz0 : ∀ r, 0 ≤ z r)
    (hd : ∀ r, |deriv (fun r => ‖w r‖ ^ 2) r| ≤ 2 * ‖w r‖ * z r) {a b : ℝ} (hab : a ≤ b) :
    ‖w a‖ ≤ ‖w b‖ + ∫ r in a..b, z r := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h0 : ∀ r, 0 < ‖w r‖ ^ 2 + η ^ 2 := fun r => by positivity
  have h1 : ∀ r, HasDerivAt (fun r => √(‖w r‖ ^ 2 + η ^ 2))
      (deriv (fun r => ‖w r‖ ^ 2) r / (2 * √(‖w r‖ ^ 2 + η ^ 2))) r := fun r =>
    ((hw r).hasDerivAt.add_const _).sqrt (h0 r).ne'
  have h2 : ∀ r, ‖w r‖ ≤ √(‖w r‖ ^ 2 + η ^ 2) := fun r =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg η))
  have h3 := norm_sub_le_integral_of_norm_deriv_le_of_le (B := z) hab
    (fun r _ => (h1 r).continuousAt.continuousWithinAt)
    (fun r _ => (h1 r).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun r _ => by
      rw [(h1 r).deriv, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 (h0 r)))]
      refine (hd r).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (h2 r) (hz0 r)]) (hz.intervalIntegrable _ _)
  have h4 : √(‖w b‖ ^ 2 + η ^ 2) ≤ ‖w b‖ + η := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [norm_nonneg (w b)]⟩
  rw [Real.norm_eq_abs] at h3
  linarith [h2 a, neg_abs_le (√(‖w b‖ ^ 2 + η ^ 2) - √(‖w a‖ ^ 2 + η ^ 2))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A : Fin 4 → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]}

namespace IsProductPart

variable (h : IsProductPart G f e univ τ R j)
include h

/-- **Derivatives along the time.** -/
theorem deriv_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V} {t : ℝ} {y : N}
    (hg : MDifferentiableAt I 𝓘(ℝ, V) g (j (t, y))) :
    deriv (fun s => g (j (s, y))) t = ∑ k, R y 0 k • frameDeriv e k g (j (t, y)) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) (fun p => g (j p)) (t, y) :=
    hg.comp (t, y) ((h.contMDiffAt (p := (t, y)) (mem_univ _)).mdifferentiableAt (by simp))
  have h2 := frameDeriv_cylinderFrame_zero (f := f) h1
  rw [← h2, frameDeriv, cylinderFrame_eq_sum h.turn_mem, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  exact congrArg (R y 0 k • ·) (h.frameDeriv_comp (p := (t, y)) (mem_univ _) hg k)

variable [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
include he

/-- The length of a function changes along the time at most as fast as its covariant derivative
allows. -/
theorem norm_le_norm_add_integral (hA : IsConnection I q A) (hφ : IsTwistedTest I q φ) (y : N)
    {s t : ℝ} (hst : s ≤ t) : ‖φ (j (s, y))‖ ≤
      ‖φ (j (t, y))‖ + ∫ r in s..t, ‖covForm e A φ (j (r, y))‖ := by
  have hl := hφ.isLengthBound (e := e) hA
  have hj : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun r => j (r, y) := fun r =>
    (h.contMDiffAt (p := (r, y)) (mem_univ _)).comp r (contMDiffAt_id.prodMk contMDiffAt_const)
  refine _root_.FurtherProofs.PropertyP.norm_le_norm_add_integral (w := fun r => φ (j (r, y)))
    (z := fun r => ‖covForm e A φ (j (r, y))‖) ?_ ?_ (fun r => norm_nonneg _) (fun r => ?_) hst
  · exact ((hl.contMDiff.comp hj).contDiff.differentiable (by simp))
  · exact ((continuous_covForm he (fun i => (hA i).1.continuous) hφ.contMDiff).comp
      hj.continuous).norm
  · rw [h.deriv_slice (hl.contMDiff.mdifferentiableAt (by simp))]
    set x := j (r, y)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ k, |R y 0 k • frameDeriv e k (fun x => ‖φ x‖ ^ 2) x| ≤
        2 * ‖φ x‖ * (|R y 0 k| * ‖covForm e A φ x k‖) := fun k => by
      rw [smul_eq_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_left (hl.abs_frameDeriv_le k x) (abs_nonneg _)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    have h2 : ∑ k, |R y 0 k| ^ 2 = 1 := (Finset.sum_congr rfl fun k _ => by
      rw [sq_abs, sq]).trans ((sum_row_mul_row (h.turn_mem y) 0 0).trans (if_pos rfl))
    rw [h2, one_mul, PiLp.norm_sq_eq_of_L2]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] (hf : IsLocalFrameOn J E' ∞ f univ)

/-- The curvature on the slices is bounded by the density of the energy. -/
theorem sum_curvature_slice_le (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (t : ℝ) (y : N) :
    ∑ i, ∑ k, ‖curvature hf (fun i y => productForm R j A i.succ (t, y)) k i y‖ ^ 2 ≤
      2 * energyDensity he A (j (t, y)) := by
  have h1 := h.energyDensity_productForm hf he (p := (t, y)) (mem_univ _)
    fun i => (hA i).mdifferentiableAt (by simp)
  have h2 : ∀ i k, curvature hf (fun i y => productForm R j A i.succ (t, y)) k i y =
      curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) k.succ i.succ (t, y) :=
    fun i k => (curvature_cylinderFrame_succ_succ hf (fun i p =>
      h.contMDiffAt_productForm (mem_univ _) hA i) k i t y).symm
  rw [← h1]
  set F := curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A)
  have h3 : ∀ i k : Fin 4, ‖F i k (t, y)‖ = ‖F k i (t, y)‖ := fun i k => by
    rw [show F i k (t, y) = -F k i (t, y) from curvature_swap _ _ i k _, norm_neg]
  have h4 : ∀ i : Fin 4, F i i (t, y) = 0 := fun i => by
    have h5 : F i i (t, y) + F i i (t, y) = 0 := add_eq_zero_iff_eq_neg.2 (curvature_swap _ _ i i _)
    rw [← two_smul ℝ] at h5
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  simp only [h2, Fin.sum_univ_three, h4, norm_zero, h3 (Fin.succ 1) (Fin.succ 0),
    h3 (Fin.succ 2) (Fin.succ 1), h3 (Fin.succ 0) (Fin.succ 2), energyDensity]
  change _ ≤ 2 * (‖F 0 (Fin.succ 0) (t, y)‖ ^ 2 + ‖F (Fin.succ 1) (Fin.succ 2) (t, y)‖ ^ 2 +
    (‖F 0 (Fin.succ 1) (t, y)‖ ^ 2 + ‖F (Fin.succ 2) (Fin.succ 0) (t, y)‖ ^ 2) +
      (‖F 0 (Fin.succ 2) (t, y)‖ ^ 2 + ‖F (Fin.succ 0) (Fin.succ 1) (t, y)‖ ^ 2))
  linarith [sq_nonneg ‖F 0 (Fin.succ 0) (t, y)‖, sq_nonneg ‖F 0 (Fin.succ 1) (t, y)‖,
    sq_nonneg ‖F 0 (Fin.succ 2) (t, y)‖]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]

/-- **The common gap** of all connections with the same bound of the energy, if there is one for
connections of small curvature on the slices. -/
theorem exists_hasGap_of_energy (ht : IsTwist e q) (ht' : IsTwist f q) {ε C : ℝ≥0} (hε : 0 < ε)
    (hC : ∀ B, IsConnection J q B →
      ∫⁻ y, ∑ i, ∑ k, ‖curvature hf B k i y‖ₑ ^ 2 ∂frameVolume f ≤ ε → ∀ g, IsTwistedTest J q g →
        ∫⁻ y, ‖g y‖ₑ ^ 2 ∂frameVolume f ≤
          C * ∫⁻ y, ∑ i, ‖covDeriv f B g i y‖ₑ ^ 2 ∂frameVolume f) (b : ℝ) :
    ∃ C₀ : ℝ≥0, ∀ A, IsConnection I q A → Integrable (energyDensity he A) (frameVolume e) →
      ∫ x, energyDensity he A x ∂frameVolume e ≤ b → HasGap (I := I) e q A C₀ := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  set ν := frameVolume f
  have hj : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ j := fun p => h.contMDiffAt (mem_univ _)
  have hτ : Measurable τ := by
    have h1 := h.contMDiffOn_time
    rw [preimage_univ, contMDiffOn_univ] at h1
    exact h1.continuous.measurable
  set L : ℝ≥0 := 2 * b.toNNReal / ε + 1
  refine ⟨NNReal.sqrt ((2 * C + 2 * L ^ 2) * L), fun A hA hi hb φ hφ => ?_⟩
  have hcA := continuous_covForm he (fun i => (hA i).1.continuous) hφ.contMDiff
  have hEc := hA.continuous_energyDensity (he := he)
  have hlin : ∀ {F : M → ℝ≥0∞}, Measurable F →
      Measurable (fun t => ∫⁻ y, F (j (t, y)) ∂ν) ∧
        ∫⁻ x, F x ∂frameVolume e = ∫⁻ t, ∫⁻ y, F (j (t, y)) ∂ν := fun {F} hF => by
    refine ⟨(hF.comp hj.continuous.measurable).lintegral_prod_right', ?_⟩
    simpa using h.setLIntegral_eq hf he MeasurableSet.univ subset_rfl hτ hF
  set a : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ‖φ (j (t, y))‖ₑ ^ 2 ∂ν
  set D : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ‖covForm e A φ (j (t, y))‖ₑ ^ 2 ∂ν
  set K : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ENNReal.ofReal (energyDensity he A (j (t, y))) ∂ν
  obtain ⟨hDm, hD⟩ := hlin (hcA.enorm.measurable.pow_const 2)
  obtain ⟨-, ha⟩ := hlin (hφ.contMDiff.continuous.enorm.measurable.pow_const 2)
  obtain ⟨hKm, hK⟩ := hlin hEc.measurable.ennreal_ofReal
  -- the energy is small at most times
  have hSL : volume {t | 2 * K t ≤ ε}ᶜ + 1 ≤ L := by
    have h1 := mul_meas_ge_le_lintegral (μ := volume) (hKm.const_mul 2) ε
    rw [lintegral_const_mul _ hKm, ← hK, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ (energyDensity_nonneg he A))] at h1
    have h2 : volume {t | 2 * K t ≤ ε}ᶜ ≤ 2 * b.toNNReal / ε := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hε.ne'))
        (Or.inl ENNReal.coe_ne_top), mul_comm]
      have h3 : {t | 2 * K t ≤ ε}ᶜ ⊆ {t | ε ≤ 2 * K t} := fun t ht => by
        rw [mem_compl_iff, mem_ofPred_eq, not_le] at ht
        exact ht.le
      exact (mul_le_mul' le_rfl (measure_mono h3)).trans
        (h1.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hb)))
    refine (add_le_add h2 le_rfl).trans_eq ?_
    simp only [L, ENNReal.coe_add, ENNReal.coe_div hε.ne', ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.coe_one]
  have hgood : ∀ s ∈ {t | 2 * K t ≤ ε}, a s ≤ C * D s := fun s hs => by
    have hjs : ContMDiff J I ∞ fun y => j (s, y) := hj.comp (contMDiff_const.prodMk contMDiff_id)
    refine (hC _ ((h.isConnectionPath he ht ht' hA contDiff_id fun _ => mem_univ _).isConnection s)
      ?_ (fun y => φ (j (s, y))) ⟨hφ.contMDiff.comp hjs, HasCompactSupport.of_compactSpace _,
        fun y => hφ.re_eq_zero _, fun g y => ?_⟩).trans (mul_le_mul' le_rfl
          (lintegral_mono fun y => ?_))
    · refine (lintegral_mono fun y => ?_).trans ((lintegral_const_mul 2
        (hEc.measurable.ennreal_ofReal.comp hjs.continuous.measurable)).trans_le hs)
      simp only [← ofReal_sum_norm_sq]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      refine (ENNReal.ofReal_le_ofReal
        (h.sum_curvature_slice_le he hf (fun i => (hA i).1) s y)).trans_eq ?_
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      rfl
    · simp only [h.smul g s y (mem_univ _)]
      exact hφ.isTwisted g _
    · rw [← ofReal_sum_norm_sq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Finset.sum_le_sum fun i _ => le_of_eq (congrArg (fun z : ℍ[ℝ] => ‖z‖ ^ 2)
        (h.covDeriv_slice (mem_univ _) A (hφ.contMDiff.mdifferentiableAt (by simp)) i))).trans ?_
      rw [← norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3)]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hwin : ∀ t : ℝ, ∀ s ∈ Icc t (t + L),
      a t ≤ 2 * a s + 2 * (L * ∫⁻ r in Icc t (t + L), D r) := fun t s hs => by
    have hz : Measurable fun p : N × ℝ => ‖covForm e A φ (j (p.2, p.1))‖ₑ :=
      hcA.enorm.measurable.comp (hj.continuous.comp continuous_swap).measurable
    have h1 : ∀ y, ‖φ (j (t, y))‖ₑ ^ 2 ≤ 2 * ‖φ (j (s, y))‖ₑ ^ 2 +
        2 * (L * ∫⁻ r in Icc t (t + L), ‖covForm e A φ (j (r, y))‖ₑ ^ 2) := fun y => by
      have h2 := ENNReal.ofReal_le_ofReal (h.norm_le_norm_add_integral he hA hφ y hs.1)
      have h3 : ENNReal.ofReal (∫ r in t..s, ‖covForm e A φ (j (r, y))‖) ≤
          ∫⁻ r in Icc t (t + L), ‖covForm e A φ (j (r, y))‖ₑ := by
        rw [intervalIntegral.integral_of_le hs.1]
        refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans ?_)
        simp only [enorm_norm]
        exact lintegral_mono_set fun r hr => ⟨hr.1.le, hr.2.trans hs.2⟩
      rw [ENNReal.ofReal_add (norm_nonneg _) (intervalIntegral.integral_nonneg hs.1 fun r _ =>
        norm_nonneg _), ofReal_norm, ofReal_norm] at h2
      have h4 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖φ (j (s, y))‖ₑ
        (∫⁻ r in Icc t (t + L), ‖covForm e A φ (j (r, y))‖ₑ) one_le_two
      have h5 := Analysis.ShortArc.sq_lintegral_le (volume.restrict (Icc t (t + L)))
        (f := fun r => ‖covForm e A φ (j (r, y))‖ₑ) (hz.comp measurable_prodMk_left).aemeasurable
      rw [Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.ofReal_coe_nnreal] at h5
      norm_num at h4
      refine (pow_le_pow_left' (h2.trans (add_le_add le_rfl h3)) 2).trans (h4.trans ?_)
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul' le_rfl h5)
    refine (lintegral_mono h1).trans_eq ?_
    have h2 : Measurable fun y => ‖φ (j (s, y))‖ₑ ^ 2 :=
      (hφ.contMDiff.continuous.comp (hj.continuous.comp
        (Continuous.prodMk_right s))).enorm.measurable.pow_const 2
    rw [lintegral_add_left (h2.const_mul 2), lintegral_const_mul _ h2,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      lintegral_lintegral_swap (f := fun y r => ‖covForm e A φ (j (r, y))‖ₑ ^ 2)
        (hz.pow_const 2).aemeasurable]
  have h1 := lintegral_le_of_window hDm (measurableSet_le (hKm.const_mul 2) measurable_const) hSL
    hgood hwin
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  have h2 := eLpNorm_pow_eq_lintegral φ (frameVolume e) 2
  have h3 := eLpNorm_pow_eq_lintegral (covForm e A φ) (frameVolume e) 2
  rw [Nat.cast_ofNat] at h2 h3
  rw [mul_pow, h2, h3, ha, hD, ← ENNReal.coe_pow, NNReal.sq_sqrt]
  exact_mod_cast h1

include hf in
/-- **The common gap on a cylinder over a manifold with circles.** -/
theorem exists_hasGap_of_circle [ConnectedSpace N] (ht : IsTwist e q) (ht' : IsTwist f q)
    {c : Fin 3 → N → ℝ} {g k : G} {Θ : ℝ → N → N} (hΘ : IsFrameCircle f c g Θ)
    (hg : q k * q g = -(q g * q k)) (b : ℝ) :
    ∃ C₀ : ℝ≥0, ∀ A, IsConnection I q A → Integrable (energyDensity he A) (frameVolume e) →
      ∫ x, energyDensity he A x ∂frameVolume e ≤ b → HasGap (I := I) e q A C₀ := by
  obtain ⟨ε, C, hε, hC⟩ := hΘ.exists_lintegral_le hf ht' hg
  exact h.exists_hasGap_of_energy he hf ht ht' hε hC b

end IsProductPart

end FurtherProofs.PropertyP
