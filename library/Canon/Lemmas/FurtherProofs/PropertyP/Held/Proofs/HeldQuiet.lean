/-
Solutions with held ends are close to the given connection far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.SliceQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldEnds
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Pairing

/-!
# Held ends are quiet

Solutions whose ends are held, and whose energy does not escape at an end, are exponentially close
to the limit there after a time which does not depend on the solution.  So the perturbation is
bounded in the square mean.

## Main results

* `FurtherProofs.PropertyP.IsHeldEnd.exists_isQuietSlice`: the slices.
* `FurtherProofs.PropertyP.IsHeldEnd.exists_isQuiet`: the end.
* `FurtherProofs.PropertyP.IsHeldEnd.exists_lintegral_le`: the perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [ConnectedSpace N]
  {G : Type*} [Group G] [Finite G] [MulAction G N] {q : G → ℍ[ℝ]}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {ρ : ℝ → ℝ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {γ : Form N} {c d : ℝ}
  {ν : Type*} {κ : ν → ℝ} {A : ν → Fin 4 → M → ℍ[ℝ]}

namespace IsHeldEnd

variable (h : IsProductPart G f.toFun e univ τ R j) (hE : IsHeldEnd P R j S ρ A₀ γ c)
  (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d)
  (hc : HasCommutingHarmonicForms f q) (hA₀ : IsConnection I q A₀)
  {l : Filter ν} (hκ0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ l (𝓝 0))
  (hA : ∀ n, A n ∈ solutionsNear he (κ n • P) A₀)
  (hsmall : ∀ θ > 0, ∃ T ≥ -c, ∀ᶠ n in l, ∀ b ≥ T,
    ∫ t in T..b, timeEnergy f (productForm R j (A n)) t ≤ θ)
include h hE ht ht' hd hl hc hA₀ hκ0 hκ hA hsmall

/-- **The slices are exponentially close to the limit** if the energy does not escape. -/
theorem exists_isQuietSlice : ∃ r > 0, ∀ ζ > 0, ∃ a₀, ∀ a ≥ a₀, ∀ᶠ n in l, ∃ w : ℝ → N → ℍ[ℝ],
    IsSmoothFamily w ∧ (∀ t, w t ∈ gaugeGroup (𝓡 3) q) ∧ ∀ t ≥ a,
      IsQuietSlice f.isFrame (productForm R j (A n)) w γ t (ζ * Real.exp (-r * (t - a))) := by
  obtain ⟨F, π, hS⟩ := hE.isHolonomyGradient.exists_gradient_eq
  obtain ⟨δ', hδ'⟩ := hE.exists_isPeak
  obtain ⟨r, hr, H⟩ := hl.exists_isQuietSlice hd hc ht' hE.isRise hE.isConnection
    (hδ'.isHighest hS hE.isConnection)
  refine ⟨r, hr, fun ζ hζ => ?_⟩
  obtain ⟨θ, hθ, κ₀, hκ₀, H⟩ := H ζ hζ
  obtain ⟨T, hT, hsmall⟩ := hsmall θ hθ
  refine ⟨T + 3, fun a ha => ?_⟩
  filter_upwards [hsmall, hκ.eventually_le_const hκ₀] with n hn hn'
  have hB := h.isConnectionOver he ht ht' (hA n).1.isConnection
  have hTa : T ≤ a - 3 := by linarith
  obtain ⟨w, hw, hwg, hq⟩ := H (κ n) ⟨hκ0 n, hn'⟩ (a - 3) _
    (hE.isHeldSolution h ht ht' hS hA₀ (hA n) (hT.le.trans hTa)) fun b hb =>
      (hB.integral_timeEnergy_mono (f := f) hTa hb le_rfl).trans (hn b (hTa.trans hb))
  refine ⟨w, hw, hwg, fun t hta => (hq t (by linarith)).mono ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hζ.le
  nlinarith

/-- **Held ends are quiet** if the energy does not escape. -/
theorem exists_isQuiet {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ t, ∀ᶠ n in l, IsQuiet he q τ {A₀} (A n) t δ := by
  obtain ⟨r, hr, H⟩ := hE.exists_isQuietSlice h ht ht' hd hl hc hA₀ hκ0 hκ hA hsmall
  obtain ⟨j₁, h₁, hj₁⟩ := h.exists_mono (isOpen_Ioi (a := (0 : ℝ))) (subset_univ _)
  obtain ⟨K, hK⟩ := h₁.isProductEnd.exists_isQuiet_of_isQuietSlice he ht' f.isFrame
    h.contMDiff_time.continuous.measurable hr
  rw [show ⇑j₁ = j from funext hj₁] at hK
  obtain ⟨a₀, H⟩ := H (δ / (K + 1)) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hE.eventually_isConstantAt
  obtain ⟨a, ha, ha0, haT⟩ : ∃ a, a₀ ≤ a ∧ 0 ≤ a ∧ T ≤ a :=
    ⟨max a₀ (max 0 T), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨a, (H a ha).mono fun n ⟨w, hw, hwg, hq⟩ => ?_⟩
  have h1 : IsQuiet he q τ {A₀} (A n) a (K * (δ / (K + 1))) :=
    hK (x := γ) (w := w) (hA n).1.isConnection (mem_singleton A₀) ha0 hw hwg
      (fun t hta => hT t (haT.trans hta.le)) fun t hta => by exact_mod_cast hq t hta.le
  refine h1.mono_right ?_
  rw [mul_div_left_comm]
  exact mul_le_of_le_one_right' (div_le_one_of_le₀ le_self_add (by positivity))

/-- **The perturbation is bounded in the square mean** if the energy does not escape. -/
theorem exists_lintegral_le : ∃ a₀ : ℝ, ∀ a ≥ a₀, ∃ D : ℝ≥0, ∀ᶠ n in l,
    ∫⁻ x in {x | a < τ x}, ‖selfDualForm (P.toFun (A n)) x‖ₑ ^ 2 ∂frameVolume e ≤ D := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  obtain ⟨r, hr, H⟩ := hE.exists_isQuietSlice h ht ht' hd hl hc hA₀ hκ0 hκ hA hsmall
  obtain ⟨δ', hδ'⟩ := hE.exists_isPeak
  obtain ⟨a₀, H⟩ := H 1 one_pos
  refine ⟨max a₀ (-c), fun a ha => ?_⟩
  set V := frameVolume f.toFun univ
  have hV : V ≠ ⊤ := measure_ne_top _ _
  set D : ℝ≥0∞ := ∫⁻ t in Ioi a, (S.majorant.bound * 3 * ‖Real.exp (-r * (t - a))‖ₑ) ^ 2 * V
  have hD : D ≠ ⊤ := by
    have h1 := ((exp_neg_integrableOn_Ioi a (mul_pos two_pos hr)).const_mul
      (Real.exp (2 * r * a))).2
    have h2 : ∀ t, (S.majorant.bound * 3 * ‖Real.exp (-r * (t - a))‖ₑ) ^ 2 * V =
        (S.majorant.bound * 3) ^ 2 * V * ‖Real.exp (2 * r * a) * Real.exp (-(2 * r) * t)‖ₑ :=
      fun t => by
        rw [← Real.exp_add, show 2 * r * a + -(2 * r) * t = -r * (t - a) + -r * (t - a) by ring,
          Real.exp_add, ← sq, enorm_pow]
        ring
    simp only [D, h2]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact ENNReal.mul_ne_top (by finiteness) h1.ne
  refine ⟨D.toNNReal, (H a ((le_max_left _ _).trans ha)).mono fun n ⟨w, hw, hwg, hq⟩ => ?_⟩
  rw [ENNReal.coe_toNNReal hD]
  have hm : Measurable fun x => ‖selfDualForm (P.toFun (A n)) x‖ₑ ^ 2 :=
    (continuous_selfDualForm fun i =>
      (P.contMDiff i (hA n).1.isConnection).continuous).enorm.measurable.pow_const 2
  refine (h.setLIntegral_eq f.isFrame he measurableSet_Ioi (subset_univ _)
    h.contMDiff_time.continuous.measurable hm).trans_le (setLIntegral_mono' measurableSet_Ioi
      fun t hta => ?_)
  have hcon : IsConnection (𝓡 3) q (timeSlice (productForm R j (A n)) t) :=
    ((h.isConnectionOver he ht ht' (hA n).1.isConnection).isConnectionPath (φ := fun _ => t)
      contDiff_const fun _ => mem_univ _).isConnection 0
  have h1 := S.lintegral_toFun_sq_le ht' (hcon.gaugeTransform ht' f.isFrame (hwg t))
    hE.isConnection (fun i y => congrFun₂ (hδ'.toFun_eq_zero hE.isConnection) i y)
    (δ := ‖Real.exp (-r * (t - a))‖₊) fun i y => ((hq t (le_of_lt hta)).norm_sub_le i y).trans
      ((one_mul _).trans_le (le_abs_self _))
  refine (lintegral_mono fun y => ?_).trans h1
  have h2 : ∀ i, ‖S.toFun (gaugeTransform f.toFun (w t) (timeSlice (productForm R j (A n)) t)) i y‖
      = ‖S.toFun (timeSlice (productForm R j (A n)) t) i y‖ := fun i => by
    rw [S.toFun_gaugeTransform ht' hcon (hwg t), norm_mul, norm_mul, norm_inv, (hwg t).2.1 y,
      inv_one, one_mul, mul_one]
  have h3 := sum_norm_selfDualTurn_sq (h.turn_mem y) fun k => P.toFun (A n) k (j (t, y))
  simp only [hE.toFun_eq _ y (hA n).1.isConnection
    (((le_max_right _ _).trans ha).trans (le_of_lt hta))] at h3
  have h4 : ‖selfDualForm (P.toFun (A n)) (j (t, y))‖ ^ 2 ≤
      ∑ i, ‖S.toFun (timeSlice (productForm R j (A n)) t) i y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    refine (le_of_eq ?_).trans (h3.symm.trans_le (Finset.sum_le_sum fun i _ => ?_))
    · simp [selfDualForm]
    · rw [norm_smul, mul_pow]
      have h5 := hE.isRise.mem_Icc t
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (by rw [Real.norm_of_nonneg h5.1]; exact h5.2))
  have h5 := ENNReal.ofReal_le_ofReal h4
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm] at h5
  refine h5.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← h2, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end IsHeldEnd

end FurtherProofs.PropertyP
