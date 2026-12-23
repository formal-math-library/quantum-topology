/-
On torus ends the compactness theorem has what it needs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EndCut
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietPart
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.BoundedGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TimeLaw
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Gap

/-!
# Torus ends are quiet

On the torus ends of a framed four-manifold whose twist has no invariants, solutions with little
energy are exponentially close to one of finitely many flat models and can be cut off, and
connections near the models have a gap and a bounded transform.

## Main results

* `FurtherProofs.PropertyP.IsModelSystem.isQuietPart`: torus ends are quiet.
* `FurtherProofs.PropertyP.IsEndSystem.exists_hasQuietEnds`: manifolds with torus ends only.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A form whose components are bounded. -/
private theorem norm_le_two_mul {a : FormSpace} {c : ℝ} (h : ∀ i, ‖a i‖ ≤ c) : ‖a‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq ?_
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}

/-- Parts of the energy. -/
private theorem setIntegral_energyDensity_le {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    {S Z : Set M} {ε : ℝ≥0}
    (h : ∫⁻ x in S, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ ε) (hZ : Z ⊆ S) :
    ∫ x in Z, energyDensity he A x ∂frameVolume e ≤ ε := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => energyDensity_nonneg he A x)
    hA.continuous_energyDensity.aestronglyMeasurable]
  exact ENNReal.toReal_le_coe_of_le_coe ((lintegral_mono_set hZ).trans h)

variable [T2Space M] {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G}
  {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}

/-- Connections whose curvature decays exponentially with the distance from two times are close to
the models. -/
theorem IsModelSystem.exists_isQuiet (h𝓑 : IsModelSystem Φ he q 𝓑) (h : IsTorusTime τ Φ) {r : ℝ}
    (hr : 0 < r) : ∃ η : ℝ≥0 → ℝ, Monotone η ∧ (∀ δ, 0 < δ → 0 < η δ) ∧
      ∀ (A : Fin 4 → M → ℍ[ℝ]) (t c : ℝ) (δ : ℝ≥0), IsConnection I q A → 1 ≤ t → 0 < δ →
        (∀ x, t < τ x → √(energyDensity he A x) ≤
          η δ * (Real.exp (-r * |τ x - t|) + Real.exp (-r * |τ x - c|))) →
        IsQuiet he q τ 𝓑 A t δ := by
  obtain ⟨m, hm, C, hC⟩ := h𝓑.exists_near_of_time h
  obtain ⟨V, hV⟩ := h.exists_map_restrict_le he
  have hτ : Measurable τ := h.contMDiff.continuous.measurable
  obtain ⟨K, hK⟩ := exists_eLpNorm_exp_le hτ hV hr two_ne_zero ENNReal.ofNat_ne_top
  obtain ⟨K', hK'⟩ := exists_eLpNorm_exp_le hτ hV hr four_ne_zero ENNReal.ofNat_ne_top
  have hp : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), ∀ s, eLpNorm (fun x => Real.exp (-r * |τ x - s|)) p
      ((frameVolume e).restrict {x | 0 < τ x}) ≤ (K + K' : ℝ≥0) := by
    rintro p (rfl | rfl) s
    · exact (hK s).trans (by simp)
    · exact (hK' s).trans (by simp)
  have hexp : ∀ s t : ℝ, Real.exp (-r * |s - t|) ≤ 1 := fun s t =>
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (s - t)])
  have hD : 0 < 2 + 4 * |C| * (1 + (K + K')) := by positivity
  refine ⟨fun δ => min (m / 2) (δ / (2 + 4 * |C| * (1 + (K + K')))), fun δ δ' hδ =>
    min_le_min le_rfl (div_le_div_of_nonneg_right hδ hD.le), fun δ hδ => by positivity,
    fun A t c δ hA ht hδ hAt => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η, η = min (m / 2) (δ / (2 + 4 * |C| * (1 + (K + K')))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hηm : η * 2 ≤ m := (le_div_iff₀ two_pos).1 (hη ▸ min_le_left _ _)
  have hηδ : η * (2 + 4 * |C| * (1 + (K + K'))) ≤ δ := (le_div_iff₀ hD).1 (hη ▸ min_le_right _ _)
  have hCK : 0 ≤ 4 * |C| * (K + K') * η := by positivity
  have hCη : 0 ≤ 4 * |C| * η := by positivity
  simp only [← hη] at hAt
  set ρ : ℝ → ℝ := fun s => Real.exp (-r * |s - t|) + Real.exp (-r * |s - c|) with hρ
  have h1 : ∀ s : ℝ, ρ s ≤ 2 := fun s => by
    linarith [hexp s t, hexp s c]
  have h2 : ∀ x, t < τ x → √(energyDensity he A x) ≤ η * 2 := fun x hx =>
    (hAt x hx).trans (mul_le_mul_of_nonneg_left (h1 _) hη0.le)
  obtain ⟨B, hB, w, hw, hw1, hwB⟩ := hC A (Ioi t) (fun s => η * ρ s) hA isOpen_Ioi ordConnected_Ioi
    nonempty_Ioi (Ioi_subset_Ioi ht) fun x hx => ⟨(h2 x hx).trans hηm, hAt x hx⟩
  have h3 : ∀ x, t < τ x → ‖toForm (gaugeTransform e w A - B) x‖ ≤ 2 * |C| * η * ρ (τ x) :=
    fun x hx => by
      have h5 : 0 ≤ η * ρ (τ x) := by positivity
      refine (norm_le_two_mul (c := |C| * (η * ρ (τ x))) fun i => ?_).trans_eq (by ring)
      exact ((hwB x hx).2 i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h5)
  have h4 : ∀ x, t < τ x → ‖toForm (gaugeTransform e w A - B) x‖ ≤ δ := fun x hx => by
    have h5 := mul_le_mul_of_nonneg_left (h1 (τ x)) (show 0 ≤ 2 * |C| * η by positivity)
    linarith [h3 x hx]
  refine ⟨fun x hx => (h2 x hx).trans ?_, B, hB, w, hw, fun x hx => ⟨(hwB x hx).1, hw1 x, h4 x hx⟩,
    fun p hp' => ?_⟩
  · linarith
  · have hp1 : 1 ≤ p := by rcases hp' with rfl | rfl <;> norm_num
    set f : ℝ → M → ℝ := fun s x => Real.exp (-r * |τ x - s|)
    have hf : ∀ s, AEStronglyMeasurable (f s) ((frameVolume e).restrict {x | 0 < τ x}) := fun s =>
      Measurable.aestronglyMeasurable (by fun_prop)
    calc eLpNorm (toForm (gaugeTransform e w A - B)) p ((frameVolume e).restrict {x | t < τ x})
        ≤ eLpNorm ((2 * |C| * η) • (f t + f c)) p ((frameVolume e).restrict {x | t < τ x}) :=
          eLpNorm_mono_ae_real (ae_restrict_of_forall_mem (measurableSet_lt measurable_const hτ) h3)
      _ ≤ eLpNorm ((2 * |C| * η) • (f t + f c)) p ((frameVolume e).restrict {x | 0 < τ x}) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono_set _ fun x hx =>
            (one_pos.trans_le ht).trans hx)
      _ ≤ ENNReal.ofReal (2 * |C| * η) * ((K + K' : ℝ≥0) + (K + K' : ℝ≥0)) := by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
          exact mul_le_mul' le_rfl ((eLpNorm_add_le (hf t) (hf c) hp1).trans
            (add_le_add (hp p hp' t) (hp p hp' c)))
      _ ≤ δ := by
          rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          linarith

variable [BoundarylessManifold I M]

/-- Solutions with little energy on the ends are close to the models after some time. -/
theorem IsModelSystem.exists_isQuiet_of_energy (h𝓑 : IsModelSystem Φ he q 𝓑) (h : IsTorusTime τ Φ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) {R : ℝ} (hR : P.support ⊆ {x | τ x ≤ R}) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ δ : ℝ≥0, 0 < δ → ∃ T : ℝ,
      ∀ (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ), IsConnection I q A → T ≤ t →
        (∀ x, t - T < τ x → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) →
        ∫⁻ x in {x | t - T < τ x}, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ ε →
        IsQuiet he q τ 𝓑 A t δ := by
  obtain ⟨ε, hε, r, hr, C, hC⟩ := h.exists_energyDensity_le_exp he ht hq one_pos
  obtain ⟨η, -, hη, hquiet⟩ := h𝓑.exists_isQuiet h hr
  refine ⟨⟨ε, hε.le⟩, hε, fun δ hδ => ?_⟩
  have hlim : Tendsto (fun T : ℝ => C * Real.exp (-r * (T / 2))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp ((tendsto_id.atTop_div_const two_pos).const_mul_atTop_of_neg
      (neg_lt_zero.2 hr))).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨T, hT, hT1⟩ := ((hlim.eventually_le_const (hη δ hδ)).and
    (eventually_ge_atTop (max 10 (2 * (R + 5))))).exists
  have hT2 := (le_max_left _ _).trans hT1
  have hT3 := (le_max_right _ _).trans hT1
  refine ⟨T, fun A t hA htT h0 hen => hquiet A t t δ hA (by linarith) hδ fun x hx => ?_⟩
  refine (hC A (t - T / 2) hA (by linarith) (fun y hy i => ?_) (fun s hs =>
    setIntegral_energyDensity_le hA hen fun y hy => ?_) x (by linarith)).2.trans ?_
  · have h1 := h0 y (by linarith) i
    rwa [P.eq_zero i fun hy' => by linarith [show τ y ≤ R from hR hy'], add_zero] at h1
  · show t - T < τ y
    linarith [show s - 1 ≤ τ y from hy.1]
  · rw [abs_of_pos (sub_pos.2 hx), show -r * (τ x - (t - T / 2)) =
      -r * (T / 2) + -r * (τ x - t) by ring, Real.exp_add, ← mul_assoc]
    have h2 := Real.exp_pos (-r * (τ x - t))
    linarith [mul_le_mul_of_nonneg_right hT h2.le, mul_pos (hη δ hδ) h2]

/-- Solutions with little energy between two times are cut off at the second one. -/
theorem IsModelSystem.exists_isCut (h𝓑 : IsModelSystem Φ he q 𝓑) (h : IsTorusTime τ Φ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) {R : ℝ} (hP : P.HasDomain {x | τ x ≤ R})
    (hR : P.support ⊆ {x | τ x ≤ R}) : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ T : ℝ≥0 → ℝ, ∀ η : ℝ≥0, 0 < η →
      ∀ (A : Fin 4 → M → ℍ[ℝ]) (t c : ℝ), IsConnection I q A → 0 ≤ t → t + T η ≤ c →
        (∀ x, t < τ x → τ x < c + T η → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) →
        ∫⁻ x in {x | t < τ x ∧ τ x < c + T η}, ENNReal.ofReal (energyDensity he A x)
          ∂frameVolume e ≤ ε →
        ∃ A' : Fin 4 → M → ℍ[ℝ], IsCut he P A A' {x | c ≤ τ x} η ∧
          (∀ δ, η ≤ δ → IsQuiet he q τ 𝓑 A' (t + T δ) δ) ∧
          ∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0 := by
  obtain ⟨m, C, hm, hC⟩ := h.exists_isCut he ht hq hP hR
  obtain ⟨ε, hε, r, hr, D, hD⟩ := h.exists_energyDensity_le he ht hq one_pos
  obtain ⟨κ, hκ, hκ0, hquiet⟩ := h𝓑.exists_isQuiet h hr
  -- late times
  set R₁ := max R 0 + 5
  have hR₁ : 5 ≤ R₁ := by linarith [le_max_right R 0]
  have hR₂ : R + 5 ≤ R₁ := by linarith [le_max_left R 0]
  set D' := |D| * Real.exp (r * R₁)
  set X := D' * (2 * Real.exp (2 * r)) * (1 + |C|)
  have hlim : Tendsto (fun T : ℝ => X * Real.exp (-r * T)) atTop (𝓝 (X * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hr))).const_mul X
  rw [mul_zero] at hlim
  have hT : ∀ δ : ℝ≥0, 0 < δ → ∃ T, X * Real.exp (-r * T) ≤
      min (κ δ * Real.exp (-r)) (min m δ) ∧ R₁ + 2 ≤ T := fun δ hδ => by
    have h1 := hκ0 δ hδ
    exact ((hlim.eventually_le_const (by positivity)).and (eventually_ge_atTop _)).exists
  choose! T hTX hTR using hT
  refine ⟨⟨ε, hε.le⟩, hε, T, fun η hη A t c hA ht0 hc h0 hen => ?_⟩
  have hT := hTR η hη
  have hD' : 0 ≤ D' := by positivity
  have hXη := hTX η hη
  -- the curvature between the times
  have h1 : ∀ x, t + R₁ ≤ τ x → τ x ≤ c + 2 → √(energyDensity he A x) ≤
      D' * (Real.exp (-r * (τ x - t)) + Real.exp (-r * T η) * Real.exp (-r * (c - τ x))) :=
    fun x hx hx' => by
    refine (hD A (t + R₁) (c + T η - R₁) hA (by linarith) (fun y hy i => ?_) (fun s hs =>
      setIntegral_energyDensity_le hA hen fun y hy => ?_) x ⟨by linarith, by linarith⟩).2.trans ?_
    · have h1 := h0 y (by linarith [hy.1]) (by linarith [hy.2]) i
      rwa [P.eq_zero i fun hy' => by linarith [show τ y ≤ R from hR hy', hy.1], add_zero] at h1
    · constructor
      · linarith [hs.1, hy.1]
      · linarith [hs.2, hy.2]
    · rw [show -r * (τ x - (t + R₁)) = r * R₁ + -r * (τ x - t) by ring,
        show -r * (c + T η - R₁ - τ x) = r * R₁ + (-r * T η + -r * (c - τ x)) by ring, Real.exp_add,
        Real.exp_add (r * R₁), Real.exp_add, ← mul_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D)
        (Real.exp_pos _).le) (by positivity)
  set w := Real.exp (-r * T η) with hw
  have hw0 : 0 < w := Real.exp_pos _
  set ρ := D' * (2 * Real.exp (2 * r)) * w
  have hρ : 0 ≤ ρ := by positivity
  have hρC : 0 ≤ ρ * |C| := by positivity
  have hρX : ρ * (1 + |C|) = X * w := by ring
  have hκη : X * w ≤ κ η * Real.exp (-r) := hXη.trans (min_le_left _ _)
  obtain ⟨A', hA', hAC, hA0⟩ := hC A c ρ hA (by linarith) (by linarith)
    (by linarith [hXη.trans ((min_le_right _ _).trans (min_le_left _ _))]) fun x hx => by
      refine (h1 x (by linarith [hx.1]) hx.2.le).trans ((mul_le_mul_of_nonneg_left (add_le_add
        (Real.exp_le_exp.2 (?_ : _ ≤ 2 * r + -r * T η)) (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (?_ : _ ≤ 2 * r)) hw0.le)) hD').trans_eq ?_)
      · nlinarith [hx.1]
      · nlinarith [hx.2]
      · rw [Real.exp_add]
        ring
  have hAb : ∀ x, c ≤ τ x → √(energyDensity he A' x) ≤ ρ * |C| := fun x hx =>
    (hAC x hx).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hρ).trans_eq (mul_comm _ _))
  refine ⟨A', hA'.mono ?_, fun δ hδ => ?_, max R (c + 1), fun x hx i => ?_⟩
  · refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_coe_nnreal (p := η))
    nlinarith [hXη.trans ((min_le_right _ _).trans (min_le_right _ _)), le_abs_self C]
  · have hδ0 := hη.trans_le hδ
    have hTδ := hTR δ hδ0
    have hκδ := mul_le_mul_of_nonneg_right (hκ hδ) (Real.exp_pos (-r)).le
    have hκδ0 := hκ0 δ hδ0
    have hκ1 : κ δ * Real.exp (-r) ≤ κ δ :=
      mul_le_of_le_one_right hκδ0.le (Real.exp_le_one_iff.2 (by linarith))
    have hD'X : D' ≤ X := by
      rw [show X = D' * (2 * Real.exp (2 * r) * (1 + |C|)) by ring]
      refine le_mul_of_one_le_right hD' (one_le_mul_of_one_le_of_one_le ?_ (by simp))
      linarith [Real.one_le_exp (show 0 ≤ 2 * r by positivity)]
    refine hquiet A' (t + T δ) c δ hA'.isConnection (by linarith) hδ0 fun x hx => ?_
    have h2 := Real.exp_pos (-r * |τ x - (t + T δ)|)
    rcases lt_or_ge (τ x) c with hxc | hxc
    · rw [hA'.energyDensity_eq hA (show x ∉ {x | c ≤ τ x} from not_le.2 hxc),
        abs_of_pos (sub_pos.2 hx), abs_sub_comm, abs_of_pos (sub_pos.2 hxc)]
      refine (h1 x (by linarith) (by linarith)).trans ?_
      rw [show -r * (τ x - t) = -r * T δ + -r * (τ x - (t + T δ)) by ring, Real.exp_add, mul_add,
        mul_add, ← mul_assoc, ← mul_assoc]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      · exact (mul_le_mul_of_nonneg_right hD'X (Real.exp_pos _).le).trans
          ((hTX δ hδ0).trans ((min_le_left _ _).trans hκ1))
      · linarith [mul_le_mul_of_nonneg_right hD'X hw0.le]
    · rcases lt_or_ge (τ x) (c + 1) with hxc1 | hxc1
      · refine (hAb x hxc).trans ((show ρ * |C| ≤ κ δ * Real.exp (-r) by linarith).trans
          (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_left h2.le))
            hκδ0.le))
        rw [abs_of_nonneg (sub_nonneg.2 hxc)]
        nlinarith
      · rw [hA0 x hxc1, Real.sqrt_zero]
        positivity
  · have h2 := norm_selfDualForm_selfDualCurvature_le he A' x
    rw [hA0 x ((le_max_right _ _).trans hx.le), Real.sqrt_zero, mul_zero, norm_le_zero_iff] at h2
    rw [P.eq_zero i fun hx' => not_lt.2 (hR hx') ((le_max_left _ _).trans_lt hx), add_zero]
    exact congrArg (fun a : FormSpace => a i.succ) h2

/-- **Torus ends are quiet**, whatever the other ends of the manifold are. -/
theorem IsModelSystem.isQuietPart (h𝓑 : IsModelSystem Φ he q 𝓑) (h : IsTorusTime τ Φ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) {R : ℝ} (hP : P.HasDomain {x | τ x ≤ R})
    (hR : P.support ⊆ {x | τ x ≤ R}) : IsQuietPart he P τ 𝓑 where
  finite := h𝓑.finite
  continuous B hB i := by
    obtain ⟨σ, v, hv⟩ := h𝓑.exists_isFlatModel B hB
    exact (hv.isConnection i).1.continuous
  exists_norm_le B hB := by
    obtain ⟨σ, v, hv⟩ := h𝓑.exists_isFlatModel B hB
    exact (hv.exists_norm_le h).imp fun K hK i x hx => hK i x hx.le
  exists_toFun_eq _ := ⟨R, fun A A' u _ _ _ _ x hx i => by
    have hx' : x ∉ P.support := fun hx' => not_lt.2 (hR hx') hx
    rw [P.eq_zero i hx', P.eq_zero i hx', mul_zero, zero_mul]⟩
  exists_isQuiet := h𝓑.exists_isQuiet_of_energy h ht hq hR
  exists_isCut := h𝓑.exists_isCut h ht hq hP hR
  exists_eLpNorm_le := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
    · refine ⟨1, 0, one_pos, fun A t _ ht _ φ _ => ?_⟩
      have h1 : {x | t + 2 < τ x} = ∅ := eq_empty_of_forall_notMem fun x (hx : t + 2 < τ x) =>
        hκ.false (h.exists_eq x (by linarith)).choose
      simp [h1]
    · obtain ⟨g, g', hg⟩ := (Φ k).exists_anticommute ht hq
      obtain ⟨m, C, hm, hC⟩ := h.exists_eLpNorm_restrict_le he ht hg
      exact ⟨⟨m, hm.le⟩, C, hm, fun A t hA ht hQ => hC A hA t (by linarith) fun x hx i j =>
        (Real.le_sqrt_of_sq_le (sq_norm_curvature_le he A i j x)).trans (hQ.energyDensity_le x hx)⟩
  exists_mem_gaugeGroup := by
    obtain ⟨m, hm, C, hC⟩ := h.exists_mem_gaugeGroup_near he ht hq
    refine ⟨⟨m, hm.le⟩, hm, fun A t hA ht hQ => ?_⟩
    obtain ⟨σ, v, B, hB, g, hg, hg1, hgB⟩ := hC A t (fun _ => m) hA (by linarith) fun x hx =>
      and_self_iff.2 (hQ.energyDensity_le x hx)
    obtain ⟨K, hK⟩ := hB.exists_norm_le h
    refine ⟨g, hg, fun x hx => hg1 x (by linarith), C * m + K, t + 1, fun i x hx => ?_⟩
    have h2 := norm_add_le_of_le (hgB x hx.le i) (hK i x (by linarith))
    rwa [sub_add_cancel] at h2

/-- **Manifolds with torus ends** have quiet ends. -/
theorem IsEndSystem.exists_hasQuietEnds [SigmaCompactSpace M] [Finite G]
    [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [Nonempty κ] (h : IsEndSystem τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hq : HasNoInvariants q)
    (hP : P.HasCompactDomain) {R : ℝ} (hR : P.support ⊆ {x | τ x ≤ R}) :
    ∃ 𝓑, HasQuietEnds he P τ 𝓑 := by
  obtain ⟨𝓑, h𝓑⟩ := h.exists_isModelSystem he ht hq
  obtain ⟨L, hL, hPL⟩ := hP
  obtain ⟨S, hS⟩ := (hL.image h.contMDiff.continuous).bddAbove
  have hPS : P.HasDomain {x | τ x ≤ max R S} := fun f g hfg => hPL f g fun x hx =>
    hfg ((hS (mem_image_of_mem τ hx)).trans (le_max_right R S))
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  refine ⟨𝓑, (h𝓑.isQuietPart h.toIsTorusTime ht hq hPS fun x hx =>
    (hR hx).trans (le_max_left R S)).hasQuietEnds ht (h.isExhaustion he)
      (fun t U hU hne => exists_lt_of_isClopen h.smul ?_ hU hne)
        (r := 0) (by simpa using h.hasTranslations he)⟩
  exact ⟨(Φ (Classical.arbitrary κ)).toFun (max t 0 + 1, 0), by
    rw [h.height _ _ _ (by positivity)]
    linarith [le_max_left t 0]⟩

end FurtherProofs.PropertyP
