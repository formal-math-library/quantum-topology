/-
On product ends the compactness theorem has what it needs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ProductCut
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ProductNear
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Gauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CriticalForm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.ProductGap

/-!
# Product ends are quiet

On a product end of a framed four-manifold let the perturbation be a term of the connections on the
slices which has a quiet system of flat connections.  Then solutions with little energy are
exponentially close to one of them and can be cut off, and connections near them have a gap and a
bounded transform.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isQuietPart`: product ends are quiet.
* `FurtherProofs.PropertyP.IsProductEnd.exists_isQuietPart`: the models exist.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP.IsProductEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {P : Perturbation (I := I) e q} {S : SliceTerm hf q}
  {ρ : ℝ → ℝ} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {X : κ → Fin 4 → M → ℍ[ℝ]}
  (h : IsProductEnd G f e τ R j) (he : IsLocalFrameOn I E ∞ e univ)
  (hX : ∀ k, IsConnection I q (X k)) (hXx : ∀ k t, 1 ≤ t → IsConstantAt R j (X k) (x k) t)
include h he hX hXx

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The models are flat. -/
private theorem energyDensity_eq_zero (hx : S.IsQuietSystem x) (k : κ) {z : M} (hz : 1 < τ z) :
    energyDensity he (X k) z = 0 := by
  obtain ⟨y, hy⟩ := h.exists_eq (one_pos.trans hz)
  have h1 := curvature_productForm_of_isConstantAt hf (fun i => ((hx.isCritical k).1 i).1) (hXx k)
    hz y
  have h2 : ∀ i : Fin 3, curvature hf (x k) (i + 1) (i + 2) y = 0 := fun i => by
    have h3 := (hx.isCritical k).2 i y
    rwa [hx.toFun_eq_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at h3
  rw [← hy, ← h.energyDensity_productForm hf he (p := (τ z, y)) (one_pos.trans hz)
    fun i => (hX k i).1.mdifferentiable (by simp) _]
  simp [energyDensity, h1, h2]

variable (hP : P.IsEndTerm S τ R j ρ)
include hP

omit [BoundarylessManifold J N] [T2Space N] [CompactSpace N] he in
/-- The perturbation vanishes at the models. -/
private theorem toFun_eq_zero (hx : S.IsQuietSystem x) (k : κ) {z : M} (hz : 1 < τ z) (i : Fin 3) :
    P.toFun (X k) i z = 0 := by
  obtain ⟨y, hy⟩ := h.exists_eq (one_pos.trans hz)
  refine congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y) (w := fun i => P.toFun (X k) i z)
    fun i => ?_) i
  have h1 := hP.toFun_eq i y (hX k) (one_pos.trans hz)
  have h2 : sliceForm R j (X k) (τ z) = x k := funext fun i => funext fun y =>
    (hXx k _ hz.le y).2 i
  rwa [hy, h2, hx.toFun_eq_zero, Pi.zero_apply, Pi.zero_apply, smul_zero] at h1

variable (ht : IsTwist e q) (ht' : IsTwist f q) (hρ : ∀ t, 1 ≤ t → ρ t = 1)
include ht ht' hρ

omit hX in
/-- Solutions with little energy on the end are close to the models after some time. -/
private theorem exists_isQuiet_of_energy (hτ : Measurable τ) (hx : S.IsQuietSystem x) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ δ : ℝ≥0, 0 < δ → ∃ T : ℝ,
      ∀ (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ), IsConnection I q A → T ≤ t →
        (∀ x, t - T < τ x → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) →
        ∫⁻ x in {x | t - T < τ x}, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ ε →
        IsQuiet he q τ (range X) A t δ := by
  obtain ⟨ε, hε, r, hr, K, H⟩ := hx.exists_near_Ici
  obtain ⟨C, hC⟩ := h.exists_isQuiet_of_isQuietSlice he ht' hf hτ hr
  refine ⟨⟨ε, hε.le⟩, hε, fun δ hδ => ?_⟩
  have hlim : Tendsto (fun T : ℝ => C * |K| * Real.exp (-r * (T - 1))) atTop
      (𝓝 (C * |K| * 0)) :=
    (Real.tendsto_exp_atBot.comp ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
      (neg_lt_zero.2 hr))).const_mul _
  rw [mul_zero] at hlim
  obtain ⟨T, hT, hT1⟩ := ((hlim.eventually_le_const (show (0 : ℝ) < δ from hδ)).and
    (eventually_ge_atTop 2)).exists
  refine ⟨T, fun A t hA htT h0 hen => ?_⟩
  obtain ⟨k, w, hws, hw, hk⟩ := H (productForm R j A) (t - T + 1)
    (h.isSlowSolution he ht' ht hP hρ hτ hA (Ici_subset_Ici.2 (by linarith))
      (fun z hz => h0 z (by linarith [show t - T + 1 ≤ τ z from hz]))
      ((lintegral_mono_set fun z (hz : t - T + 1 ≤ τ z) => show t - T < τ z by linarith).trans hen))
  refine (hC (r := ⟨|K| * Real.exp (-r * (T - 1)), by positivity⟩) hA (mem_range_self k)
    (by linarith) hws hw (fun s hs => hXx k s (by linarith)) fun s hs => (hk s (by linarith)).mono
      ?_).mono_right (NNReal.coe_le_coe.1 ?_)
  · show _ ≤ |K| * Real.exp (-r * (T - 1)) * Real.exp (-r * (s - t))
    rw [mul_assoc, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans_eq ?_
    congr 2
    ring
  · exact (mul_assoc _ _ _).symm.trans_le hT

variable [BoundarylessManifold I M] [T2Space M] [Finite κ]

/-- Solutions with little energy between two times are cut off at the second one. -/
private theorem exists_isCut_of_energy (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) (hx : S.IsQuietSystem x) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ T : ℝ≥0 → ℝ, ∀ η : ℝ≥0, 0 < η →
      ∀ (A : Fin 4 → M → ℍ[ℝ]) (t c : ℝ), IsConnection I q A → 0 ≤ t → t + T η ≤ c →
        (∀ x, t < τ x → τ x < c + T η → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) →
        ∫⁻ x in {x | t < τ x ∧ τ x < c + T η}, ENNReal.ofReal (energyDensity he A x)
          ∂frameVolume e ≤ ε →
        ∃ A' : Fin 4 → M → ℍ[ℝ], IsCut he P A A' {x | c ≤ τ x} η ∧
          (∀ δ, η ≤ δ → IsQuiet he q τ (range X) A' (t + T δ) δ) ∧
          ∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0 := by
  have hτm := hτ.continuous.measurable
  have hF : ∀ k i l z, 1 < τ z → curvature he (X k) i l z = 0 := fun k i l z hz => by
    have h1 := sq_norm_curvature_le he (X k) i l z
    rw [h.energyDensity_eq_zero he hX hXx hx k hz] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  obtain ⟨ε, hε, r, hr, K, H⟩ := h.exists_near_Icc he ht' ht hP hρ hτm hx
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_le_of_exp hf he hτm hr
  choose D hD using fun k => h.exists_isCut hf he ht hP.isLocalOver hτ hτG (hX k)
    (fun i z hz => by
      rw [h.toFun_eq_zero hX hXx hP hx k hz, selfDualCurvature, selfDual, hF k _ _ z hz,
        hF k _ _ z hz, add_zero, add_zero]) (hF k) (mem_range_self (f := X) k)
  have := Fintype.ofFinite κ
  set L : ℝ≥0 := ∑ k, D k
  have hDL : ∀ k, D k ≤ L := fun k => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)
  set Q : ℝ := 4 * (1 + C) * (1 + L) with hQ
  have hlim : Tendsto (fun T : ℝ => |K| * Q * Real.exp (-r * (T - 2))) atTop
      (𝓝 (|K| * Q * 0)) :=
    (Real.tendsto_exp_atBot.comp ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
      (neg_lt_zero.2 hr))).const_mul _
  rw [mul_zero] at hlim
  have hT : ∀ δ : ℝ≥0, 0 < δ → ∃ T, |K| * Q * Real.exp (-r * (T - 2)) ≤ min 1 (δ : ℝ) ∧ 10 ≤ T :=
    fun δ hδ => ((hlim.eventually_le_const (show (0 : ℝ) < min 1 δ by positivity)).and
      (eventually_ge_atTop 10)).exists
  choose! T hTX hT10 using hT
  refine ⟨ε, hε, T, fun η hη A t c hA ht0 hc h0 hen => ?_⟩
  have hη10 := hT10 η hη
  obtain ⟨k, w, hw, hk⟩ := H A (t + 1) (c + T η - 1) hA (by linarith) (by linarith)
    (fun z hz => h0 z (by linarith [hz.1]) (by linarith [hz.2]))
    ((lintegral_mono_set fun z (hz : τ z ∈ Icc _ _) =>
      show t < τ z ∧ τ z < c + T η from ⟨by linarith [hz.1], by linarith [hz.2]⟩).trans hen)
  -- the error
  set m : ℝ≥0 → ℝ := fun δ => |K| * Real.exp (-r * (T δ - 2)) with hm
  have hm0 : ∀ δ, 0 ≤ m δ := fun δ => by positivity
  have hmQ : ∀ δ, 0 < δ → m δ * Q ≤ min 1 (δ : ℝ) := fun δ hδ => by
    refine le_trans (le_of_eq ?_) (hTX δ hδ)
    rw [hm]
    ring
  have h1 : ∀ z, t + 2 ≤ τ z → τ z < c + 1 → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w z ∧ ‖w z‖ = 1 ∧
      ‖toForm (gaugeTransform e w A - X k) z‖ ≤ |K| * Real.exp (-r * (τ z - (t + 1))) +
        m η * Real.exp (-r * |τ z - (c + 1)|) ∧
      √(energyDensity he A z) ≤ |K| * Real.exp (-r * (τ z - (t + 1))) +
        m η * Real.exp (-r * |τ z - (c + 1)|) := fun z hz hz' => by
    obtain ⟨h2, h3, h4, h5⟩ := hk (X k) z ⟨by linarith, by linarith⟩ (hXx k _ (by linarith))
    have h6 : K * Real.exp (-r * min (τ z - (t + 1)) (c + T η - 1 - τ z)) ≤
        |K| * Real.exp (-r * (τ z - (t + 1))) + m η * Real.exp (-r * |τ z - (c + 1)|) := by
      have h7 : m η * Real.exp (-r * |τ z - (c + 1)|) =
          |K| * Real.exp (-r * (c + T η - 1 - τ z)) := by
        rw [hm, abs_of_neg (sub_neg.2 hz'), mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [h7, ← mul_add]
      refine (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K))
      rcases min_choice (τ z - (t + 1)) (c + T η - 1 - τ z) with h8 | h8 <;> rw [h8]
      · exact le_add_of_nonneg_right (Real.exp_pos _).le
      · exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact ⟨h2, h3, h4.trans h6, h5.trans h6⟩
  have hexp : ∀ s : ℝ, Real.exp (-r * |s|) ≤ 1 := fun s =>
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  have hQ2 : 2 * (1 + L) ≤ Q := by
    rw [hQ]
    have h2 : 0 ≤ (C : ℝ) * (1 + L) := by positivity
    nlinarith [L.coe_nonneg]
  have hDL' : (D k : ℝ) ≤ L := hDL k
  have hmη0 := hm0 η
  have hmη : m η * (2 * (1 + L)) ≤ min 1 (η : ℝ) :=
    (mul_le_mul_of_nonneg_left hQ2 hmη0).trans (hmQ η hη)
  have hmL : 0 ≤ m η * L := by positivity
  obtain ⟨A', hA', hquiet, hA0⟩ := hD k A w c ⟨2 * m η, by positivity⟩ hA hw (by linarith)
    (show 2 * m η ≤ 1 by linarith [hmη.trans (min_le_left _ _)]) fun z hz => by
      have h2 : |K| * Real.exp (-r * (τ z - (t + 1))) + m η * Real.exp (-r * |τ z - (c + 1)|) ≤
          2 * m η := by
        have h3 : |K| * Real.exp (-r * (τ z - (t + 1))) ≤ m η :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hz.1])) (abs_nonneg K)
        nlinarith [hexp (τ z - (c + 1))]
      obtain ⟨h3, h4, h5, h6⟩ := h1 z (by linarith [hz.1]) hz.2
      exact ⟨h0 z (by linarith [hz.1]) (by linarith [hz.2]), h3, h4, h5.trans h2, h6.trans h2⟩
  refine ⟨A', hA'.mono ?_, fun δ hδ => ?_, c + 1 / 2, hA0⟩
  · refine ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ?_)
    show D k * (2 * m η) ≤ (η : ℝ)
    linarith [hmη.trans (min_le_right _ _), mul_le_mul_of_nonneg_left hDL' hmη0]
  have hδ0 := hη.trans_le hδ
  have hδ10 := hT10 δ hδ0
  have hmδ := (hmQ δ hδ0).trans (min_le_right _ _)
  have hmδ0 := hm0 δ
  have hηδ : (η : ℝ) ≤ δ := hδ
  have h2 : ∀ z, τ z ∈ Ioo (t + T δ) (c + 1) →
      |K| * Real.exp (-r * (τ z - (t + 1))) + m η * Real.exp (-r * |τ z - (c + 1)|) ≤
        (m δ + m η) *
          (Real.exp (-r * |τ z - (t + T δ)|) + Real.exp (-r * |τ z - (c + 1)|)) := fun z hz => by
    have h3 : |K| * Real.exp (-r * (τ z - (t + 1))) ≤
        m δ * Real.exp (-r * |τ z - (t + T δ)|) := by
      rw [hm, abs_of_pos (sub_pos.2 hz.1), mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg K)
    have h4 := Real.exp_pos (-r * |τ z - (t + T δ)|)
    have h5 := Real.exp_pos (-r * |τ z - (c + 1)|)
    nlinarith [mul_nonneg hmδ0 h5.le, mul_nonneg hmη0 h4.le]
  obtain ⟨b, hb⟩ : ∃ b, b = m δ + m η := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ add_nonneg hmδ0 hmη0
  have hbδ : b * Q ≤ 2 * δ := by
    rw [hb, add_mul]
    linarith [(hmQ η hη).trans (min_le_right _ _)]
  rw [← hb] at h2
  have hbC : 0 ≤ b * C := by positivity
  refine (hquiet (t + T δ) ⟨2 * b * (1 + C), by positivity⟩ ?_ (fun z hz => ?_) fun p hp =>
    ?_).mono_right ?_
  · show 2 * m η ≤ 2 * b * (1 + C)
    linarith
  · obtain ⟨h3, h4, h5, h6⟩ := h1 z (by linarith [hz.1]) hz.2
    have h7 : b * (Real.exp (-r * |τ z - (t + T δ)|) + Real.exp (-r * |τ z - (c + 1)|)) ≤
        2 * b * (1 + C) := by
      have h8 := mul_le_mul_of_nonneg_left (add_le_add (hexp (τ z - (t + T δ)))
        (hexp (τ z - (c + 1)))) hb0
      linarith
    exact ⟨h3, h4, h5.trans ((h2 z hz).trans h7), h6.trans ((h2 z hz).trans h7)⟩
  · refine (hC _ (Ioo (t + T δ) (c + 1)) b (t + T δ) (c + 1) measurableSet_Ioo (fun s hs =>
      mem_Ioi.2 (by linarith [hs.1])) hb0 (fun z hz => (h1 z (by linarith [hz.1]) hz.2).2.2.1.trans
        (h2 z hz)) p hp).trans ((ENNReal.ofReal_le_ofReal ?_).trans_eq
          (ENNReal.ofReal_eq_coe_nnreal (x := 2 * b * (1 + C)) (by positivity)))
    linarith
  · refine NNReal.coe_le_coe.1 ?_
    show D k * (2 * b * (1 + C)) ≤ (δ : ℝ)
    have h3 : 0 ≤ 2 * b * (1 + C) := by positivity
    have h4 := mul_le_mul_of_nonneg_left hDL' h3
    rw [hQ] at hbδ
    nlinarith

omit he hP ht ht' hρ hX [BoundarylessManifold I M] [T2Space M] [Finite κ] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold J N] [T2Space N] in
/-- The models are bounded. -/
private theorem exists_norm_le (hx : S.IsQuietSystem x) (k : κ) :
    ∃ K : ℝ, ∀ i z, 1 < τ z → ‖X k i z‖ ≤ K := by
  choose K hK using fun i => isCompact_univ.exists_bound_of_continuousOn
    ((hx.isCritical k).1 i).1.continuous.continuousOn
  refine ⟨2 * ∑ i, |K i|, fun i z hz => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_eq (one_pos.trans hz)
  obtain ⟨h1, h2⟩ := hXx k _ hz.le y
  refine (PiLp.norm_apply_le (toForm (X k) z) i).trans ?_
  rw [← hy, ← h.isProductPart.norm_toForm_productForm (X k) (τ z, y)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  refine (Finset.sum_le_card_nsmul _ _ ((∑ i, |K i|) ^ 2) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq (by norm_num)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [toForm_apply, h1, norm_zero]
    positivity
  · rw [toForm_apply, h2]
    exact (hK i y (mem_univ _)).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

/-- **Product ends are quiet** if the term of the slices has a quiet system of flat connections. -/
theorem isQuietPart [Countable G] (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x)
    (hx : S.IsQuietSystem x) : IsQuietPart he P τ (range X) where
  finite := finite_range X
  continuous := by
    rintro _ ⟨k, rfl⟩ i
    exact (hX k i).1.continuous
  exists_norm_le := by
    rintro _ ⟨k, rfl⟩
    exact h.exists_norm_le hXx hx k
  exists_toFun_eq r := ⟨max r 0, fun A A' u hA hA' hu huA z hz i =>
    h.toFun_eq_of_gaugeTransform he ht ht' hP hA hA' hu ((le_max_right _ _).trans_lt hz)
      (fun z' hz' => huA z' (hz' ▸ (le_max_left _ _).trans_lt hz)) i⟩
  exists_isQuiet := h.exists_isQuiet_of_energy he hXx hP ht ht' hρ hτ.continuous.measurable hx
  exists_isCut := h.exists_isCut_of_energy he hX hXx hP ht ht' hρ hτ hτG hx
  exists_eLpNorm_le := by
    choose δ C hδ hC using fun k => h.exists_eLpNorm_restrict_le hf he ht ht'
      hτ.continuous.measurable (hx.isCritical k).1 (hx.eq_zero k)
    obtain ⟨η, hη, hη0⟩ := ((eventually_all.2 fun k =>
      nhdsWithin_le_nhds (Iic_mem_nhds (hδ k))).and
        (self_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := Ioi 0))).exists
    have := Fintype.ofFinite κ
    refine ⟨η, ∑ k, C k, hη0, fun A t hA ht1 hq φ hφ => ?_⟩
    obtain ⟨_, ⟨k, rfl⟩, w, hw, hw1, -⟩ := hq.exists_near
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (fun z (hz : t + 2 < τ z) =>
      show t < τ z by linarith) le_rfl)).trans ((hC k A (X k) w φ t (by linarith) hA
        (fun i s y hs => (hXx k s (by linarith) y).2 i) hw (fun z hz => ?_) hφ.contMDiff
          hφ.re_eq_zero hφ.isTwisted).trans (mul_le_mul' (ENNReal.coe_le_coe.2
            (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)))
              (eLpNorm_mono_measure _ Measure.restrict_le_self)))
    obtain ⟨h1, h2, h3⟩ := hw1 z hz
    exact ⟨h1, h2, h3.trans (hη k)⟩
  exists_mem_gaugeGroup := by
    refine ⟨1, one_pos, fun A t hA ht1 hq => ?_⟩
    obtain ⟨_, ⟨k, rfl⟩, w, hw, hw1, -⟩ := hq.exists_near
    obtain ⟨K, hK⟩ := h.exists_norm_le hXx hx k
    refine h.exists_mem_gaugeGroup_bounded hf ht hτ.continuous hw (t := t) (C := 1 + K)
      fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hw1 z hz
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 := norm_add_le_of_le ((PiLp.norm_apply_le _ i).trans h3) (hK i z (by linarith))
    rwa [toForm_apply, Pi.sub_apply, Pi.sub_apply, sub_add_cancel] at h4

omit hX hXx in
/-- **The models** of a quiet product end. -/
theorem exists_isQuietPart [Countable G] (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) (hx : S.IsQuietSystem x) : ∃ X : κ → Fin 4 → M → ℍ[ℝ],
      (∀ k, IsConnection I q (X k)) ∧ (∀ k t, 1 ≤ t → IsConstantAt R j (X k) (x k) t) ∧
        IsQuietPart he P τ (range X) := by
  choose X hX hXx using fun k => h.isProductPart.exists_isConnection he ht ht' hτ.continuous
    isOpen_Ioi isClosed_Ici (Ici_subset_Ioi.2 one_pos) (hx.isCritical k).1
  exact ⟨X, hX, hXx, h.isQuietPart he hX hXx hP ht ht' hρ hτ hτG hx⟩

end FurtherProofs.PropertyP.IsProductEnd
