/-
The energy of long strips whose edges lie on one exact submanifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Liouville
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckGrowth
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PathAction

/-!
# The energy of long necks

Let `u` map a long rectangle to a Hermitian space, with the edges in one exact submanifold, and let
it solve Floer's equation for a small multiple `σ` of a Hamiltonian.  The energy and `σ` times the
change of the Hamiltonian add up to the difference of the actions of the first and the last segment,
and these are bounded by the squares of the lengths.  So the energy decays as long as the
Hamiltonian is below its last value, and the Hamiltonian can hardly grow along the neck, whatever
its length.

## Main definitions

* `SymplecticKhovanov.segmentAction k u a b t`: the action of the segment at the time `t`.
* `SymplecticKhovanov.IsNeck W C σ S T u φ`: a map of a long rectangle with its energy bounds.

## Main results

* `SymplecticKhovanov.IsSquarePrimitive.segmentAction_sub_eq`: the action identity.
* `SymplecticKhovanov.exists_forall_mean_le`: the energy of long necks.
-/

open Set Filter HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith MeasureTheory
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k : E → ℝ} {W : Set E}
  {C a b : ℝ} {u : ℝ × ℝ → E} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The action of the segment at the time `t`. -/
def segmentAction (k : E → ℝ) (u : ℝ × ℝ → E) (a b t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, liouvilleForm (u (s, t)) (rectDeriv u a b (1, 0) (s, t))) -
    (k (u (1, t)) - k (u (0, t)))

/-- The area form on the derivatives of a map of a rectangle. -/
def areaDensity (u : ℝ × ℝ → E) (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  symplecticForm (rectDeriv u a b (1, 0) z) (rectDeriv u a b (0, 1) z)

theorem continuousOn_rectDeriv {u : ℝ × ℝ → V} (hab : a < b) (hu : ContDiffOn ℝ 1 u (timeRect a b))
    (e : ℝ × ℝ) :
    ContinuousOn (rectDeriv u a b e) (timeRect a b) :=
  (hu.continuousOn_fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hab))
    le_rfl).clm_apply continuousOn_const

/-- The derivative along an edge. -/
theorem hasDerivAt_rect_line {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (timeRect a b)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun t => u (s, t)) (rectDeriv u a b (0, 1) (s, t)) t :=
  ((hu.differentiableOn one_ne_zero) (s, t)
    ⟨hs, Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)) (eventually_of_mem (Icc_mem_nhds ht.1 ht.2)
      fun r (hr : r ∈ Icc a b) => (show (s, r) ∈ timeRect a b from ⟨hs, hr⟩))

/-- The derivative along a segment. -/
theorem hasDerivAt_rect_segment {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (timeRect a b)) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc a b) :
    HasDerivAt (fun s => u (s, t)) (rectDeriv u a b (1, 0) (s, t)) s :=
  ((hu.differentiableOn one_ne_zero) (s, t)
    ⟨Ioo_subset_Icc_self hs, ht⟩).hasFDerivWithinAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t)) (eventually_of_mem (Icc_mem_nhds hs.1 hs.2)
      fun r (hr : r ∈ Icc (0 : ℝ) 1) => (show (r, t) ∈ timeRect a b from ⟨hr, ht⟩))

theorem IsSquarePrimitive.continuousOn (h : IsSquarePrimitive k W C) :
    ContinuousOn k W := fun p hp => by
  have h1 : Tendsto (fun q => (1 / 2 : ℝ) * imInner E p (q - p)) (𝓝[W] p) (𝓝 0) := by
    have h2 : Continuous fun q => (1 / 2 : ℝ) * imInner E p (q - p) := by fun_prop
    simpa using (h2.tendsto p).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun q => C * ‖q - p‖ ^ 2) (𝓝[W] p) (𝓝 0) := by
    have h2 : Continuous fun q => C * ‖q - p‖ ^ 2 := by fun_prop
    simpa using (h2.tendsto p).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun q => k q - k p - (1 / 2 : ℝ) * imInner E p (q - p)) (𝓝[W] p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [← liouvilleForm_eq]
    exact h p hp q hq
  have h5 := (h4.add h1).add_const (k p)
  simp only [sub_add_cancel, add_zero, zero_add] at h5
  exact h5

/-- **The action identity.** -/
theorem IsSquarePrimitive.segmentAction_sub_eq (h : IsSquarePrimitive k W C) (hab : a < b)
    (hu : ContDiffOn ℝ 2 u (timeRect a b)) (h0 : ∀ t ∈ Icc a b, u (0, t) ∈ W)
    (h1 : ∀ t ∈ Icc a b, u (1, t) ∈ W) {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
    segmentAction k u a b p - segmentAction k u a b q =
      ∫ t in p..q, ∫ s in (0 : ℝ)..1, areaDensity u a b (s, t) := by
  have hu1 : ContDiffOn ℝ 1 u (timeRect a b) := hu.of_le one_le_two
  set f : ℝ × ℝ → ℝ := fun z => -liouvilleForm (u z) (rectDeriv u a b (0, 1) z) with hf
  set g : ℝ × ℝ → ℝ := fun z => liouvilleForm (u z) (rectDeriv u a b (1, 0) z) with hg
  have hsub : uIcc (0 : ℝ) 1 ×ˢ uIcc p q ⊆ timeRect a b := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hpq]
    exact prod_mono Subset.rfl (Icc_subset_Icc hp hq)
  have hlc : ∀ e : ℝ × ℝ, ContinuousOn (fun z => liouvilleForm (u z) (rectDeriv u a b e z))
      (timeRect a b) := fun e => by
    have h2 := continuousOn_rectDeriv hab hu1 e
    have h3 := hu.continuousOn
    simp only [liouvilleForm, symplecticForm]
    fun_prop
  have hkc : ContinuousOn (areaDensity u a b) (timeRect a b) := by
    have h2 := continuousOn_rectDeriv hab hu1 (1, 0)
    have h3 := continuousOn_rectDeriv hab hu1 (0, 1)
    unfold areaDensity symplecticForm
    fun_prop
  have key : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z ∧
      fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1) = -areaDensity u a b z := by
    intro z hz
    have hnhds : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b, timeRect a b ∈ 𝓝 w := fun w hw =>
      mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hw)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hev : ∀ e, (fun w => liouvilleForm (u w) (rectDeriv u a b e w)) =ᶠ[𝓝 z]
        fun w => (⟪u w, fderiv ℝ u w e⟫_ℂ).im / 2 := fun e => by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz] with w hw
      rw [rectDeriv, fderivWithin_of_mem_nhds (hnhds w hw)]
      rfl
    have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (hnhds z hz)
    have hd : ∀ e, DifferentiableAt ℝ (fun w => liouvilleForm (u w) (rectDeriv u a b e w)) z :=
      fun e => ((contDiffAt_liouville hu2 e).differentiableAt one_ne_zero).congr_of_eventuallyEq
        (hev e)
    refine ⟨(hd _).neg, hd _, ?_⟩
    have h2 := fderiv_liouville_sub hu2 (1, 0) (0, 1)
    rw [← (hev _).fderiv_eq, ← (hev _).fderiv_eq] at h2
    rw [hf, fderiv_fun_neg, areaDensity, symplecticForm, rectDeriv, rectDeriv,
      fderivWithin_of_mem_nhds (hnhds z hz), ← h2]
    rw [_root_.neg_apply, neg_sub, neg_add_eq_sub]
  have hIoo : Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min p q) (max p q) ⊆
      Ioo (0 : ℝ) 1 ×ˢ Ioo a b := by
    rw [min_eq_left hpq, max_eq_right hpq, min_eq_left zero_le_one, max_eq_right zero_le_one]
    exact prod_mono Subset.rfl (Ioo_subset_Ioo hp hq)
  have hae : (uIcc (0 : ℝ) 1 ×ˢ uIcc p q : Set (ℝ × ℝ)) =ᵐ[volume] Ioo (0 : ℝ) 1 ×ˢ Ioo p q := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hpq, Measure.volume_eq_prod]
    exact (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc).symm
  have hint : IntegrableOn (fun z => fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc p q) :=
    ((((hkc.neg.mono hsub).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).congr_set_ae
      hae.symm).congr_fun (fun z hz => ((key z ⟨hz.1, Ioo_subset_Ioo hp hq hz.2⟩).2.2).symm)
      (measurableSet_Ioo.prod measurableSet_Ioo)).congr_set_ae hae
  have hdiv := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 p 1 q
    ((hlc _).neg.mono hsub) ((hlc _).mono hsub)
    (fun z hz => (key z (hIoo hz)).1.hasFDerivAt)
    (fun z hz => (key z (hIoo hz)).2.1.hasFDerivAt) hint
  have hl : ∫ x in (0 : ℝ)..1, ∫ y in p..q, fderiv ℝ f (x, y) (1, 0) + fderiv ℝ g (x, y) (0, 1) =
      ∫ x in (0 : ℝ)..1, ∫ y in p..q, -areaDensity u a b (x, y) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hpq,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      setIntegral_congr_fun measurableSet_Ioo fun y hy =>
        (key (x, y) ⟨hx, Ioo_subset_Ioo hp hq hy⟩).2.2
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc a b, u (s, t) ∈ W) →
      ∫ t in p..q, f (s, t) = k (u (s, p)) - k (u (s, q)) := fun s hs hW => by
    have h2 : Icc p q ⊆ Icc a b := Icc_subset_Icc hp hq
    rw [← neg_sub (k (u (s, q))), intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
        (h.continuousOn.comp ((continuousOn_rect_line hu.continuousOn hs).mono h2)
          fun t ht => hW t (h2 ht)) (fun t ht => ?_)
        (((continuousOn_rect_line (hlc _) hs).mono h2).intervalIntegrable_of_Icc hpq)]
    · rfl
    · have ht' : t ∈ Ioo a b := Ioo_subset_Ioo hp hq ht
      exact h.hasDerivAt (hasDerivAt_rect_line hu1 hs ht')
        (eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) hW)
  rw [hl, hedge 0 (by simp) h0, hedge 1 (by simp) h1] at hdiv
  simp only [intervalIntegral.integral_neg] at hdiv
  rw [integral_segment_swap hkc hp hpq hq] at hdiv
  unfold segmentAction
  linarith

/-- The derivative of the integral over the segments. -/
theorem hasDerivAt_integral_segment [CompleteSpace V] {φ : ℝ × ℝ → V} (hab : a < b)
    (hφ : ContDiffOn ℝ 1 φ (timeRect a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..1, φ (s, t))
      (∫ s in (0 : ℝ)..1, rectDeriv φ a b (0, 1) (s, t)) t := by
  have hd := continuousOn_rectDeriv hab hφ (0, 1)
  have h1 : ∀ r ∈ Icc a b, ∫ s in (0 : ℝ)..1, φ (s, r) =
      (∫ τ in a..r, ∫ s in (0 : ℝ)..1, rectDeriv φ a b (0, 1) (s, τ)) +
        ∫ s in (0 : ℝ)..1, φ (s, a) := fun r hr => by
    rw [← integral_segment_swap hd le_rfl hr.1 hr.2, ← sub_eq_iff_eq_add,
      ← intervalIntegral.integral_sub
        ((continuousOn_rect_segment hφ.continuousOn hr).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_rect_segment hφ.continuousOn
          (left_mem_Icc.2 hab.le)).intervalIntegrable_of_Icc zero_le_one)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have h2 : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      ((continuousOn_rect_line hφ.continuousOn hs).mono h2)
      (fun τ hτ => hasDerivAt_rect_line hφ hs ⟨hτ.1, hτ.2.trans_le hr.2⟩)
      (((continuousOn_rect_line hd hs).mono h2).intervalIntegrable_of_Icc hr.1)).symm
  have h2 := continuousOn_integral_segment hab.le hd
  have h3 : HasDerivAt (fun r => ∫ τ in a..r, ∫ s in (0 : ℝ)..1, rectDeriv φ a b (0, 1) (s, τ))
      (∫ s in (0 : ℝ)..1, rectDeriv φ a b (0, 1) (s, t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((h2.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (h2.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono
        (by rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)]))
      (h2.continuousAt (Icc_mem_nhds ht.1 ht.2))
  refine (h3.add_const (∫ s in (0 : ℝ)..1, φ (s, a))).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr using h1 r hr

/-- The map `u` of a long rectangle has its edges in `W`.  Its energy density, the area form less
`σ` times the derivative of `φ`, bounds the derivatives up to `σ ^ 2`, and it is not negative after
the time `S`. -/
structure IsNeck (W : Set E) (C σ S T : ℝ) (u : ℝ × ℝ → E) (φ : ℝ × ℝ → ℝ) : Prop where
  pos : 0 < T
  contDiffOn : ContDiffOn ℝ 2 u (timeRect 0 T)
  contDiffOn_potential : ContDiffOn ℝ 1 φ (timeRect 0 T)
  edge_zero : ∀ t ∈ Icc 0 T, u (0, t) ∈ W
  edge_one : ∀ t ∈ Icc 0 T, u (1, t) ∈ W
  density_nonneg : ∀ z ∈ timeRect 0 T, S ≤ z.2 →
    0 ≤ areaDensity u 0 T z - σ * rectDeriv φ 0 T (0, 1) z
  sq_snd_le : ∀ z ∈ timeRect 0 T, rectDeriv φ 0 T (0, 1) z ^ 2 ≤
    C * (areaDensity u 0 T z - σ * rectDeriv φ 0 T (0, 1) z + σ ^ 2)
  sq_fst_le : ∀ z ∈ timeRect 0 T, ‖rectDeriv u 0 T (1, 0) z‖ ^ 2 ≤
    C * (areaDensity u 0 T z - σ * rectDeriv φ 0 T (0, 1) z + σ ^ 2)

/-- **The energy of long necks.**  If the first segment is short, and the last one is short in terms
of `σ`, then the mean of the potential hardly grows along the neck. -/
theorem exists_forall_mean_le [CompleteSpace E] {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ κ > 0, ∀ {k : E → ℝ} {W : Set E} {σ S T : ℝ} {u : ℝ × ℝ → E} {φ : ℝ × ℝ → ℝ},
      IsSquarePrimitive k W C → IsNeck W C σ S T u φ → 0 ≤ S → 0 < σ → σ ≤ κ → S * σ ≤ κ →
      (∀ z ∈ timeRect 0 T, |φ z| ≤ C) →
      ∫ s in (0 : ℝ)..1, ‖rectDeriv u 0 T (1, 0) (s, 0)‖ ^ 2 ≤ κ →
      ∫ s in (0 : ℝ)..1, ‖rectDeriv u 0 T (1, 0) (s, T)‖ ^ 2 ≤ C * σ ^ 2 →
      ∫ s in (0 : ℝ)..1, φ (s, T) ≤ (∫ s in (0 : ℝ)..1, φ (s, 0)) + δ := by
  set C₁ := C + 1 / 2 with hC₁
  obtain ⟨κ₀, hκ₀, hgrow⟩ := exists_forall_le_of_density (C := C + 2 * (C₁ * C)) (δ := δ / 3)
    (by positivity) (by positivity)
  refine ⟨min (min 1 (δ / 6)) (min κ₀ (κ₀ / (C₁ + C₁ * C + 2 * C))), by positivity, ?_⟩
  intro k W σ S T u φ hk h hS hσ hσκ hSκ hφ h0 hT
  have hσ1 : σ ≤ 1 := hσκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσκ₀ : σ ≤ κ₀ := hσκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1 : ContDiffOn ℝ 1 u (timeRect 0 T) := h.contDiffOn.of_le one_le_two
  have hd₁ := continuousOn_rectDeriv h.pos hu1 (1, 0)
  have hd₂ := continuousOn_rectDeriv h.pos hu1 (0, 1)
  have hdφ := continuousOn_rectDeriv h.pos h.contDiffOn_potential (0, 1)
  set ε : ℝ × ℝ → ℝ := fun z => areaDensity u 0 T z - σ * rectDeriv φ 0 T (0, 1) z with hε
  have hεc : ContinuousOn ε (timeRect 0 T) := by
    simp only [hε, areaDensity, symplecticForm]
    fun_prop
  have hε0 : ∀ z ∈ timeRect 0 T, 0 ≤ ε z + σ ^ 2 := fun z hz =>
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.sq_snd_le z hz)) hC
  set e : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, ε (s, t) with he
  set x : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, φ (s, t) with hx
  set y : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, rectDeriv φ 0 T (0, 1) (s, t) with hy
  set ℓ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, ‖rectDeriv u 0 T (1, 0) (s, t)‖ ^ 2 with hℓ
  have hec : ContinuousOn e (Icc 0 T) := continuousOn_integral_segment h.pos.le hεc
  have hyc : ContinuousOn y (Icc 0 T) := continuousOn_integral_segment h.pos.le hdφ
  have he0 : ∀ t ∈ Icc 0 T, 0 ≤ e t + σ ^ 2 := fun t ht => by
    have h1 : e t + σ ^ 2 = ∫ s in (0 : ℝ)..1, ε (s, t) + σ ^ 2 := by
      rw [intervalIntegral.integral_add
        ((continuousOn_rect_segment hεc ht).intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const]
      simp [he]
    rw [h1]
    exact intervalIntegral.integral_nonneg zero_le_one fun s hs => hε0 _ ⟨hs, ht⟩
  have heS : ∀ t ∈ Icc 0 T, S ≤ t → 0 ≤ e t := fun t ht hSt =>
    intervalIntegral.integral_nonneg zero_le_one fun s hs => h.density_nonneg _ ⟨hs, ht⟩ hSt
  -- the action
  set A := segmentAction k u 0 T with hA
  have hAℓ : ∀ t ∈ Icc 0 T, |A t| ≤ C₁ * ℓ t := fun t ht => by
    have h1 := continuousOn_rect_segment hd₁ ht
    refine (hk.abs_action_le hC.le zero_le_one (continuousOn_rect_segment hu1.continuousOn ht) h1
      (fun s hs => hasDerivAt_rect_segment hu1 hs ht) (h.edge_zero t ht) (h.edge_one t ht)).trans ?_
    gcongr
    exact sq_intervalIntegral_le_of_le h1.norm (h1.norm.pow 2) fun s _ => le_rfl
  have hℓe : ∀ t ∈ Icc 0 T, ℓ t ≤ C * (e t + σ ^ 2) := fun t ht => by
    have h1 := (continuousOn_rect_segment hεc ht).intervalIntegrable_of_Icc (μ := volume)
      zero_le_one
    have h2 : C * (e t + σ ^ 2) = ∫ s in (0 : ℝ)..1, C * (ε (s, t) + σ ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1
        intervalIntegrable_const]
      simp [he]
    rw [h2]
    exact intervalIntegral.integral_mono_on zero_le_one
      (((continuousOn_rect_segment hd₁ ht).norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((h1.add intervalIntegrable_const).const_mul C) fun s hs => h.sq_fst_le _ ⟨hs, ht⟩
  have hxc : ContinuousOn x (Icc 0 T) :=
    continuousOn_integral_segment h.pos.le h.contDiffOn_potential.continuousOn
  have hxd : ∀ t ∈ Ioo 0 T, HasDerivAt x (y t) t := fun t ht =>
    hasDerivAt_integral_segment h.pos h.contDiffOn_potential ht
  have hAe : ∀ t ∈ Icc 0 T, A t - A T = (∫ τ in t..T, e τ) + σ * (x T - x t) := fun t ht => by
    have h1 : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
    have h2 := (hyc.mono h1).intervalIntegrable_of_Icc (μ := volume) ht.2
    rw [hA, hk.segmentAction_sub_eq h.pos h.contDiffOn h.edge_zero h.edge_one ht.1 ht.2 le_rfl,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 (hxc.mono h1)
        (fun τ hτ => hxd τ ⟨ht.1.trans_lt hτ.1, hτ.2⟩) h2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hec.mono h1).intervalIntegrable_of_Icc ht.2)
        (h2.const_mul σ)]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le ht.2] at hτ
    have h3 := h1 hτ
    simp only [he, hy]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((continuousOn_rect_segment hεc h3).intervalIntegrable_of_Icc zero_le_one)
      (((continuousOn_rect_segment hdφ h3).intervalIntegrable_of_Icc zero_le_one).const_mul σ)]
    simp only [hε, sub_add_cancel]
  have hl : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 h.pos.le
  have hr : T ∈ Icc 0 T := right_mem_Icc.2 h.pos.le
  have hAT : |A T| ≤ C₁ * (C * σ ^ 2) := (hAℓ T hr).trans (by gcongr)
  have hEd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t => ∫ τ in t..T, e τ) (-e t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_left
      ((hec.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)
      (hec.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono
        (by rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)]))
      (hec.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hEc : ContinuousOn (fun t => ∫ τ in t..T, e τ) (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := e)
      (a := 0) (b := T) (by rw [uIcc_of_le h.pos.le]; exact hec.integrableOn_Icc)
    rwa [uIcc_of_le h.pos.le] at h1
  have hxC : ∀ t ∈ Icc 0 T, |x t| ≤ C := fun t ht => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
      (f := fun s => φ (s, t)) fun s hs => hφ (s, t) ⟨by
        rw [uIoc_of_le zero_le_one] at hs
        exact Ioc_subset_Icc_self hs, ht⟩
    simpa using h1
  have hmean := @hgrow T σ (x T) (fun t => ∫ τ in t..T, e τ) e x y h.pos.le hσ hσκ₀ ?_ hEc hxc hEd
    hxd ?_ ?_ ?_ (by linarith)
  · linarith
  · have h1 := hAe 0 hl
    have h2 := (le_abs_self _).trans (hAℓ 0 hl)
    have h3 := neg_le_of_abs_le hAT
    have h4 := abs_le.1 (hxC 0 hl)
    have h5 := abs_le.1 (hxC T hr)
    set K := κ₀ / (C₁ + C₁ * C + 2 * C) with hK
    have hK' : (C₁ + C₁ * C + 2 * C) * K = κ₀ :=
      mul_div_cancel₀ κ₀ (ne_of_gt (by positivity))
    have hσK : σ ≤ K := hσκ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h6 : C₁ * ℓ 0 ≤ C₁ * K := by
      gcongr
      exact h0.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h7 : C₁ * (C * σ ^ 2) ≤ C₁ * C * K := by
      rw [← mul_assoc]
      gcongr
      exact (pow_le_of_le_one hσ.le hσ1 two_ne_zero).trans hσK
    have h8 : -(σ * (x T - x 0)) ≤ 2 * C * K := by
      have h9 : σ * (x 0 - x T) ≤ σ * (2 * C) := by
        gcongr
        linarith
      have h10 : σ * (2 * C) ≤ K * (2 * C) := by gcongr
      linarith
    linarith
  · intro t ht
    have hlow : ∀ p ∈ Icc t T, p - t ≤ S → -(δ / 3 / 2 * σ) ≤ ∫ τ in t..p, e τ := fun p hp hpS => by
      have h1 : ∫ _ in t..p, -σ ^ 2 ≤ ∫ τ in t..p, e τ :=
        intervalIntegral.integral_mono_on hp.1 intervalIntegrable_const
          ((hec.mono (Icc_subset_Icc ht.1 hp.2)).intervalIntegrable_of_Icc hp.1)
          fun τ hτ => by linarith [he0 τ ⟨ht.1.trans hτ.1, hτ.2.trans hp.2⟩]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h2 : (p - t) * σ ^ 2 ≤ S * σ ^ 2 := by gcongr
      have h3 : S * σ * σ ≤ δ / 6 * σ := by
        gcongr
        exact hSκ.trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    rcases le_total (T - t) S with hTS | hTS
    · exact hlow T ⟨ht.2, le_rfl⟩ hTS
    have hp : t + S ∈ Icc t T := ⟨by linarith, by linarith⟩
    have h1 : 0 ≤ ∫ τ in t + S..T, e τ := intervalIntegral.integral_nonneg hp.2 fun τ hτ =>
      heS τ ⟨by linarith [ht.1, hτ.1], hτ.2⟩ (by linarith [ht.1, hτ.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hec.mono (Icc_subset_Icc ht.1 hp.2)).intervalIntegrable_of_Icc hp.1)
      ((hec.mono (Icc_subset_Icc_left (ht.1.trans hp.1))).intervalIntegrable_of_Icc hp.2)]
    linarith [hlow _ hp (by linarith)]
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h1 := continuousOn_rect_segment hdφ ht'
    have h2 := continuousOn_rect_segment hεc ht'
    refine (sq_intervalIntegral_le_of_le (h := fun s => C * (ε (s, t) + σ ^ 2)) h1
      (continuousOn_const.mul (h2.add continuousOn_const))
      fun s hs => h.sq_snd_le (s, t) ⟨hs, ht'⟩).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (h2.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
    have h3 := he0 t ht'
    have h4 : 0 ≤ C * σ ^ 2 := by positivity
    have h5 : 0 ≤ C₁ * C * (e t + σ ^ 2) := by positivity
    have h6 : 0 ≤ C₁ * C * σ ^ 2 := by positivity
    change C * (e t + σ ^ 2) ≤ _
    linarith
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h1 := hAe t ht'
    have h2 := (le_abs_self _).trans (hAℓ t ht')
    have h3 := neg_le_of_abs_le hAT
    have h4 : C₁ * ℓ t ≤ C₁ * (C * (e t + σ ^ 2)) := by
      gcongr
      exact hℓe t ht'
    have h5 := he0 t ht'
    have h6 : 0 ≤ C * (e t + σ ^ 2) := by positivity
    have h7 : 0 ≤ C₁ * C * (e t + σ ^ 2) := by positivity
    have h8 : 0 ≤ C * σ ^ 2 := by positivity
    have h9 : 0 ≤ C₁ * C * σ ^ 2 := by positivity
    linarith

end SymplecticKhovanov
