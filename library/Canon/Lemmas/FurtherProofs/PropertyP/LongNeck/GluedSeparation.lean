/-
Connections on unions of two halves which are separated.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteadyEnd

/-!
# Separation of glued connections

On the union of two halves along a long neck let two connections be near to given ones on the
halves.  Then no gauge transformation carries the first one near to the second one, unless the given
ones are equivalent on both halves, by gauge transformations which agree in the neck.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.TendsTo`: the limit of a connection on the neck.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_lt_eLpNorm_gaugeTransform_sub`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]} {ι : Type*}
  {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M}

/-- A gauge transformation of the union on a half. -/
theorem IsNeckHalf.gauge_comp {s : L → ℝ} {σ : M → ℝ} {T : ℝ} (h : IsNeckHalf G e' e j s σ T)
    {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) {z : L} (hz : s z < 2 * T) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => u (j y)) z ∧ ‖u (j z)‖ = 1 ∧
      ∀ g : G, u (j (g • z)) * q g = q g * u (j z) := by
  have hz' : z ∈ j.source := by rwa [h.source_eq]
  refine ⟨(hu.1 _).comp z (h.identification.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hz')),
    hu.2.1 _, fun g => ?_⟩
  rw [h.map_smul g z hz, hu.2.2]

end Gauge

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M}

/-- On a half of a long neck, if `u` carries `B` near to `B'`, then it carries forms near `B` near
to forms near `B'`. -/
theorem IsNeckHalf.eLpNorm_gaugeTransform_comp_sub_le {s : L → ℝ} {σ : M → ℝ} {T : ℝ}
    (h : IsNeckHalf G e' e j s σ T) (hs : Continuous s) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) {B B' : Fin 4 → M → ℍ[ℝ]} {a a' : Fin 4 → L → ℍ[ℝ]} (hB : IsConnection I q B)
    (hB' : IsConnection I q B') (ha : IsConnection I q a) (ha' : IsConnection I q a') {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup I q) {r : ℝ} (hr : r ≤ 2 * T) :
    eLpNorm (toForm (gaugeTransform e' (fun y => u (j y)) a - a')) 2
        ((frameVolume e').restrict {z | s z < r}) ≤
      eLpNorm (toForm ((fun l y => B l (j y)) - a)) 2 ((frameVolume e').restrict {z | s z < r}) +
        (eLpNorm (toForm (gaugeTransform e u B - B')) 2 (frameVolume e) +
          eLpNorm (toForm ((fun l y => B' l (j y)) - a')) 2
            ((frameVolume e').restrict {z | s z < r})) := by
  have hj := h.identification
  have hSj : {z | s z < r} ⊆ j.source := fun z hz => h.source_eq ▸ hz.trans_le hr
  have hS : MeasurableSet {z | s z < r} := measurableSet_lt hs.measurable measurable_const
  set F := toForm (gaugeTransform e u B - B')
  set ν := (frameVolume e').restrict {z | s z < r}
  have hF : Continuous F := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (hB.gaugeTransform ht he hu i).1.continuous.sub (hB' i).1.continuous)
  have hm : AEMeasurable j ((frameVolume e').restrict j.source) :=
    j.continuousOn.aemeasurable j.open_source.measurableSet
  have h1 : eLpNorm (F ∘ j) 2 ν ≤ eLpNorm F 2 (frameVolume e) := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hSj le_rfl)).trans ?_
    rw [← eLpNorm_map_measure hF.aestronglyMeasurable hm, hj.map_restrict]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hB1 : ∀ {A : Fin 4 → M → ℍ[ℝ]} {b : Fin 4 → L → ℍ[ℝ]}, IsConnection I q A →
      IsConnection I q b →
        AEStronglyMeasurable (fun y => ‖toForm ((fun l y => A l (j y)) - b) y‖) ν := fun hA hb =>
    ContinuousOn.aestronglyMeasurable (ContinuousOn.norm
      ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
        ((hA i).1.continuous.comp_continuousOn (j.continuousOn.mono hSj)).sub
          (hb i).1.continuous.continuousOn))) hS
  have h2 := eLpNorm_add_le (p := 2) (hB1 hB ha) ((hF.aestronglyMeasurable.comp_aemeasurable
    (hm.mono_measure (Measure.restrict_mono hSj le_rfl))).norm.add (hB1 hB' ha')) one_le_two
  have h3 := eLpNorm_add_le (p := 2) (hF.aestronglyMeasurable.comp_aemeasurable
    (hm.mono_measure (Measure.restrict_mono hSj le_rfl))).norm (hB1 hB' ha') one_le_two
  rw [← eLpNorm_norm (toForm ((fun l y => B l (j y)) - a)),
    ← eLpNorm_norm (toForm ((fun l y => B' l (j y)) - a'))]
  refine le_trans (eLpNorm_mono_ae ?_) (h2.trans (add_le_add le_rfl (h3.trans (add_le_add
    ((eLpNorm_norm (F ∘ j)).trans_le h1) le_rfl))))
  filter_upwards [ae_restrict_mem hS] with y hy
  have h4 : ∀ i, gaugeTransform e' (fun y => u (j y)) (fun l y => B l (j y)) i y =
      gaugeTransform e u B i (j y) := fun i => by
    simp only [gaugeTransform, frameDeriv_eq_of_identification hj j.open_source subset_rfl hu.1
      (g := fun y => u (j y)) (fun _ _ => rfl) (hSj hy)]
  have h5 : toForm (gaugeTransform e' (fun y => u (j y)) a - a') y =
      -toForm (gaugeTransform e' (fun y => u (j y)) (fun l y => B l (j y)) -
        gaugeTransform e' (fun y => u (j y)) a) y + ((F ∘ j) y +
          toForm ((fun l y => B' l (j y)) - a') y) := by
    ext i : 1
    simp [F, h4]
  rw [h5]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ (norm_add_le _ _)) (le_abs_self _))
  rw [norm_neg, norm_toForm_gaugeTransform_sub fun y => hu.2.1 (j y)]

/-- **Limits of gauge transformations of growing parts.** -/
theorem exists_subseq_tendsto_gauge_of_lt [T2Space L] (he : IsLocalFrameOn I E ∞ e' univ)
    (ht : IsTwist e' q) {a a' : Fin 4 → L → ℍ[ℝ]} (ha : IsConnection I q a)
    (ha' : IsConnection I q a') {s : L → ℝ} (hs : Continuous s) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {v : ℕ → L → ℍ[ℝ]}
    (hv : ∀ n z, s z < T n → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (v n) z ∧ ‖v n z‖ = 1 ∧
      ∀ g : G, v n (g • z) * q g = q g * v n z)
    (hlim : Tendsto (fun n => eLpNorm (toForm (gaugeTransform e' (v n) a - a')) 2
      ((frameVolume e').restrict {z | s z < T n})) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (g : L → ℍ[ℝ]), StrictMono φ ∧ g ∈ gaugeGroup I q ∧ gaugeTransform e' g a = a' ∧
      ∀ᵐ z ∂frameVolume e', Tendsto (fun n => v (φ n) z) atTop (𝓝 (g z)) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := L)
  let K : CompactExhaustion L := default
  obtain ⟨m, hm, hKm⟩ := extraction_forall_of_eventually
    (P := fun n k => ∀ z ∈ K (n + 1), s z < T k) fun n => by
      obtain ⟨c, hc⟩ := (K.isCompact (n + 1)).exists_bound_of_continuousOn hs.continuousOn
      filter_upwards [hT.eventually_gt_atTop c] with k hk z hz
      exact ((le_abs_self _).trans (hc z hz)).trans_lt hk
  have hKlim : ∀ n, Tendsto (fun k => eLpNorm (toForm (gaugeTransform e' (v (m k)) a - a')) 2
      ((frameVolume e').restrict (K n))) atTop (𝓝 0) := fun n => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlim.comp hm.tendsto_atTop) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact eLpNorm_mono_measure _ (Measure.restrict_mono
      (fun z hz => hKm k z (K.subset (hk.trans (Nat.le_succ k)) hz)) le_rfl)
  obtain ⟨φ, g, hφ, hg, hga, hglim⟩ := exists_subseq_tendsto_gauge he ht (fun i => (ha i).1)
    (fun i => (ha' i).1) K (fun n z hz => ⟨(hv (m n) z (hKm n z hz)).1.of_le (by simp),
      (hv (m n) z (hKm n z hz)).2.1, fun g _ => (hv (m n) z (hKm n z hz)).2.2 g⟩) hKlim
  exact ⟨m ∘ φ, g, hm.comp hφ, hg, hga, hglim⟩

end Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N]
  [T2Space N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The connection `a` of a half tends to the form `x` on the slices of the neck. -/
def TwistedHalf.TendsTo (L : TwistedHalf f R c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (a : Fin 4 → L.toPiece → ℍ[ℝ]) (x : Fin 3 → N → ℍ[ℝ]) : Prop :=
  ∃ X, IsConnection (𝓡 4) pairTwist X ∧ (∀ t, 1 ≤ t → IsConstantAt R L.neck X x t) ∧
    MemLp ({y | 0 < L.neckTime y}.indicator (toForm (a - X))) 2 (frameVolume L.toPiece.frame) ∧
      ∃ m : ℝ≥0, ∀ y, 0 < L.neckTime y → ‖toForm (a - X) y‖ ≤ m

/-- **The limits of equivalent connections** are equivalent. -/
theorem TwistedHalf.TendsTo.isGaugeEquivalent [MeasurableSpace N] [BorelSpace N]
    {L : TwistedHalf f R c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    {a a' : Fin 4 → L.toPiece → ℍ[ℝ]} {x x' : Fin 3 → N → ℍ[ℝ]} (h : L.TendsTo a x)
    (h' : L.TendsTo a' x') (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    (hx : IsConnection J pairTwist x) (hx' : IsConnection J pairTwist x') {g : L.toPiece → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup (𝓡 4) pairTwist) (hga : gaugeTransform L.toPiece.frame g a = a') :
    IsGaugeEquivalent f pairTwist x x' :=
  let ⟨_, _, hX, ha, _⟩ := h
  let ⟨_, _, hX', ha', _⟩ := h'
  L.isProductEnd.isGaugeEquivalent_of_gaugeTransform_eq
    L.isNeckTimeFunction.contMDiff.continuous.measurable hf L.toPiece.isLocalFrameOn ht hx hx' hX
    hX' ha ha' hg hga

/-- **Gauge transformations of growing parts of a half** between connections with limits have a
limit, which is near to them in the middle of the neck. -/
theorem TwistedHalf.exists_subseq_tendsto_gauge [MeasurableSpace N] [BorelSpace N]
    (L : TwistedHalf f R c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist) {x : Fin 3 → N → ℍ[ℝ]}
    (hx : IsConnection J pairTwist x)
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) →
      IsTwisted pairTwist h → (∀ i y, covDeriv f x h i y = 0) → h = 0)
    {a a' : Fin 4 → L.toPiece → ℍ[ℝ]} (ha : IsConnection (𝓡 4) pairTwist a)
    (ha' : IsConnection (𝓡 4) pairTwist a') {w w' : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup J pairTwist)
    (hw' : w' ∈ gaugeGroup J pairTwist) (hax : L.TendsTo a (gaugeTransform f w x))
    (hax' : L.TendsTo a' (gaugeTransform f w' x)) {T : ℕ → ℝ} (hT0 : ∀ n, 0 ≤ T n)
    (hT : Tendsto T atTop atTop) {v : ℕ → L.toPiece → ℍ[ℝ]}
    (hv : ∀ n z, L.neckTime z < 2 * T n → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (v n) z ∧ ‖v n z‖ = 1 ∧
      ∀ g : Fin 2 → ℤˣ, v n (g • z) * pairTwist g = pairTwist g * v n z)
    (hlim : Tendsto (fun n => eLpNorm (toForm (gaugeTransform L.toPiece.frame (v n) a - a')) 2
      ((frameVolume L.toPiece.frame).restrict {z | L.neckTime z < 3 / 2 * T n})) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (g : L.toPiece → ℍ[ℝ]), StrictMono φ ∧ g ∈ gaugeGroup (𝓡 4) pairTwist ∧
      gaugeTransform L.toPiece.frame g a = a' ∧
      (∃ K, ∀ t, 1 ≤ t → ∀ i y, ‖frameDeriv f i (fun y => g (L.neck (t, y))) y‖ ≤ K) ∧
      ∀ η : ℝ≥0, 0 < η → ∃ r, 1 ≤ r ∧ ∀ᶠ n in atTop, ∀ t ≥ r,
        eLpNorm (fun y => g (L.neck (t, y)) - v (φ n) (L.neck (T (φ n), y))) 2
          (frameVolume f) ≤ η := by
  obtain ⟨X, hX, hXx, hXm, m, hm⟩ := hax
  obtain ⟨X', hX', hXx', hXm', m', hm'⟩ := hax'
  have hs := L.isNeckTimeFunction.contMDiff.continuous
  have hT' : Tendsto (fun n => 3 / 2 * T n) atTop atTop := hT.const_mul_atTop (by norm_num)
  obtain ⟨φ, g, hφ, hg, hga, hglim⟩ := exists_subseq_tendsto_gauge_of_lt L.toPiece.isLocalFrameOn
    L.toPiece.isTwist ha ha' hs hT' (fun n z hz => hv n z (by linarith [hT0 n])) hlim
  have h := L.isProductEnd
  refine ⟨φ, g, hφ, hg, hga, h.exists_norm_frameDeriv_slice_le hf
    (fun i => (hx.gaugeTransform ht hf hw i).1.continuous)
    (fun i => (hx.gaugeTransform ht hf hw' i).1.continuous) hXx hXx' hm hm' hg hga, fun η hη => ?_⟩
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨δ, r, hδ, hr, hδr⟩ := h.exists_eLpNorm_sub_le hs hf L.toPiece.isLocalFrameOn ht hx h0 hw
    hw' ha ha' hX hX' hXx hXx' hXm hXm' hη3
  obtain ⟨s, hrs, hslim⟩ := h.exists_ae_slice hs.measurable hf L.toPiece.isLocalFrameOn hglim
    (one_pos.trans_le hr)
  have hs0 : 0 < s := one_pos.trans_le (hr.trans hrs)
  have hsl : ∀ t, 0 < t → Continuous fun y => L.neck (t, y) := fun t ht =>
    continuous_iff_continuousAt.2 fun y => ((h.contMDiffAt (p := (t, y)) ht).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt
  have hgc : ∀ t, 0 < t → Continuous fun y => g (L.neck (t, y)) := fun t ht =>
    hg.1.continuous.comp (hsl t ht)
  have hvc : ∀ n t, 0 < t → t < 2 * T n → Continuous fun y => v n (L.neck (t, y)) :=
    fun n t ht htT => continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := v n)
      (f := fun y => L.neck (t, y)) (hv n _ ((h.height (t, y) ht).trans_lt htT)).1.continuousAt
        (hsl t ht).continuousAt
  have hφT : Tendsto (fun n => T (φ n)) atTop atTop := hT.comp hφ.tendsto_atTop
  -- the limit hardly depends on the time
  have h1 : ∀ t ≥ r, eLpNorm (fun y => g (L.neck (t, y)) - g (L.neck (s, y))) 2 (frameVolume f) ≤
      (η / 3 : ℝ≥0) := fun t (htr : r ≤ t) => by
    have h4 := le_max_left t s
    have h5 := le_max_right t s
    refine hδr (max t s + 1) (by linarith) g (fun z _ => ⟨hg.1 z, hg.2.1 z, fun b => hg.2.2 b z⟩) ?_
      s ⟨hrs, by linarith⟩ t ⟨htr, by linarith⟩
    rw [hga, sub_self]
    exact (eLpNorm_zero (ε := FormSpace)).trans_le zero_le
  -- the gauge transformations converge on a slice
  have h2 : Tendsto (fun n => eLpNorm (fun y => g (L.neck (s, y)) - v (φ n) (L.neck (s, y))) 2
      (frameVolume f)) atTop (𝓝 0) := by
    have := isLocallyFiniteMeasure_frameVolume hf
    have : IsFiniteMeasure (frameVolume f) := ⟨isCompact_univ.measure_lt_top⟩
    have h4 : ∀ᶠ n in atTop, s < 2 * T (φ n) := by
      filter_upwards [hφT.eventually_gt_atTop s] with n hn
      linarith
    refine FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
      (memLp_const 2) ?_ ?_ ?_
    · filter_upwards [h4] with n hn using ((hgc s hs0).sub (hvc _ s hs0 hn)).aestronglyMeasurable
    · filter_upwards [h4] with n hn
      refine ae_of_all _ fun y => (norm_sub_le _ _).trans_eq ?_
      rw [hg.2.1, (hv _ _ ((h.height (s, y) hs0).trans_lt hn)).2.1, one_add_one_eq_two]
    · filter_upwards [hslim] with y hy
      simpa using hy.const_sub (g (L.neck (s, y)))
  -- and hardly depend on the time
  have h3 : ∀ᶠ n in atTop, eLpNorm (fun y => v (φ n) (L.neck (s, y)) -
      v (φ n) (L.neck (T (φ n), y))) 2 (frameVolume f) ≤ (η / 3 : ℝ≥0) := by
    filter_upwards [hφT.eventually_ge_atTop (max r s + 1), (hlim.comp hφ.tendsto_atTop
      ).eventually_lt_const (ENNReal.coe_pos.2 hδ)] with n hn hn'
    have h4 := le_max_left r s
    have h5 := le_max_right r s
    refine hδr (T (φ n)) (by linarith) (v (φ n)) (hv (φ n)) (le_trans ?_ hn'.le) _
      ⟨by linarith, le_rfl⟩ s ⟨hrs, by linarith⟩
    refine eLpNorm_mono_measure _ (Measure.restrict_mono (fun z hz => ?_) le_rfl)
    have h6 : L.neckTime z ≤ T (φ n) := hz
    show L.neckTime z < 3 / 2 * T (φ n)
    linarith
  refine ⟨r, hr, ?_⟩
  filter_upwards [h2.eventually_lt_const (ENNReal.coe_pos.2 hη3), h3, hφT.eventually_gt_atTop s]
    with n h2 h3 hn t htr
  have ht0 : 0 < t := one_pos.trans_le (hr.trans htr)
  have h4 := hvc (φ n) s hs0 (by linarith)
  have h5 := hvc (φ n) (T (φ n)) (by linarith) (by linarith)
  have h6 := eLpNorm_add_le (p := 2) (μ := frameVolume f)
    ((hgc t ht0).sub (hgc s hs0)).aestronglyMeasurable
    (((hgc s hs0).sub h4).add (h4.sub h5)).aestronglyMeasurable one_le_two
  have h7 := eLpNorm_add_le (p := 2) (μ := frameVolume f) ((hgc s hs0).sub h4).aestronglyMeasurable
    (h4.sub h5).aestronglyMeasurable one_le_two
  refine le_trans (le_of_eq (congrArg (eLpNorm · 2 (frameVolume f)) ?_)) (h6.trans
    ((add_le_add (h1 t htr) (h7.trans (add_le_add h2.le h3))).trans_eq ?_))
  · ext1 y
    simp
  · rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← add_assoc, add_thirds]

/-- **Glued connections** are separated, unless the connections from which they are glued are
equivalent on both halves, by gauge transformations which agree in the neck. -/
theorem TwistedHalf.exists_lt_eLpNorm_gaugeTransform_sub {L : TwistedHalf f R c}
    {L' : TwistedHalf (fun i y => -f i y) (fun y => -R y) c} [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] [MeasurableSpace L'.toPiece] [BorelSpace L'.toPiece]
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist) {x x' : Fin 3 → N → ℍ[ℝ]}
    (hx : IsConnection J pairTwist x) (hx' : IsConnection J pairTwist x')
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) →
      IsTwisted pairTwist h → (∀ i y, covDeriv f x h i y = 0) → h = 0)
    {a a' : Fin 4 → L.toPiece → ℍ[ℝ]} {b b' : Fin 4 → L'.toPiece → ℍ[ℝ]}
    (ha : IsConnection (𝓡 4) pairTwist a) (ha' : IsConnection (𝓡 4) pairTwist a')
    (hb : IsConnection (𝓡 4) pairTwist b) (hb' : IsConnection (𝓡 4) pairTwist b')
    {w w' : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup J pairTwist) (hw' : w' ∈ gaugeGroup J pairTwist)
    (hax : L.TendsTo a (gaugeTransform f w x)) (hax' : L.TendsTo a' (gaugeTransform f w' x'))
    (hbx : L'.TendsTo b (-gaugeTransform f w x)) (hbx' : L'.TendsTo b' (-gaugeTransform f w' x'))
    (hno : ∀ g ∈ gaugeGroup (𝓡 4) pairTwist, ∀ h ∈ gaugeGroup (𝓡 4) pairTwist,
      gaugeTransform L.toPiece.frame g a = a' → gaugeTransform L'.toPiece.frame h b = b' →
      ¬∀ ε > 0, ∃ t₀, ∀ t ≥ t₀, ∀ y, ‖g (L.neck (t, y)) - h (L'.neck (t, y))‖ ≤ ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∃ T₀, ∀ (X : TwistedSpace) i k T, T₀ ≤ T → TwistedHalf.IsUnion L L' X i k T →
      ∀ B B' : Fin 4 → X → ℍ[ℝ], IsConnection (𝓡 4) pairTwist B → IsConnection (𝓡 4) pairTwist B' →
        eLpNorm (toForm ((fun l y => B l (i y)) - a)) 2
          ((frameVolume L.toPiece.frame).restrict {y | L.neckTime y < 3 / 2 * T}) ≤ δ →
        eLpNorm (toForm ((fun l y => B' l (i y)) - a')) 2
          ((frameVolume L.toPiece.frame).restrict {y | L.neckTime y < 3 / 2 * T}) ≤ δ →
        eLpNorm (toForm ((fun l y => B l (k y)) - b)) 2
          ((frameVolume L'.toPiece.frame).restrict {y | L'.neckTime y < 3 / 2 * T}) ≤ δ →
        eLpNorm (toForm ((fun l y => B' l (k y)) - b')) 2
          ((frameVolume L'.toPiece.frame).restrict {y | L'.neckTime y < 3 / 2 * T}) ≤ δ →
        ∀ u ∈ gaugeGroup (𝓡 4) pairTwist,
          δ < eLpNorm (toForm (gaugeTransform X.frame u B - B')) 2 (frameVolume X.frame) := by
  borelize N
  by_contra! hcon
  choose X i k T hT hU B B' hB hB' h1 h2 h3 h4 u hu h5 using fun n : ℕ =>
    hcon (1 / (n + 1)) (by positivity) n
  choose σ hσ using fun n => (hU n).exists_isLongNeck
  have hT0 : ∀ n, 0 ≤ T n := fun n => n.cast_nonneg.trans (hT n)
  have hT' : Tendsto T atTop atTop := tendsto_atTop_mono hT tendsto_natCast_atTop_atTop
  have hδ : Tendsto (fun n : ℕ => ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞) +
      (((1 / (n + 1) : ℝ≥0) : ℝ≥0∞) + ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞))) atTop (𝓝 0) := by
    have h6 := ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    simpa using h6.add (h6.add h6)
  have hs := L.isNeckTimeFunction.contMDiff.continuous
  have hlim : Tendsto (fun n => eLpNorm (toForm (gaugeTransform L.toPiece.frame
      (fun y => u n (i n y)) a - a')) 2 ((frameVolume L.toPiece.frame).restrict
        {z | L.neckTime z < 3 / 2 * T n})) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ => zero_le) fun n =>
      ((hσ n).left.eLpNorm_gaugeTransform_comp_sub_le hs (X n).isLocalFrameOn (X n).isTwist (hB n)
        (hB' n) ha ha' (hu n) (by linarith [hT0 n])).trans
          (add_le_add (h1 n) (add_le_add (h5 n) (h2 n)))
  -- the limits are equivalent
  obtain ⟨_, g, _, hg, hga, _⟩ := exists_subseq_tendsto_gauge_of_lt L.toPiece.isLocalFrameOn
    L.toPiece.isTwist ha ha' hs (hT'.const_mul_atTop (by norm_num)) (fun n z hz =>
      (hσ n).left.gauge_comp (hu n) (z := z) (by linarith [hT0 n])) hlim
  obtain ⟨z, hz, hzx⟩ := hax.isGaugeEquivalent hax' hf ht (hx.gaugeTransform ht hf hw)
    (hx'.gaugeTransform ht hf hw') hg hga
  rw [← gaugeTransform_mul (hw.1.mdifferentiable (by simp)) (hz.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hw)] at hzx
  rw [← hzx] at hax' hbx'
  have hwz := mul_mem hw hz
  -- the gauge transformations on the halves
  obtain ⟨φ, g, hφ, hg, hga, ⟨K, hK⟩, hgu⟩ := L.exists_subseq_tendsto_gauge hf ht hx h0 ha ha' hw
    hwz hax hax' hT0 hT' (v := fun n y => u n (i n y))
    (fun n z hz => (hσ n).left.gauge_comp (hu n) hz) hlim
  obtain ⟨ψ, h, hψ, hh, hhb, ⟨K', hK'⟩, hhu⟩ := L'.exists_subseq_tendsto_gauge
    (isLocalFrameOn_neg_fun hf) ht.neg (x := -x)
    (fun i => ⟨(hx i).1.neg, fun y => by simp [(hx i).2.1 y], fun g y => by simp [(hx i).2.2 g y]⟩)
    (fun h hh hre htw hcov => h0 h hh hre htw fun i y =>
      neg_eq_zero.1 ((covDeriv_neg_frame x h i y).symm.trans (hcov i y)))
    hb hb' hw hwz (by rwa [gaugeTransform_neg_frame]) (by rwa [gaugeTransform_neg_frame])
    (fun n => hT0 (φ n)) (hT'.comp hφ.tendsto_atTop) (v := fun n y => u (φ n) (k (φ n) y))
    (fun n z hz => (hσ (φ n)).right.gauge_comp (hu (φ n)) hz)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hδ.comp hφ.tendsto_atTop)
      (fun _ => zero_le) fun n => ((hσ (φ n)).right.eLpNorm_gaugeTransform_comp_sub_le
        L'.isNeckTimeFunction.contMDiff.continuous (X _).isLocalFrameOn (X _).isTwist
        (hB _) (hB' _) hb hb' (hu _) (by linarith [hT0 (φ n)])).trans
        (add_le_add (h3 _) (add_le_add (h5 _) (h4 _))))
  refine hno g hg h hh hga hhb fun ε hε => ?_
  obtain ⟨δ, hδ0, hδε⟩ := exists_norm_le_of_eLpNorm_le hf (K + K') hε
  obtain ⟨r, hr, hgu⟩ := hgu (δ / 2) (by positivity)
  obtain ⟨r', hr', hhu⟩ := hhu (δ / 2) (by positivity)
  obtain ⟨n, hgn, hhn⟩ := ((hψ.tendsto_atTop.eventually hgu).and hhu).exists
  have hgs : ∀ t, 0 < t → ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => g (L.neck (t, y)) := fun t ht =>
    (L.isProductEnd.slice_mem_gaugeGroup hg ht).1
  have hhs : ∀ t, 0 < t → ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => h (L'.neck (t, y)) := fun t ht =>
    (L'.isProductEnd.slice_mem_gaugeGroup hh ht).1
  have hT1 : 0 < T (φ (ψ n)) := one_pos.trans_le (hU _).one_le
  -- the middle of the neck
  have hmid : ∀ y, i (φ (ψ n)) (L.neck (T (φ (ψ n)), y)) = k (φ (ψ n)) (L'.neck (T (φ (ψ n)), y)) :=
    fun y => by
      rw [(hU _).apply_neck _ y hT1 (by linarith), two_mul, add_sub_cancel_right]
  have hvs : Continuous fun y => u (φ (ψ n)) (i (φ (ψ n)) (L.neck (T (φ (ψ n)), y))) :=
    continuous_iff_continuousAt.2 fun y => by
      have h6 := ((hσ (φ (ψ n))).left.gauge_comp (hu (φ (ψ n)))
        ((L.isProductEnd.height (_, y) hT1).trans_lt (by linarith))).1
      exact (h6.comp y ((L.isProductEnd.contMDiffAt (p := (_, y)) hT1).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id))).continuousAt
  refine ⟨max r r', fun t htr y => ?_⟩
  have hr1 : r ≤ t := (le_max_left r r').trans htr
  have hr1' : r' ≤ t := (le_max_right r r').trans htr
  have ht0 : 0 < t := one_pos.trans_le (hr.trans hr1)
  refine hδε (fun y => g (L.neck (t, y)) - h (L'.neck (t, y))) ((hgs t ht0).sub (hhs t ht0))
    (fun i y => ?_) ?_ y
  · have h6 : frameDeriv f i (fun y => g (L.neck (t, y)) - h (L'.neck (t, y))) y =
        frameDeriv f i (fun y => g (L.neck (t, y))) y -
          frameDeriv f i (fun y => h (L'.neck (t, y))) y :=
      congrArg (fun D : TangentSpace J y →L[ℝ] ℍ[ℝ] => D (f i y))
        (((hgs t ht0).mdifferentiableAt (by simp)).hasMFDerivAt.sub
          ((hhs t ht0).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h7 := hK' t (hr'.trans hr1') i y
    rw [frameDeriv_neg_frame, norm_neg] at h7
    rw [h6]
    exact norm_sub_le_of_le (hK t (hr.trans hr1) i y) h7
  · have h6 := hgn t hr1
    have h7 := hhn t hr1'
    rw [frameVolume_neg_frame hf] at h7
    simp only [← hmid] at h7
    have h8 := eLpNorm_sub_le (p := 2) (μ := frameVolume f)
      ((hgs t ht0).continuous.sub hvs).aestronglyMeasurable
      ((hhs t ht0).continuous.sub hvs).aestronglyMeasurable one_le_two
    refine le_trans (le_of_eq (congrArg (eLpNorm · 2 (frameVolume f)) ?_))
      (h8.trans ((add_le_add h6 h7).trans_eq ?_))
    · ext1 y
      simp
    · rw [← ENNReal.coe_add, add_halves]

end FurtherProofs.PropertyP
