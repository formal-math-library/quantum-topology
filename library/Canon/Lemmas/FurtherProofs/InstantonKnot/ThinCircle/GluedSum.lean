/-
Solutions on a sum along a circle which are joined from solutions on both sides.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Joining

/-!
# Existence of joined solutions

Let a critical connection and a solution on the other side of a sum along a circle be gauge
equivalent in the tube.  Then there is a solution on the sum which is joined from them.  Both of its
limits are the class of the critical connection, and its energy is the charge of the solution on the
other side.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_connection`: the solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- The function of the slices of a connection which is constant far out. -/
theorem QuaternionBundle.End.IsConstantAfter.function_slice {e : F.End J} {A : M → FormSpace}
    {B : {B // e.term.IsCritical B}} {R t : ℝ} (h : e.IsConstantAfter A ⟦B⟧ R)
    (ht : R < e.toEnd.sign * t) : e.term.function (e.slice A t) = e.term.function B.1 := by
  obtain ⟨B₀, hB, hR⟩ := h
  obtain ⟨g, hg, h1⟩ : e.bundle.IsGaugeEquivalent B₀.1 B.1 := Quotient.exact hB
  have h2 : e.slice A t = B₀.1 := funext fun y => by
    rw [slice, hR t y ht]
    rfl
  rw [h2, ← h1, e.term.function_gaugeTransform B₀.2.1 hg]

end End

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ c ρ r₀ r r' s η C : ℝ} {U : FlatTube T' ℓ c (-1) ρ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A : M → FormSpace} {B' : L → FormSpace}

namespace CircleSum

/-- The joined connection is constant far out. -/
private theorem exists_isConstantAfter {S : CircleSum N.Slice L M U.map ℓ}
    (h : S.IsSplit W G Q F' Q') {B : {B // N.term.IsCritical B}} {w : ℝ × N.Slice → ℍ[ℝ]}
    (hwA : ∀ q ∈ S.outerPart, A (S.outer q) =
      N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B.1) q) {R : ℝ} {g : N.Slice → ℍ[ℝ]}
    (hg : g ∈ N.bundle.gaugeGroup)
    (hR : ∀ t y, (R ≤ t → w (t, y) = g y) ∧ (t ≤ -R → w (t, y) = 1)) :
    ∃ R, (∀ k, (W.toEnd (.inl k)).IsConstantAfter A (⟦B⟧ : N.CriticalClass) R) ∧
      ∀ k, (W.toEnd (.inr k)).IsConstantAfter A (⟦B⟧ : N.CriticalClass) R := by
  obtain ⟨a, ha, hl, hr⟩ := h.exists_endAt_eq
  have ha0 : 0 < a := S.size_pos.trans ((S.strictMono_size (by decide : (0 : Fin 3) < 2)).trans ha)
  have hout {q : ℝ × N.Slice} (hq : a ≤ |q.1|) : q ∈ S.outerPart := by
    rw [outerPart_eq]
    refine closure_compl_tubeBox_subset (S.strictMono_radius (by decide)) (subset_closure ?_)
    exact fun h1 => (h1.1.trans_lt ha).not_ge hq
  have hgc : N.bundle.toMetricBundle.cylinder.IsSmooth fun q : ℝ × N.Slice => g q.2 :=
    fun k => (hg.1 k).comp contMDiff_snd.contMDiffOn fun _ hq => hq
  refine ⟨|R|, fun k => ?_, fun k => ?_⟩
  · obtain rfl := Subsingleton.elim k 0
    refine ⟨B, rfl, fun t (y : N.Slice) ht => ?_⟩
    replace ht : |R| < -1 * t := ht
    have ht0 : t < 0 := by linarith [abs_nonneg R]
    have h1 : w =ᶠ[𝓝 (t - a, y)] 1 := by
      filter_upwards [(isOpen_lt continuous_fst (continuous_const (y := -R))).mem_nhds
        (show t - a < -R by linarith [le_abs_self R])] with q hq using (hR q.1 q.2).2 hq.le
    refine (congrArg A (hl t ht0 y)).trans ((hwA _ (hout ?_)).trans ?_)
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [QuaternionBundle.gaugeTransform_congr h1, QuaternionBundle.gaugeTransform_one]
      rfl
  · obtain rfl := Subsingleton.elim k 0
    refine ⟨⟨N.bundle.gaugeTransform g B.1, B.2.gaugeTransform hg⟩,
      Quotient.sound (QuaternionBundle.IsGaugeEquivalent.symm ⟨g, hg, rfl⟩),
      fun t (y : N.Slice) ht => ?_⟩
    replace ht : |R| < 1 * t := ht
    have ht0 : 0 < t := by linarith [abs_nonneg R]
    have h1 : w =ᶠ[𝓝 (t + a, y)] fun q => g q.2 := by
      filter_upwards [(isOpen_lt (continuous_const (y := R)) continuous_fst).mem_nhds
        (show R < t + a by linarith [le_abs_self R])] with q hq using (hR q.1 q.2).1 (le_of_lt hq)
    refine (congrArg A (hr t ht0 y)).trans ((hwA _ (hout ?_)).trans ?_)
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [QuaternionBundle.gaugeTransform_congr h1]
      refine PiLp.ext fun i => Fin.cases ?_ (fun i => ?_) i
      · refine (N.bundle.cylinder.gaugeTransform_apply _ _ _ 0).trans ?_
        rw [show N.bundle.cylinder.deriv 0 (fun q => g q.2) (t + a, y) = 0 from
          (MetricBundle.cylinder_deriv_zero (hgc.isSmoothAt _).isDiffAt).trans (by simp)]
        simp [liftForm, pathForm]
      · refine (N.bundle.cylinder.gaugeTransform_apply _ _ _ i.succ).trans ?_
        rw [show N.bundle.cylinder.deriv i.succ (fun q => g q.2) (t + a, y) =
          N.bundle.deriv i g y from MetricBundle.cylinder_deriv_succ (hgc.isSmoothAt _).isDiffAt i]
        exact (N.bundle.gaugeTransform_apply g B.1 y i).symm

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace L] [BorelSpace L] [CompactSpace L] [T2Space L]

/-- The charge of the joined connection up to a late time. -/
private theorem eventually_setIntegral_eq {S : CircleSum N.Slice L M U.map ℓ}
    (h : S.IsSplit W G Q F' Q') (hℓ : 0 < ℓ) (hc : c ≠ 0) (hρ : S.radius 1 < ρ)
    (h0 : S.radius 0 < s) (hs : s < S.radius 1) (hA : F.IsConnection A)
    (hsA : ∀ p ∉ U.core s, G.components A (S.inner p) = B' p)
    (h0A : ∀ q ∈ S.outerPart, F.chargeDensity A (S.outer q) = 0)
    (h0B : ∀ p ∈ U.core s, F'.chargeDensity B' p = 0) :
    ∀ᶠ R in atTop, ∫ x in {x | W.time x ≤ R}, F.chargeDensity A x ∂T.volume =
      ∫ p, F'.chargeDensity B' p ∂T'.volume := by
  have hM : SigmaCompactSpace M := ⟨⟨fun n : ℕ => {x | W.time x ≤ n}, fun n =>
    W.isEndSystem.isCompact_le n, iUnion_eq_univ_iff.2 fun x => exists_nat_ge (W.time x)⟩⟩
  have hcore : IsOpen (U.core s)ᶜ :=
    (U.isCompact_core hℓ neg_one_lt_zero (hs.trans hρ)).isClosed.isOpen_compl
  have hsource : (U.core s)ᶜ ⊆ S.inner.source := by
    rw [S.source_inner]
    exact compl_subset_compl.2 (U.core_mono h0.le)
  have hx (x) (hx : x ∉ S.inner '' (U.core s)ᶜ) : F.chargeDensity A x = 0 := by
    obtain ⟨q, hq, -, rfl⟩ := exists_mem_outerPart hs hx
    exact h0A q hq
  have hGA : (F.stretch G).IsConnection (G.components A) := (F.isConnection_components G).2 hA
  have hp (p) (hp : p ∈ S.inner.source) :
      (F.stretch G).chargeDensity (G.components A) (S.inner p) = F'.chargeDensity B' p := by
    by_cases hps : p ∈ U.core s
    · rw [F.chargeDensity_stretch G (hA.1.isSmoothAt _), hx _ ?_, mul_zero, h0B p hps]
      rintro ⟨p', hp', h1⟩
      exact hp' (S.inner.injOn (hsource hp') hp h1 ▸ hps)
    · have h1 : G.components A ∘ S.inner =ᶠ[𝓝 p] B' := by
        filter_upwards [hcore.mem_nhds hps] with p' hp' using hsA p' hp'
      rw [← QuaternionBundle.chargeDensity_congr h1, QuaternionBundle.chargeDensity_comp
        h.isIdentification_inner hp (hGA.1.isDiffAt _)]
  -- the charge does not reach the ends
  have h1 : IsCompact (U.map '' {v | ‖v.2‖ < s})ᶜ := (U.isOpen_image hc
    (isOpen_lt continuous_snd.norm continuous_const) fun v hv =>
      ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv.trans (hs.trans hρ)⟩).isClosed_compl.isCompact
  obtain ⟨R₀, hR₀⟩ := ((h1.image_of_continuousOn (S.inner.continuousOn.mono
    (compl_subset_source_inner h0))).image W.isEndSystem.contMDiff.continuous).bddAbove
  filter_upwards [eventually_ge_atTop R₀] with R hR
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxR => hx x fun h2 => hxR ?_]
  · have h2 : ∫ x, F.chargeDensity A x ∂T.volume =
        ∫ x, (F.stretch G).chargeDensity (G.components A) x ∂(T.stretch G).volume :=
      (mul_left_cancel₀ (by positivity) (QuaternionBundle.charge_stretch G hA)).symm
    have h3 := h.isIdentification_inner.toIsIdentification.integral_comp
      (QuaternionBundle.continuous_chargeDensity hGA).aestronglyMeasurable
    rw [setIntegral_congr_fun S.inner.open_source.measurableSet hp,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => h0B p ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxt => ?_] at h3
    · exact h2.trans h3.symm
    · rw [F.chargeDensity_stretch G (hA.1.isSmoothAt _), hx, mul_zero]
      rintro ⟨p, hp, rfl⟩
      exact hxt (S.inner.map_source (hsource hp))
    · exact not_not.1 fun h4 => hp (hsource h4)
  · have h3 : (U.core s)ᶜ ⊆ (U.map '' {v | ‖v.2‖ < s})ᶜ :=
      compl_subset_compl.2 (image_mono fun v hv => (show ‖v.2‖ < s from hv).le)
    exact (hR₀ (mem_image_of_mem _ (image_mono h3 h2))).trans hR

/-- **Existence of joined solutions.**  A critical connection and `B'` which are gauge equivalent in
the tube are joined to a solution on the sum. -/
theorem IsSplit.exists_connection [T2Space M] [ConnectedSpace N.Slice]
    {S : CircleSum N.Slice L M u ℓ} (h : S.IsSplit W G Q F' Q') (hu : U.map = u) (hℓ : 0 < ℓ)
    (hc : 0 < c) (hB' : U.IsRigid F' Q' B' r₀ η C)
    (hsol : ∀ p (i : Fin 3), F'.selfDualCurvature B' i p + Q' B' p i.succ = 0)
    (hr : S.radius 0 ≤ r) (hrr' : r < r') (hr' : r' < S.radius 1) (hr₀ : S.radius 2 ≤ r₀)
    (hρ : r₀ < ρ) {B : {B // N.term.IsCritical B}}
    (hB : F'.IsGaugeEquivalentOn (U.map '' tubeDomain r (S.radius 1))
      (G.components (S.constant B) ∘ S.inner) B') :
    ∃ A, F.IsConnection A ∧ (∃ K, ∀ x, ‖A x‖ ≤ K) ∧ S.IsJoined G F' A B B' r' ∧
      (∀ p ∉ U.core r', G.components A (S.inner p) = B' p) ∧
      (∀ x (i : Fin 3), (F.stretch G).selfDualCurvature (G.components A) i x + Q A x i.succ = 0) ∧
      (∃ R, (∀ k, (W.toEnd (.inl k)).IsConstantAfter A (⟦B⟧ : N.CriticalClass) R) ∧
        ∀ k, (W.toEnd (.inr k)).IsConstantAfter A (⟦B⟧ : N.CriticalClass) R) ∧
      ∀ᶠ R in atTop, W.energy A R = ∫ p, F'.chargeDensity B' p ∂T'.volume := by
  subst hu
  have h12 : S.radius 1 < S.radius 2 := S.strictMono_radius (by decide)
  have hρ1 : S.radius 1 < ρ := h12.trans_le (hr₀.trans hρ.le)
  have h0 : S.radius 0 < r' := hr.trans_lt hrr'
  have hcore : U.core r' ⊆ U.core r₀ := U.core_mono (hr'.le.trans (h12.le.trans hr₀))
  obtain ⟨w, hw, hwB, R, g, hg, hR⟩ := h.exists_gauge hℓ hc.ne' hρ1 hr hrr' hr' hB
  obtain ⟨A, hA, hsA, hwA⟩ := h.exists_glued hℓ hc.ne' hρ1 h0.le hr' B.2.1 hB'.isConnection hw hwB
  obtain ⟨R₁, hl, hr⟩ := exists_isConstantAfter h hwA hg hR
  have hO := isOpen_outerPart (S := S) hc.ne' hρ1
  refine ⟨A, hA,
    W.exists_norm_le (x := Sum.rec (fun _ => ⟦B⟧) fun _ => ⟦B⟧) hA (Sum.forall.2 ⟨hl, hr⟩),
    ⟨.symm ⟨w, hw, fun q hq => (hwA q hq).symm⟩, 1, fun p _ => ⟨?_, norm_one⟩, fun p hp => ?_⟩,
    hsA, ?_, ⟨R₁, hl, hr⟩, ?_⟩
  · exact (QuaternionBundle.isSmooth_one (Q := F')).isSmoothAt p
  · rw [QuaternionBundle.gaugeTransform_one]
    exact hsA p hp
  · exact h.selfDualCurvature_add_eq_zero hA B.2 hw hwA hB'.isConnection hℓ hc.ne' hρ1 h0.le hr' hsA
      hsol fun p hp => hB'.term_eq_zero hB'.isConnection (hcore hp)
  · filter_upwards [eventually_setIntegral_eq h hℓ hc.ne' hρ1 h0 hr' hA hsA
      (fun q hq => h.chargeDensity_outer hO hA B.2.1 hw hwA hq) fun p hp => by
        simp [QuaternionBundle.chargeDensity, hB'.curvature_eq_zero (hcore hp)],
      eventually_gt_atTop R₁] with R hR hRR
    have h1 := (hl 0).function_slice (show R₁ < -1 * (-1 * R) by linarith)
    have h2 := (hr 0).function_slice (show R₁ < 1 * (1 * R) by linarith)
    rw [QuaternionBundle.Ends.energy, hR, sub_eq_self, Fintype.sum_sum_type,
      Fintype.sum_subsingleton _ (0 : Fin 1), Fintype.sum_subsingleton _ (0 : Fin 1)]
    exact (congrArg₂ (fun a b => -1 * a + 1 * b) h1 h2).trans
      (show -1 * N.term.function B.1 + 1 * N.term.function B.1 = 0 by ring)

end CircleSum

end FurtherProofs.InstantonKnot
