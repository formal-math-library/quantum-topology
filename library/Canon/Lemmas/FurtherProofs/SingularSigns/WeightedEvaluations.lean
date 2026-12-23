/-
Evaluations of the unknowns over a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSequences
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSizes

/-!
# Evaluations at points

The evaluations at points separate the unknowns of the linearised operator of a cobordism with data
of singular instanton homology.  They are bounded by the norm of class `L²_1` near the point, up to
small multiples of the norm of class `L²₅`.

## Main results

* `FarTopology.Excision.CobordismData.eq_zero_of_oneFormEvals`: unknowns.
* `FarTopology.Excision.CobordismData.IsWeighted.exists_abs_le`: **the evaluations are bounded.**
-/

open scoped Manifold ContDiff Topology NNReal
open Filter Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open PropertyP (FormSpace stepCutoff stepCutoff_eq_one stepCutoff_eq_zero)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The values at a point only depend on the forms before a cut far out on an end. -/
private theorem exists_norm_apply_le_cut (W : F.Ends N ε) (e : κ) (x : M) {d : ℝ} (hd : 0 < d) :
    ∃ C, ∀ᶠ r in atTop, ∀ w : W.decayingForms,
      ‖w.1 x‖ ≤ d * W.formSize 5 w + C * ‖((W.pieces e r).cut (W.formJet w)).1‖ := by
  have hT := W.isEndSystem.isExhaustion
  set θ : M → ℝ := fun y => stepCutoff (W.time x) (W.time y)
  have hθ : T.IsBoundedCutoff θ := hT.isBoundedCutoff_step _
  have hc : HasCompactSupport θ := hT.hasCompactSupport_comp fun _ => stepCutoff_eq_zero
  have hθx : θ x = 1 := stepCutoff_eq_one le_rfl
  have hv (w : W.decayingForms) : F.IsConnection fun y => θ y • w.1 y := w.2.1.smul hθ.contMDiff
  let v (w : W.decayingForms) : W.decayingForms :=
    ⟨_, hv w, exists_orderSize_le_exp_of_hasCompactSupport W (hv w).1 hc.smul_right⟩
  -- the norm of order five
  have hθ1 : (MetricBundle.trivial T ℝ).IsSmooth θ := MetricBundle.isSmooth_trivial.2 hθ.contMDiff
  obtain ⟨D, hD⟩ := hθ1.exists_orderSize_le_of_isCompact hc.isCompact 5
  obtain ⟨K, hK⟩ := F.forms.isParallelPairing_smul.exists_orderSize_le_mul 5 D
  have h5 (w : W.decayingForms) : W.formSize 5 (v w) ≤ K * W.formSize 5 w := by
    have h1 (y : M) : F.forms.orderSize 5 (v w).1 y ≤ K * F.forms.orderSize 5 w.1 y := by
      refine hK θ w.1 y hθ1 w.2.1.1 ?_
      by_cases hy : y ∈ tsupport θ
      · exact hD y hy
      · exact (MetricBundle.orderSize_eq_zero_of_notMem_tsupport 5 hy).trans_le zero_le
    have h2 : eLpNorm (F.forms.orderSize 5 (v w).1) 2 T.volume ≤
        K * eLpNorm (F.forms.orderSize 5 w.1) 2 T.volume :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (.of_forall h1) 2
    have hw := eLpNorm_orderSize_ne_top W 5 w.2.2
    have h3 := ENNReal.toReal_mono (by finiteness) h2
    rwa [ENNReal.toReal_mul] at h3
  -- the norm of class `L²_1`
  obtain ⟨B, hB⟩ := hc.isCompact.bddAbove_image
    (W.isEndSystem.isNeckTime_lateTimeOn {e}).contMDiff.continuous.continuousOn
  have h1 (r : Ioi (0 : ℝ)) (hr : 2 * B < r) (w : W.decayingForms) : W.formJet (v w) =
      F.imaginaryForms.jetSmul hθ ((W.pieces e r).cut (W.formJet w)).1 := by
    have h1 := ((W.isEndSystem.neck e r.2).isSharedCutoff.isJet_cutJets
      (F.imaginaryForms.isIdentification_ofSet _) (isJet_formJet w)).smulJet hθ
    refine Subtype.ext ((isJet_formJet (v w)).eq (Eq.mp (congrArg _ (funext fun y => ?_)) h1))
    refine Eq.trans ?_ (map_smul imaginaryPart (θ y) (w.1 y)).symm
    by_cases hy : θ y = 0
    · rw [hy, zero_smul, zero_smul]
    · have h2 := hB ⟨y, subset_tsupport _ hy, rfl⟩
      have h3 := ((W.isEndSystem.neck e r.2).eventuallyEq_one (x := y) (by linarith)).self_of_nhds
      exact congrArg (θ y • ·) ((congrArg (· • _) h3).trans (one_smul ℝ _))
  obtain ⟨C, hC⟩ := exists_norm_apply_le W x (r := d / (K + 1)) (by positivity)
  refine ⟨max C 0 * ‖F.imaginaryForms.jetSmul hθ‖, ?_⟩
  filter_upwards [eventually_gt_atTop (⟨max (2 * B) 1, by simp⟩ : Ioi (0 : ℝ))] with r hr w
  have h2 : (v w).1 x = w.1 x := (congrArg (· • w.1 x) hθx).trans (one_smul ℝ _)
  have h3 := hC (v w)
  rw [h2, h1 r ((le_max_left _ _).trans_lt hr)] at h3
  refine h3.trans (add_le_add ?_ ?_)
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h5 w).trans ?_) hd.le
    linarith [apply_nonneg (W.formSize 5) w]
  · rw [mul_assoc]
    exact mul_le_mul (le_max_left _ _) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      (le_max_right _ _)

/-- Numbers which are bounded by the values at a point of the forms with a given limit. -/
private theorem le_limitSize {W : F.Ends N ε} {x : M} {K : ℝ≥0} {C d : ℝ} (hd : 0 < d)
    {G : Type*} [SeminormedAddCommGroup G] {Λ : F.imaginaryForms.jets → G} (hΛ : Continuous Λ)
    (hC : ∀ w : W.decayingForms,
      ‖w.1 x‖ ≤ d / (K + 1) * W.formSize 5 w + C * ‖Λ (W.formJet w)‖)
    (J : limitSpace W.formJet (W.formSize 5)) {a : ℝ}
    (h : ∀ w, TendsToBy W.formJet (W.formSize 5) w J →
      ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 a) ∧ ∀ n, b n ≤ K * ‖(w n).1 x‖) :
    a ≤ d * limitSize W.formJet (W.formSize 5) J + K * C * ‖Λ J‖ := by
  suffices H : ∀ s ∈ Ioi (limitSize W.formJet (W.formSize 5) J), a ≤ d * s + K * C * ‖Λ J‖ by
    have h1 : Continuous fun s => d * s + K * C * ‖Λ J‖ := by fun_prop
    exact ge_of_tendsto ((h1.tendsto _).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall H)
  intro s hs
  obtain ⟨w, hw, hws⟩ := exists_tendsToBy hs
  obtain ⟨b, hb, hbw⟩ := h w hw
  have h1 : Tendsto (fun n => ‖Λ (W.formJet (w n))‖) atTop (𝓝 ‖Λ J‖) :=
    (hΛ.norm.tendsto _).comp hw.tendsto
  refine le_of_tendsto_of_tendsto hb ((h1.const_mul (K * C)).const_add (d * s)) ?_
  filter_upwards [hws] with n hn
  refine (hbw n).trans ((mul_le_mul_of_nonneg_left (hC (w n)) K.coe_nonneg).trans ?_)
  rw [mul_add, mul_assoc]
  refine add_le_add_left ?_ _
  rw [div_mul_eq_mul_div, mul_div_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (apply_nonneg _ _)
    (div_le_one_of_le₀ (by linarith) (by positivity))).trans hn.le) hd.le

private theorem exists_le_limitSize (W : F.Ends N ε) (x : M) (K : ℝ≥0) {d : ℝ} (hd : 0 < d) :
    ∃ C, ∀ (J : limitSpace W.formJet (W.formSize 5)) (a : ℝ),
      (∀ w, TendsToBy W.formJet (W.formSize 5) w J →
        ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 a) ∧ ∀ n, b n ≤ K * ‖(w n).1 x‖) →
        a ≤ d * limitSize W.formJet (W.formSize 5) J + C * ‖(J : F.imaginaryForms.jets)‖ := by
  obtain ⟨C, hC⟩ := exists_norm_apply_le W x (r := d / (K + 1)) (by positivity)
  exact ⟨K * C, fun J a => le_limitSize hd continuous_id hC J⟩

private theorem exists_le_limitSize_cut (W : F.Ends N ε) (e : κ) (x : M) (K : ℝ≥0) {d : ℝ}
    (hd : 0 < d) : ∃ C, ∀ᶠ r in atTop, ∀ (J : limitSpace W.formJet (W.formSize 5)) (a : ℝ),
      (∀ w, TendsToBy W.formJet (W.formSize 5) w J →
        ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 a) ∧ ∀ n, b n ≤ K * ‖(w n).1 x‖) →
        a ≤ d * limitSize W.formJet (W.formSize 5) J + C * ‖((W.pieces e r).cut J).1‖ := by
  obtain ⟨C, hC⟩ := exists_norm_apply_le_cut W e x (d := d / (K + 1)) (by positivity)
  exact ⟨K * C, hC.mono fun r hr J a => le_limitSize hd
    (continuous_fst.comp (W.pieces e r).cut.continuous) hr J⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends

namespace FarTopology.Excision

section Evaluations

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {q : FrameOneForm A → ℝ}

/-- Evaluations are linear forms of the value at one point. -/
private theorem exists_eq_apply (hq : q ∈ oneFormEvals A) :
    ∃ i, ∃ z ∈ A.domain i, ∃ L : (Fin 4 → End3) →L[ℝ] ℝ, ∀ u, q u = L (u i z) := by
  obtain ⟨i, z, b, hz, rfl⟩ := hq
  exact ⟨i, z, hz, LinearMap.toContinuousLinearMap
    (∑ μ, GaugeAnalysis.innerEndLeft (b μ) ∘ₗ LinearMap.proj μ),
      fun v => by simp [GaugeAnalysis.innerEndLeft]⟩

theorem isLinearMap_oneFormEvals (hq : q ∈ oneFormEvals A) : IsLinearMap ℝ q := by
  obtain ⟨i, z, -, L, hL⟩ := exists_eq_apply hq
  exact funext hL ▸ ⟨fun u v => map_add L (u i z) (v i z), fun r u => map_smul L r (u i z)⟩

end Evaluations

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection E.atlas univ w₄} {κ : Type}
  [Finite κ] {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric c.bundle N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} [MeasurableSpace W] [BorelSpace W]
  [LindelofSpace W] {m : Φ.Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}

omit [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] in
/-- The evaluations separate the unknowns. -/
theorem eq_zero_of_oneFormEvals {u : FrameOneForm E.atlas} (hu : u ∈ E.variations c η)
    (h : ∀ q ∈ oneFormEvals E.atlas, q u = 0) : u = 0 := by
  obtain ⟨v, hv, huv⟩ := hu
  refine funext fun i => funext fun z => ?_
  by_cases hz : z ∈ E.atlas.domain i
  · refine funext fun μ => GaugeAnalysis.innerEnd_self_eq_zero ?_
    have h1 := h _ ⟨i, z, Pi.single μ (u i z μ), hz, rfl⟩
    rwa [Finset.sum_eq_single μ (fun ν _ hν => by simp [Pi.single_eq_of_ne hν, innerEnd])
      (by simp), Pi.single_eq_same] at h1
  · have h1 (n : ℕ) : v n i z = 0 := (hv n).1.2.1 i z hz
    exact tendsto_nhds_unique (huv.1 i z) (tendsto_const_nhds.congr fun n => (h1 n).symm)

/-- Evaluations are limits of numbers which are bounded over the orbifold. -/
private theorem IsWeighted.exists_tendsto_abs (hR : IsWeighted m η R) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    {q : FrameOneForm E.atlas → ℝ} (hq : q ∈ oneFormEvals E.atlas) :
    ∃ (x : Bifold E.atlas) (K : ℝ≥0), ∀ (u : U) (w : ℕ → m.ends.decayingForms),
      TendsToBy m.ends.formJet (m.ends.formSize 5) w (R.emb u) →
        ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 |q u|) ∧ ∀ n, b n ≤ K * ‖(w n).1 x‖ := by
  obtain ⟨i, z, hz, L, hL⟩ := exists_eq_apply hq
  obtain ⟨K, hK⟩ := (m.isReadAt_read hz).exists_enorm_iteratedFDeriv_le
    (fun v => (m.isConnection_read v.2).1) 0
  refine ⟨E.atlas.chart i z, ‖L‖₊ * (K * ‖Real.exp (-η * time left right (E.atlas.chart i z))‖₊),
    fun u w hw => ?_⟩
  have he : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas)
      fun x => Real.exp (-η * time left right x) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hτ)
  choose v hv hvw using fun n => m.exists_read_eq ((w n).2.1.smul he)
  have hw' (n : ℕ) (x : Bifold E.atlas) : (w n).1 x =
      Real.exp (η * time left right x) • m.read (v n) x := by
    rw [hvw, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  have h1 := (hR.tendsToC1 hδ hτ hv hw' hw i {z} (singleton_subset_iff.2 hz) isCompact_singleton).1
  refine ⟨fun n => |L (v n i z)|, ?_, fun n => ?_⟩
  · rw [hL]
    exact ((L.continuous.tendsto _).comp (h1.tendsto_at rfl)).abs
  · have h2 : ‖iteratedFDeriv ℝ 0 (v n i) z‖ₑ ≤ K * ‖m.read (v n) (E.atlas.chart i z)‖ₑ :=
      hK.self_of_nhds ⟨v n, hv n⟩ 0 le_rfl
    have h3 := ENNReal.toReal_mono (by finiteness) h2
    rw [toReal_enorm, norm_iteratedFDeriv_zero, ENNReal.toReal_mul, toReal_enorm, hvw, norm_smul,
      ENNReal.coe_toReal, ← mul_assoc] at h3
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h3 (norm_nonneg L)).trans_eq
      (mul_assoc _ _ _).symm)

/-- **The evaluations** are bounded by the norm of class `L²_1`, up to small multiples of that of
class `L²₅`. -/
theorem IsWeighted.exists_abs_le (hR : IsWeighted m η R) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    {q : FrameOneForm E.atlas → ℝ} (hq : q ∈ oneFormEvals E.atlas) {d : ℝ} (hd : 0 < d) :
    ∃ C, ∀ u : U, |q u| ≤ d * hR.formSize u + C * ‖R.emb u‖ := by
  have h := hR.exists_tendsto_abs hδ hτ hq
  exact (QuaternionBundle.Ends.exists_le_limitSize m.ends h.choose h.choose_spec.choose hd).imp
    fun C hC u => hC ⟨R.emb u, _⟩ _ (h.choose_spec.choose_spec u)

/-- They are bounded by the norm of class `L²_1` near the point, up to such multiples. -/
theorem IsWeighted.exists_abs_le_cut (hR : IsWeighted m η R) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    {q : FrameOneForm E.atlas → ℝ} (hq : q ∈ oneFormEvals E.atlas) (e : κ) {d : ℝ} (hd : 0 < d) :
    ∃ C, ∀ᶠ r in atTop, ∀ u : U,
      |q u| ≤ d * hR.formSize u + C * ‖((m.ends.pieces e r).cut (R.emb u)).1‖ := by
  have h := hR.exists_tendsto_abs hδ hτ hq
  exact (QuaternionBundle.Ends.exists_le_limitSize_cut m.ends e h.choose h.choose_spec.choose
    hd).imp fun C hC => hC.mono fun r hr u => hr ⟨R.emb u, _⟩ _ (h.choose_spec.choose_spec u)

end CobordismData

end FarTopology.Excision
