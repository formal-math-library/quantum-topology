/-
Monopoles on a long neck which come from different monopoles on a half.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.HalfPair

/-!
# Separation of pairs on long necks

Gauge transformations near larger and larger compact sets which carry pairs with the limit `a` to
pairs with the limit `b` have a limit themselves.  So `a` and `b` are gauge equivalent.  Pairs on
four-manifolds with longer and longer necks which are near to glued pairs are therefore gauge
equivalent only if the glued pairs come from the same gauge classes on the halves.

## Main results

* `FurtherProofs.MonopoleKnot.isGaugeEquivalent_of_tendsto`: limits of local gauge
  transformations.
* `FurtherProofs.MonopoleKnot.isGaugeEquivalent_of_frequently`: separation on long necks.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A complex number as a quaternion. -/
private def complexQuaternion : ℂ →L[ℝ] ℍ[ℝ] :=
  (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]).toLinearMap.toContinuousLinearMap

private theorem complexQuaternion_apply (z : ℂ) : complexQuaternion z = (z : ℍ[ℝ]) := rfl

/-- The complex part of a quaternion. -/
private def complexPart : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.re, q.imI⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c q => by apply Complex.ext <;> simp }

private theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ[ℝ])‖ = ‖z‖ := by
  have h := norm_phase z 1
  rwa [phase_apply, one_mul, norm_one, one_mul] at h

section Limits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {g : M → ℂ} {x : M}

/-- The form of a complex gauge transformation. -/
private theorem gaugeTransform_complexQuaternion (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1) (i : Fin 4) :
    (QuaternionBundle.trivial T).gaugeTransform (fun y => (g y : ℍ[ℝ])) 0 x i =
      gaugeForm T g x i • (Complex.I : ℍ[ℝ]) := by
  have h0 : (g x : ℍ[ℝ]) ≠ 0 := norm_ne_zero_iff.1
    ((norm_coeComplex _).trans_ne (h1.self_of_nhds.trans_ne one_ne_zero))
  have h2 : (QuaternionBundle.trivial T).deriv i (fun y => (g y : ℍ[ℝ])) x =
      complexQuaternion (frameDeriv T.frame i g x) :=
    (MetricBundle.deriv_trivial i _ x).trans (frameDeriv_clm_apply T.frame i complexQuaternion hg)
  rw [QuaternionBundle.gaugeTransform_apply, h2, frameDeriv_eq_gaugeForm_smul hg h1, map_smul,
    complexQuaternion_apply, mul_comm Complex.I, Quaternion.coeComplex_mul, Pi.zero_apply,
    PiLp.zero_apply, mul_zero, zero_mul, zero_add, mul_smul_comm, inv_mul_cancel_left₀ h0]

private theorem isSmoothAt_coeComplex (h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1)
    (h2 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) :
    (QuaternionBundle.trivial T).IsSmoothAt (fun y => (g y : ℍ[ℝ])) x ∧ ‖(g x : ℍ[ℝ])‖ = 1 :=
  ⟨MetricBundle.isSmoothAt_trivial.2
    (complexQuaternion.contDiff.contMDiff.contMDiffAt.comp x h2),
    (norm_coeComplex _).trans h1.self_of_nhds⟩

/-- A real form as a form with values in the quaternions. -/
private def quaternionForm (c : M → PiLp 2 fun _ : Fin 4 => ℝ) (x : M) :
    PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := toLp 2 fun i => c x i • (Complex.I : ℍ[ℝ])

private theorem isSmooth_quaternionForm [FiniteDimensional ℝ E] {c : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (hc : (MetricBundle.trivial T ℝ).forms.IsSmooth c) :
    (QuaternionBundle.trivial T).forms.IsSmooth (quaternionForm c) := by
  let L : ℝ →ₗ[ℝ] ℍ[ℝ] := LinearMap.toSpanSingleton ℝ ℍ[ℝ] (Complex.I : ℍ[ℝ])
  have hL : IsParallel (MetricBundle.trivial T ℝ) (QuaternionBundle.trivial T).toMetricBundle L :=
    ⟨fun _ _ => rfl, fun _ _ _ => (map_zero L).symm⟩
  exact hL.forms.isSmooth hc

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {S : SpincBundle T}
  {a b : M → PairSpace}

/-- **Limits of local gauge transformations.**  If they carry pairs with the limit `a` to pairs with
the limit `b`, then `a` and `b` are gauge equivalent. -/
theorem isGaugeEquivalent_of_tendsto (ha : S.pairs.IsSmooth a) (hb : S.pairs.IsSmooth b)
    {u v : ℕ → M → PairSpace} (hu : PropertyP.ConvergesLocally 2 T.volume u a)
    (hv : PropertyP.ConvergesLocally 2 T.volume v b) {g : ℕ → M → ℂ}
    (hg : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K,
      (∀ᶠ y in 𝓝 x, ‖g n y‖ = 1) ∧ ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g n) x ∧
        gauge T (g n) (u n) x = v n x) : IsGaugeEquivalent T a b := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set c : M → PiLp 2 fun _ : Fin 4 => ℝ := fun x => (a x - b x).fst
  have hc : (MetricBundle.trivial T ℝ).forms.IsSmooth c := by
    have h : IsParallel S.pairs (MetricBundle.trivial T ℝ).forms
      (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).toLinearMap := isParallel_fstL
    exact h.isSmooth (ha.sub hb)
  have hlim (K : Set M) (hK : IsCompact K) : Tendsto (fun n => eLpNorm (fun x =>
      (QuaternionBundle.trivial T).gaugeTransform (fun y => (g n y : ℍ[ℝ])) 0 x -
        quaternionForm c x) 2 (T.volume.restrict K)) atTop (𝓝 0) := by
    have h1 := (hu K hK).2.2.add (hv K hK).2.2
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ((hg K hK).mono fun n hn => ?_)
    have h2 := ((hu K hK).1 n).1.sub (hu K hK).2.1.1
    have h3 := ((hv K hK).1 n).1.sub (hv K hK).2.1.1
    refine (eLpNorm_mono_ae_real (g := fun x => ‖u n x - a x‖ + ‖v n x - b x‖) ?_).trans
      ((eLpNorm_add_le h2.norm h3.norm one_le_two).trans_eq
        (congrArg₂ (· + ·) (eLpNorm_norm _) (eLpNorm_norm _)))
    refine (ae_restrict_mem hK.measurableSet).mono fun x hx => ?_
    obtain ⟨h4, h5, h6⟩ := hn x hx
    have h7 : gaugeForm T (g n) x = (u n x).fst - (v n x).fst := by
      rw [← h6]
      exact (sub_sub_cancel _ _).symm
    have h8 : (QuaternionBundle.trivial T).gaugeTransform (fun y => (g n y : ℍ[ℝ])) 0 x -
        quaternionForm c x = toLp 2 fun i =>
          ((u n x - a x) - (v n x - b x)).fst i • (Complex.I : ℍ[ℝ]) := PiLp.ext fun i => by
      rw [PiLp.sub_apply, gaugeTransform_complexQuaternion (h5.mdifferentiableAt (by simp)) h4, h7]
      refine (sub_smul _ _ _).symm.trans (congrArg (· • (Complex.I : ℍ[ℝ])) ?_)
      simp only [c, WithLp.sub_fst, PiLp.sub_apply]
      ring
    rw [h8]
    refine le_trans (le_of_eq ?_)
      ((WithLp.norm_fst_le _ (u n x - a x - (v n x - b x))).trans (norm_sub_le _ _))
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [norm_smul, norm_coeComplex, Complex.norm_I, mul_one]
  obtain ⟨G, hG, hGB, φ, hφ, hGφ⟩ := QuaternionBundle.exists_tendsto_gauge
    MetricBundle.isSmooth_zero (isSmooth_quaternionForm hc) (fun K hK => (hg K hK).mono
      fun n hn x hx => isSmoothAt_coeComplex (hn x hx).1 (hn x hx).2.1) hlim
  have hGs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G := MetricBundle.isSmooth_trivial.1 hG.1
  -- the limit is complex
  set h : M → ℂ := fun x => complexPart (G x)
  have hh : ContMDiff I 𝓘(ℝ, ℂ) ∞ h := complexPart.contDiff.contMDiff.comp hGs
  have hGh : (fun x => (h x : ℍ[ℝ])) = G := by
    refine Measure.eq_of_ae_eq (μ := T.volume) (hGφ.mono fun x hx => ?_)
      (complexQuaternion.continuous.comp hh.continuous) hGs.continuous
    exact tendsto_nhds_unique
      (((complexQuaternion.continuous.comp complexPart.continuous).tendsto _).comp hx) hx
  have hh1 (x : M) : ‖h x‖ = 1 := by
    rw [← norm_coeComplex, ← hG.2 x]
    exact congrArg norm (congrFun hGh x)
  refine ⟨h, hh, hh1, ?_⟩
  -- the limits of the pairs at almost all points
  have hsub {w : ℕ → M → PairSpace} {d : M → PairSpace}
      (hw : PropertyP.ConvergesLocally 2 T.volume w d) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
      PropertyP.ConvergesLocally 2 T.volume (fun n => w (ψ n)) d := fun K hK =>
    ⟨fun n => (hw K hK).1 (ψ n), (hw K hK).2.1, (hw K hK).2.2.comp hψ.tendsto_atTop⟩
  obtain ⟨ψ, hψ, hau⟩ := (hsub hu hφ).exists_subseq_ae
  obtain ⟨χ, hχ, hbv⟩ := (hsub (hsub hv hφ) hψ).exists_subseq_ae
  have hab : ∀ᵐ x ∂T.volume, gauge T h a x = b x := by
    filter_upwards [hGφ, hau, hbv] with x h1 h2 h3
    have h4 : gaugeForm T h x = c x := PiLp.ext fun i => by
      have h5 := gaugeTransform_complexQuaternion (T := T) (hh.mdifferentiableAt (by simp) (x := x))
        (Eventually.of_forall hh1) i
      rw [hGh, hGB] at h5
      exact (smul_left_injective ℝ (norm_ne_zero_iff.1
        (((norm_coeComplex Complex.I).trans Complex.norm_I).trans_ne one_ne_zero)) h5).symm
    have h6 : phase (h x) (a x).snd = (b x).snd := by
      have h7 := (((WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).continuous.tendsto _).comp
        (h2.comp hχ.tendsto_atTop)).mul ((h1.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop)
      rw [← congrFun hGh x] at h7
      refine tendsto_nhds_unique h7 ((((WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ)
        ℍ[ℝ]).continuous.tendsto _).comp h3).congr' ?_)
      filter_upwards [((hφ.comp hψ).comp hχ).tendsto_atTop.eventually
        (hg {x} isCompact_singleton)] with n hn
      exact congrArg WithLp.snd (hn x rfl).2.2.symm
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ h6)
    show (a x).fst - gaugeForm T h x = (b x).fst
    rw [h4]
    exact sub_sub_cancel _ _
  have hs : S.pairs.IsSmooth fun x => gauge T h a x - b x := (MetricBundle.isSmooth_iff.2 fun x =>
    SpincBundle.isSmoothAt_gauge hh.contMDiffAt (norm_ne_zero_iff.1 ((hh1 x).trans_ne one_ne_zero))
      (ha.isSmoothAt x)).sub hb
  have h0 := Measure.eq_of_ae_eq (μ := T.volume) (hab.mono fun x hx => (by
    rw [hx, sub_self, norm_zero] : ‖gauge T h a x - b x‖ = 0)) hs.continuous_norm continuous_const
  exact funext fun x => sub_eq_zero.1 (norm_eq_zero.1 (congrFun h0 x))

end Limits

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T' : MetricFrame I' L 4}
  {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {a a₁ : L → PairSpace} {b b₁ : R → PairSpace}

/-- The distance from a glued pair, seen on a half. -/
private theorem eLpNorm_half_le {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    {T : MetricFrame I M 4} {r : ℝ} (X : LongNeck T' s T'' s' T r) {u : L → PairSpace}
    {v : M → PairSpace} (hv : AEStronglyMeasurable (fun y => v y - X.glue a b y) T.volume)
    (hu : ∀ x, s x ≤ r / 2 → u x = v (X.left x)) {K : Set L} (hKm : MeasurableSet K)
    (hK : ∀ x ∈ K, s x ≤ r / 2) : eLpNorm (u - a) 2 (T'.volume.restrict K) ≤
      eLpNorm (fun y => v y - X.glue a b y) 2 T.volume := by
  have hX := X.isNeckHalf_left.toIsIdentification
  have h1 : K ⊆ X.left.source := fun x hx => by
    rw [X.isNeckHalf_left.source_eq]
    exact (hK x hx).trans_lt (by linarith [X.pos])
  rw [eLpNorm_congr_ae (g := (fun y => v y - X.glue a b y) ∘ X.left)
    ((ae_restrict_mem hKm).mono fun x hx => by
      simp only [Pi.sub_apply, Function.comp_apply, hu x (hK x hx), X.glue_left a b (hK x hx)])]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono h1 le_rfl)).trans ?_
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict X.left.open_source.measurableSet,
    hX.eLpNorm_indicator_comp hv]
  exact eLpNorm_indicator_le _

variable [T2Space L] [FiniteDimensional ℝ E''] {S' : SpincBundle T'} {S'' : SpincBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

/-- **Separation on long necks.**  Pairs near to glued pairs are gauge equivalent on necks of
unbounded length only if the glued pairs come from gauge equivalent pairs on the half. -/
theorem isGaugeEquivalent_of_frequently (hr : Tendsto r l atTop)
    (hX : ∀ i, S'.plus.IsIdentification (S i).plus (X i).left)
    (hX' : ∀ i, S''.plus.IsIdentification (S i).plus (X i).right) (ha : S'.pairs.IsSmooth a)
    (hb : S''.pairs.IsSmooth b) (ha₁ : S'.pairs.IsSmooth a₁) (hb₁ : S''.pairs.IsSmooth b₁)
    (h : ∀ δ : ℝ≥0, 0 < δ → ∃ᶠ i in l, ∃ v w : M i → PairSpace, (S i).pairs.IsSmooth v ∧
      (S i).pairs.IsSmooth w ∧ IsGaugeEquivalent (T i) v w ∧
      eLpNorm (fun y => v y - (X i).glue a b y) 2 (T i).volume ≤ δ ∧
      eLpNorm (fun y => w y - (X i).glue a₁ b₁ y) 2 (T i).volume ≤ δ) :
    IsGaugeEquivalent T' a a₁ := by
  have hstep (n : ℕ) : ∃ i, ∃ v w : M i → PairSpace, (n : ℝ) ≤ r i ∧ (S i).pairs.IsSmooth v ∧
      (S i).pairs.IsSmooth w ∧ IsGaugeEquivalent (T i) v w ∧
      eLpNorm (fun y => v y - (X i).glue a b y) 2 (T i).volume ≤ ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) ∧
      eLpNorm (fun y => w y - (X i).glue a₁ b₁ y) 2 (T i).volume ≤ ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) := by
    obtain ⟨i, ⟨v, w, h1⟩, h2⟩ := ((h (n + 1 : ℝ≥0)⁻¹ (by positivity)).and_eventually
      (hr.eventually_ge_atTop (n : ℝ))).exists
    exact ⟨i, v, w, h2, h1⟩
  choose i v w hri hv hw hvw hva hwa using hstep
  choose g hg hg1 hgv using hvw
  -- the pairs on the half
  have hlt (n : ℕ) : r (i n) / 2 < 2 * r (i n) := by linarith [(X (i n)).pos]
  choose v' hv' hvv' using fun n => (X (i n)).exists_isSmooth_left
    (SpincBundle.isIdentification_pairs (hX (i n))) (hv n) (hlt n)
  choose w' hw' hww' using fun n => (X (i n)).exists_isSmooth_left
    (SpincBundle.isIdentification_pairs (hX (i n))) (hw n) (hlt n)
  have hs : Continuous s := (X (i 0)).isNeckTime_left.contMDiff.continuous
  have hK {K : Set L} (hK : IsCompact K) : ∀ᶠ n in atTop, ∀ x ∈ K, s x < r (i n) / 2 := by
    obtain ⟨B, hB⟩ := (hK.image hs).bddAbove
    filter_upwards [eventually_gt_atTop ⌈2 * B⌉₊] with n hn x hx
    have h1 := hB (mem_image_of_mem s hx)
    have h2 := (Nat.le_ceil (2 * B)).trans_lt ((Nat.cast_lt (α := ℝ)).2 hn)
    linarith [hri n]
  have hlim : Tendsto (fun n : ℕ => (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) :=
    ENNReal.tendsto_coe.2 (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hconv {u : ∀ n, M (i n) → PairSpace} {u' : ℕ → L → PairSpace} {c : L → PairSpace}
      {d : R → PairSpace} (hu : ∀ n, (S (i n)).pairs.IsSmooth (u n))
      (hu' : ∀ n, S'.pairs.IsSmooth (u' n)) (huu' : ∀ n x, s x ≤ r (i n) / 2 →
        u' n x = u n ((X (i n)).left x)) (hc : S'.pairs.IsSmooth c) (hd : S''.pairs.IsSmooth d)
      (h : ∀ n : ℕ, eLpNorm (fun y => u n y - (X (i n)).glue c d y) 2 (T (i n)).volume ≤
        ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0)) : PropertyP.ConvergesLocally 2 T'.volume u' c := fun K hKc => by
    refine ⟨fun n => (hu' n).memLp_restrict 2 hKc, hc.memLp_restrict 2 hKc,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => zero_le) ((hK hKc).mono fun n hn => ?_)⟩
    refine (eLpNorm_half_le (X (i n)) (b := d) ?_ (huu' n) hKc.measurableSet fun x hx =>
      (hn x hx).le).trans (h n)
    have h1 := (X (i n)).isSmooth_glue (SpincBundle.isIdentification_pairs (hX (i n)))
      (SpincBundle.isIdentification_pairs (hX' (i n))) hc hd
    exact ((hu n).sub h1).stronglyMeasurable.aestronglyMeasurable
  refine isGaugeEquivalent_of_tendsto ha ha₁ (hconv hv hv' hvv' ha hb hva)
    (hconv hw hw' hww' ha₁ hb₁ hwa) (g := fun n => g n ∘ (X (i n)).left) fun K hKc =>
      (hK hKc).mono fun n hn x hx => ?_
  have h1 := (X (i n)).isNeckHalf_left.toIsIdentification
  have h2 : x ∈ (X (i n)).left.source := by
    rw [(X (i n)).isNeckHalf_left.source_eq]
    exact (hn x hx).trans (hlt n)
  have h3 := gauge_comp h1 h2 ((hg n).mdifferentiableAt (by simp)) (v n)
  refine ⟨Eventually.of_forall fun y => hg1 n _, (hg n _).comp x (h1.contMDiffAt h2), ?_⟩
  rw [hww' n x (hn x hx).le, ← hgv n, ← h3]
  simp only [gauge, Function.comp_apply, hvv' n x (hn x hx).le]

end Neck

end FurtherProofs.MonopoleKnot
